"""Deterministic reference batches. Device support is checked under the actual request."""

import hashlib
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np

from .kernel import PIN, law
from .receipt import atomic
from .runtime import Universe, digest, require
from .worlds import audit


def idle():
    if os.environ.get("CUDA_VISIBLE_DEVICES") is not None or os.environ.get(
        "GENESIS_CPU_ONLY"
    ):
        return None
    try:
        r = subprocess.check_output(
            [
                "nvidia-smi",
                "--query-gpu=index,uuid,memory.used,utilization.gpu",
                "--format=csv,noheader,nounits",
            ],
            text=True,
            timeout=5,
        )
        for row in r.splitlines():
            _index, uuid, used, pct = map(str.strip, row.split(","))
            if int(used) == 0 and int(pct) == 0:
                return uuid
    except (ValueError, OSError, subprocess.SubprocessError):
        return None
    return None


def cpu(jobs, ticks):
    require(1 <= len(jobs) <= 64 and 0 <= ticks <= 8192, "batch budget")
    states = []
    for csr, z in jobs:
        y = z.astype("f").ravel()
        require(
            np.isfinite(y).all() and abs(y).max() <= 1 and len(y) == csr.n_coords,
            "initial",
        )
        for _ in range(ticks):
            y = law.step_f32_csr(csr, y)
        states.append(y)
    return states


def device(jobs, ticks, backend="arche", schedule="sync"):
    require(
        schedule == "sync"
        and backend in ("arche", "theia")
        and 1 <= len(jobs) <= 64
        and 0 < ticks <= 1024,
        "unsupported device request",
    )
    require(
        all(
            c.n_coords <= 4096
            and len(c.edges) <= 100000
            and np.isfinite(z).all()
            and abs(z).max() <= 1
            and z.size == c.n_coords
            and c.config.tau_f32 == 2**-20
            and c.config.g_f32 == 11 / 32
            and c.config.gl_f32 == 0.5
            for c, z in jobs
        ),
        "GPU scope",
    )
    if backend == "arche":
        from arche_dynamics.cuda_stepper import BatchedCircuitCudaStepper as Driver
    else:
        from theia_dynamics.cuda_stepper import (
            OneLawBatchedCudaStepper as Driver,
        )
    from contextlib import closing

    with closing(Driver([c for c, _ in jobs], device_id=0)) as d:
        d.write_states([z.ravel().astype("f") for c, z in jobs])
        start = time.perf_counter()
        d.step_n(ticks)
        states = d.read_states()
        return states, {
            "backend": d.backend_name,
            "bytes": d.vram_bytes,
            "seconds": time.perf_counter() - start,
        }


def checked_batch(jobs, ticks, backend="cpu", schedule="sync"):
    """A rejected device result can never replace the autonomous reference."""
    require(
        schedule == "sync",
        "only autonomous synchronous schedules supported by this runner",
    )
    reference = cpu(jobs, ticks)
    if backend == "cpu":
        return reference, {"route": "cpu"}
    # Device calls in an explicitly isolated process only. The parent worker chooses an idle UUID.
    if backend not in ("arche", "theia") or not os.environ.get(
        "CUDA_VISIBLE_DEVICES", ""
    ).startswith("GPU-"):
        return reference, {
            "route": "cpu",
            "reason": "unavailable backend or no isolated device",
        }
    try:
        out, meta = device(jobs, ticks, backend)
        if len(out) == len(reference) and all(
            np.array_equal(a, b) for a, b in zip(out, reference)
        ):
            return out, {"route": backend, **meta}
        reason = "device divergence"
    except (RuntimeError, ValueError, OSError, ImportError) as exc:
        reason = str(exc)
    return reference, {"route": "cpu", "reason": reason}


def resume(jobs, ticks, folder, chunk=4, limit=None):
    require(0 < chunk <= 1024 and 0 < ticks <= 8192 and 0 < len(jobs) <= 64, "budget")
    folder.mkdir(exist_ok=True, parents=True)
    signature = [
        PIN,
        [(c.csr_sha256, digest(z)) for c, z in jobs],
        "cpu-f32",
        ticks,
        chunk,
    ]
    key = hashlib.sha256(json.dumps(signature).encode()).hexdigest()
    state = jobs
    runs = 0
    for i in range(0, ticks, chunk):
        path = folder / (key + "-" + str(i) + ".json")
        if path.exists():
            env = json.loads(path.read_text())
            data = env["states"]
            require(
                env["key"] == key
                and env["step"] == i
                and env["digest"]
                == hashlib.sha256(json.dumps([key, i, data]).encode()).hexdigest(),
                "corrupt checkpoint",
            )
            values = [np.asarray(a, dtype="f") for a in data]
        else:
            if limit is not None and runs >= limit:
                return None
            values = cpu(state, min(chunk, ticks - i))
            data = [a.tolist() for a in values]
            atomic(
                path,
                json.dumps(
                    {
                        "key": key,
                        "step": i,
                        "states": data,
                        "digest": hashlib.sha256(
                            json.dumps([key, i, data]).encode()
                        ).hexdigest(),
                    }
                ),
            )
            runs += 1
        state = [(c, v) for (c, _), v in zip(state, values, strict=True)]
    return values


def examples():
    jobs = []
    for w in ("momentum", "carrier", "breather", "roller"):
        u = Universe(world=w)
        jobs.append((u.csr, u.z))
    csr, _ = audit(
        law.GeneralHypergraphSpec.from_incoming(
            3, [[(-1, 1, (0,))], [(1, 3, (1, 1)), (0, 4, (0,))], [(1, 2, (1, 1, 2))]]
        )
    )
    a = np.float32((16 / 11) * 2**-20 / (1 - 2**-20))
    jobs.extend(
        (csr, np.array([x, 0.5, -0.2]))
        for x in (np.nextafter(a, np.float32(0)), a, a + np.spacing(a) * 8)
    )
    return jobs


def worker():
    from .bench import owners

    owners()
    jobs = examples()
    out = []
    for name in ("arche", "theia"):
        for t in (1, 16):
            try:
                pred, meta = device(jobs, t, name)
                ref = cpu(jobs, t)
                errors = [
                    float(abs(a - b).max()) for a, b in zip(pred, ref, strict=True)
                ]
                out.append(
                    {
                        "name": name,
                        "ticks": t,
                        "errors": errors,
                        "accepted": not any(errors),
                        **meta,
                    }
                )
            except Exception as exc:  # noqa: BLE001 - retain backend-specific refusal
                out.append(
                    {"name": name, "ticks": t, "accepted": False, "error": str(exc)}
                )
    print(json.dumps(out))


def verify():
    import sys

    from .kernel import HERE

    jobs = examples()
    t = time.perf_counter()
    ref = cpu(jobs, 16)
    seconds = time.perf_counter() - t
    with tempfile.TemporaryDirectory() as tmp:
        require(resume(jobs, 16, Path(tmp), limit=1) is None, "interrupt")
        values = resume(jobs, 16, Path(tmp))
        require(
            all(np.array_equal(a, b) for a, b in zip(values, ref, strict=True)),
            "restart",
        )
    try:
        device(jobs, 1, schedule="async")
    except ValueError:
        # Explicit new synchronous request. Do not substitute a synchronous tick for async.
        fallback = cpu(jobs, 1)
    else:
        raise ValueError("unsupported schedule")
    q = [
        float(np.max(abs(np.array(law.step_exact_fraction(c, z.ravel()), float) - y)))
        for (c, z), y in zip(jobs, fallback)
    ]
    returned, route = checked_batch(jobs, 1, "unavailable")
    require(
        route["route"] == "cpu"
        and all(np.array_equal(x, y) for x, y in zip(returned, fallback)),
        "fallback",
    )
    gpu = idle()
    audit = []
    if gpu:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "genesis_dynamics.lab.batches"],
            cwd=HERE.parent,
            env=dict(os.environ, CUDA_VISIBLE_DEVICES=gpu),
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        audit = (
            json.loads(proc.stdout.splitlines()[-1])
            if proc.returncode == 0
            else [{"accepted": False, "error": proc.stderr[-500:]}]
        )
    return {
        "uuid": gpu,
        "gpu": audit,
        "cpu_seconds": seconds,
        "ticks": 16,
        "batch": len(jobs),
        "restart": True,
        "fallback": route,
        "rational_error": q,
        "threshold": [
            [float(z[0]), float(y[0])] for (_, z), y in zip(jobs[-3:], fallback[-3:])
        ],
        "inputs": [[c.csr_sha256, z] for c, z in jobs],
        "outputs": list(map(digest, ref)),
    }


if __name__ == "__main__":
    worker()
