"""Second panel. Compare only same-side paired survivors at fresh aligned times."""

from .strain_panel import OUT, main, prepare

PRIVATE = OUT.parent / "engine" / "strain_within_reserve"
FILE = OUT / "strain_within_inputs.npz"
TIMES = ((2128, 2896), (3376, 5744), (3920, 4736), (5968, 6832))


def build(march, fn):
    prepare(
        march,
        fn,
        comparisons=[((a, "pair"), (b, "pair")) for a, b in TIMES],
        folder=PRIVATE,
        output=FILE,
    )


def opened(march, fn):
    from .strain_score import run

    run(
        march,
        fn,
        name="strain_within",
        pin="a18a4ee7fc5bdbe02d4b07540e76cf6ba94aca417082632dec43884a95460ea5",
        filename="within.json",
        folder=PRIVATE,
        path=FILE,
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--score", action="store_true")
    main(opened if parser.parse_args().score else build)
