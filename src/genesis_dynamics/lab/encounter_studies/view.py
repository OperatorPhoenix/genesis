"""Self-contained, data-only view of contact and outgoing matter."""

import json

import numpy as np

from .screen import OUT


def main():
    with np.load(OUT / "frames.npz") as data:
        names = ["joint", "left", "right", "no_return"]
        frames = [data[k] for k in names]
        rows = [
            [
                [
                    [int(x) - 230, *z[x, :4].tolist()]
                    for x in np.flatnonzero(z[:, :4].any(1))
                ]
                for z in h
            ]
            for h in frames
        ]
    (OUT / "contact.html").write_text(
        PAGE.replace("RAW_DATA", json.dumps(rows)), encoding="utf-8"
    )


PAGE = """<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>GENESIS · The shared tick</title>
<style>
body{background:#111922;color:#edf3ed;font:16px/1.5 system-ui;margin:4vw auto;width:min(94%,950px)}
small,b{color:#f5bc78;letter-spacing:.08em}h1{font:normal 40px Georgia;margin:8px 0}p{color:#bdc9d0}canvas{width:100%;background:#172431;border-radius:10px}
button,select{font:inherit;background:#243746;color:inherit;border:none;padding:8px;border-radius:6px;margin:3px}input{width:100%;accent-color:#f5bc78}
table{font:14px monospace;width:100%;text-align:right}td,th{padding:4px}th{color:#acbdc8}
</style>
<small>GENESIS &nbsp; / &nbsp; TRIAL 19424 + DELAYED RETURN</small>
<h1>The shared tick</h1>
<p>Two incoming pairs briefly share one site. Each outer pair can survive independently one tick later. The diagram shows matter only. Color records the weakest of four channel magnitudes at each site. Time runs downward.</p>
<select id="mode"><option>Joint encounter</option><option>Left alone</option><option>Right alone</option><option>Joint without field return</option></select>
<button onclick="jump(3)">3 · Contact</button><button onclick="jump(4)">4 · Split</button><button onclick="jump(8)">8 · Both locked</button><button onclick="jump(183)">183 · Clear</button>
<canvas id="chart" width="1440" height="600"></canvas>
<input id="tick" type="range" min="0" max="208" value="3">
<b id="label"></b>
<table><thead><tr><th>Site</th><th>0</th><th>1</th><th>2</th><th>3</th></tr></thead><tbody id="body"></tbody></table>
<p>Site 0 is the original left anchor. The table includes all occupied matter sites, including debris. Values rounded to six decimals. The plot zooms out after tick 14. Select any row in the plot to inspect it.</p>
<script>
const data=RAW_DATA, c=document.querySelector('canvas'), ctx=c.getContext('2d'), selector=document.querySelector('#mode'), slider=document.querySelector('#tick')
let end=14
function jump(t){slider.value=t;draw()}
function draw(){
let t=+slider.value, rows=data[selector.selectedIndex]; end=t<=14?14:208
let h=552/(end+1), w=1350/(end*2+5)
ctx.clearRect(0,0,1440,600)
ctx.font='20px monospace'
for(let i=0;i<=end;i++){
let y=20+i*h
if(i==t){ctx.fillStyle='#674c35';ctx.fillRect(60,y,1360,Math.max(3,h))}
if(end==14||i%20==0){ctx.fillStyle='#bdc9d0';ctx.fillText(i,12,y+Math.max(8,h*.7))}
for(let [x,...a] of rows[i]){
let lo=Math.min(...a.map(Math.abs))
ctx.fillStyle=lo>.5?'#69dfce':lo>.2?'#ffc276':'#748595'
ctx.fillRect(65+(x+end)*w,y,Math.max(2,w-.8),Math.max(2,h-.8))
}}
document.querySelector('#label').textContent='TICK '+t+'   /   '+rows[t].length+' MATTER SITES'
document.querySelector('#body').innerHTML=rows[t].map(([x,...a])=>'<tr><td>'+x+'</td>'+a.map(n=>'<td>'+n.toFixed(6)+'</td>').join('')+'</tr>').join('')
}
c.onclick=e=>jump(Math.max(0,Math.min(end,Math.floor((e.offsetY*600/c.clientHeight-20)*(end+1)/552))))
selector.onchange=slider.oninput=draw;draw()
</script>"""
if __name__ == "__main__":
    main()
