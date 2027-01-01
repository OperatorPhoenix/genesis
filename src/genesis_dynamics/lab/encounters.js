const $=id=>document.getElementById(id)
let site=0
let keys=[],d,timer,request=0
async function get(k=''){
 const r=await fetch('/archive/'+encodeURIComponent(k))
 if(!r.ok)throw Error('Generate the local encounter and exterior receipts first.')
 return r.json()
}
function peak(frame){
 const n=d.meta.n, a=new Float64Array(n*n)
 frame[0].forEach((p,i)=>{
 const v=frame[1][i],k=$('layer').selectedIndex
 const u=k===0?v.slice(0,2):k===1?v.slice(2,4):k===2?v.slice(4):v
 a[p]=Math.max(0,...u.map(Math.abs))
 })
 return a
}
function first(){return d.frames[2].findIndex(f=>peak(f).some(Boolean))}
function draw(){
 if(!d)return
 const t=+$('time').value,n=d.meta.n
 const m=['joint','control','delta'].map((name,i)=>{
 const c=$(name),v=peak(d.frames[i][t])
 c.width=c.height=n*8
 const ctx=c.getContext('2d')
 ctx.fillStyle='#081119';ctx.fillRect(0,0,c.width,c.height)
 v.forEach((h,j)=>{
 if(!h)return
 const b=$('scale').selectedIndex?Math.max(0,1+Math.log10(h)/12):h
 ctx.globalAlpha=Math.min(b,1);ctx.fillStyle=i===2?'#ffb34f':'#7ef3cc'
 ctx.fillRect(8*(j%n),8*Math.floor(j/n),8,8)
 })
 return Math.max(...v)
 })
 $('tick').textContent='Tick '+t+' / '+$('time').max
 const onset=first()
 $('data').textContent='Peak residual '+m[2].toExponential(5)+'   ·   First change '+(onset<0?'none':onset)
}
function stop(){clearInterval(timer);timer=null;$('play').textContent='Play'}
async function load(){
 stop();const id=++request
 const r=await get($('run').value)
 if(id!==request)return
 d=r
 site=0
 $('coord').replaceChildren(...Array.from({length:r.meta.case?(r.meta.buffered?4:2):5},(_,i)=>new Option(i,i)))
 $('time').max=d.frames[0].length-1
 $('time').value=+$('time').max
 $('note').textContent=d.meta.case?'End state · '+d.meta.end+'   /   Phase is measured in quarter turns. Winding is undefined on broken contours.':(d.meta.id.startsWith('pass')?'Opposed tracks · ':'Parallel tracks · ')+d.meta.delta+' rows apart. The fifth coordinate is a supplied scalar medium. Compare emission, spread and return controls.'
 $('record').textContent=JSON.stringify(d.meta,null,2)
 draw()
}
function list(){
 const k=$('kind').value
 $('run').replaceChildren(...keys.filter(x=>k==='m'?!/^\d/.test(x):x[0]===k).map(x=>new Option(k==='m'?x:x.slice(2).split('_').join(' / '),x)))
 $('layer').options[1].disabled=k==='0';$('layer').options[2].disabled=k!=='m'
 $('layer').selectedIndex=0;load()
}
$('joint').onclick=e=>{
 const rect=e.target.getBoundingClientRect(),n=d.meta.n
 site=Math.floor((e.clientY-rect.top)*n/rect.height)*n+Math.floor((e.clientX-rect.left)*n/rect.width)
 $('causal').textContent='Selected site '+site
}
$('knock').onclick=async()=>{
 stop()
 const tick=+$('time').value,id=request
 if(!tick){$('causal').textContent='Select tick 1 or later.';return}
 const result=await fetch('/causal/'+[d.meta.id,tick,site,$('coord').value].join('/'))
 if(!result.ok){$('causal').textContent='Receiver replay unavailable';return}
 const r=await result.json()
 if(request===id)$('causal').textContent='Tick '+tick+' · row '+r.row+' · term '+r.edges[0]+' removed\nFirst departure at thresholds 0 / .001 / .1: '+JSON.stringify(r.onsets)+'\n'+JSON.stringify(r,null,2)
}
$('kind').onchange=list;$('run').onchange=load
$('layer').onchange=$('scale').onchange=$('time').oninput=draw
$('first').onclick=()=>{stop();if(d){$('time').value=Math.max(0,first());draw()}}
$('play').onclick=()=>{if(!d)return;if(timer)return stop()
 const a=$('time');if(a.value===a.max)a.value=0;draw();$('play').textContent='Pause'
 timer=setInterval(()=>{a.value=+a.value+1;draw();if(a.value===a.max)stop()},150)}
get().then(v=>{keys=v;list()}).catch(e=>$('note').textContent=e.message)
