'use strict'
const $=id=>document.getElementById(id), tau=2*Math.PI
const mint='#65f2ce',gold='#ffbd77',blue='#8bbcff',muted='#829fab'
const names={return:["a","b","c","d","Field","Relay 1","Relay 2"],momentum:["a","b","c","d"],well:['A','R','Φ','B'],glider:['A','R'],graph:['z'],buffered:['x','y','u','v']}
const moving=()=>['roller','buffered'].includes(world)
const wound=()=>world==='square'||moving()
let d,sid,catalog,points=[],selected=0,follow=true,playing=false,busy=false,world,channels,seq=0
const fmt=(v,n=4)=>v==null?'—':Number(v).toFixed(n)
const opt=(v,t)=>'<option value="'+v+'">'+t+'</option>'
const table=(heads,rows)=>'<table><thead><tr>'+heads.map(h=>'<th>'+h+'</th>').join('')+'</tr></thead><tbody>'+rows.map(row=>'<tr>'+row.map(x=>'<td>'+x+'</td>').join('')+'</tr>').join('')+'</tbody></table>'
const drifting=()=>['momentum','return'].includes(world)
const carrying=()=>['carrier','detuned'].includes(world)
const breathing=()=>carrying()||['breather','insulated','weakened'].includes(world)
const peak=(v)=>breathing()?Math.max(...v.map(Math.abs)):world==='well'||world==='glider'?Math.abs(v[0]):Math.hypot(...v.slice(0,2))
function error(e){pause();$('error').textContent=e.message||String(e)}
async function api(action,params={}){
 const r=await fetch('/api',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({action,sid,...params})})
 if(!r.ok){let msg=await r.text();try{msg=JSON.parse(msg).error}catch{}throw Error(msg)}
 return r.json()
}
function pause(){playing=false;seq++;$('play').textContent='▶ Run';$('status').textContent='Paused'}
function guard(fn){return async(...args)=>{try{await fn(...args)}catch(e){error(e)}}}
function show(title,html){pause();$('modalTitle').textContent=title;$('panel').innerHTML=html;if(!$('modal').open)$('modal').showModal()}
function download(record,name){
 const a=document.createElement('a'),url=URL.createObjectURL(new Blob([JSON.stringify(record,null,2)],{type:'application/json'}))
 a.download='geodesic-'+name+'.json';a.href=url;a.click();setTimeout(()=>URL.revokeObjectURL(url),5000)
}
function layout(){
 world=d.config.world;channels=carrying()?['Arm x','Arm y','Hub x','Hub y','Twin x','Twin y']:breathing()?['Left','Right',...Array.from({length:19},(_,i)=>'Hub '+(i+1))]:names[world]||['x','y']
 const {seed,mult,direction,phase}=d.config
 $('worlds').innerHTML=Object.entries(catalog).map(([k,v],i)=>'<button data-world="'+k+'" class="'+(k===world?'active':'')+'"><span>'+String(i+1).padStart(2,'0')+'</span>'+v[0]+'</button>').join('')
 const rail=$('worlds'),active=rail.querySelector('.active')
 rail.scrollLeft=active.offsetLeft-rail.offsetLeft-(rail.clientWidth-active.offsetWidth)/2
 $('seed').value=seed;$('mult').value=mult;$('dir').value=direction;$('phase').value=phase
 $('seedRow').hidden=!carrying()&&!['spark','hot','graph'].includes(world)&&!moving()
 $('headingRow').hidden=$('noiseRow').hidden=!moving()
 $('heading').value=d.config.heading;$('noise').selectedIndex=[...$('noise').options].findIndex(o=>Number(o.value)===(d.config.noise??0))
  $('stimulus').innerHTML=drifting()?opt('pulse','Flanks A · B')+opt('negative','Flanks B · A')+opt('none','Rest alone'):[['pulse','Pulse +'],['negative','Pulse −'],['offset','Imbalance'],['none','Unperturbed'],...(carrying()?[['random','Random pair'],['aligned','Aligned']]:[])].map(([v,t])=>opt(v,t)).join('')
 $('stimRow').hidden=!breathing()&&!drifting();$('stimulus').value=d.config.stimulus||'pulse'
 $('phaseTitle').textContent=breathing()?'Clock phase':'Second cell'
 $('multRow').hidden=breathing()||drifting()||!d.history||world==='well'
 $('dirRow').hidden=!breathing()&&!['wave','square','glider'].includes(world)&&!moving()
 $('phaseRow').hidden=!breathing()&&world!=='collision'
 $('title').textContent=catalog[world][0]
 $('note').textContent=catalog[world][2]
 $('source').textContent=catalog[world][1]
 $('water').hidden=!d.history
 $('site').max=d.state.length-1
 $('channel').innerHTML=channels.map((s,i)=>opt(i,s)).join('')
 $('layer').innerHTML=opt('activity','Activity')+channels.map((s,i)=>opt(i,'Signed '+s)).join('')+
  (channels[0]==='x'?opt('phase','Phase')+opt('bond','Bond circulation'):'')+
  (wound()?opt('q','Loop winding'):'')+opt('diff','Control difference')
 if(moving())$('layer').value='q'
 $('anchor').href='/map/index.html?claim='+catalog[world][3]
 selected=0;follow=true
}
function render(reset=false){
 if(reset)layout()
 $('status').textContent=playing?'Running':'Paused'
 $('tick').textContent='t '+d.tick+' / '+d.end
 $('timeline').max=Math.max(1,d.end);$('timeline').value=d.tick;$('timeline').disabled=!d.end
 $('back').disabled=d.tick===0
 $('undo').disabled=d.at==null
 $('where').textContent=world==='graph'?'36 nodes · layout only':d.history?d.shape[0]+' sites · periodic':d.shape[0]+' × '+d.shape[1]+' · periodic'
 const m=d.metrics
 const center=m.centers.length===1?m.centers[0].map(x=>fmt(x,1)).join(', '):'—'
 let last=wound()?['Winding',m.q==null?'—':(m.q>0?'+':'')+m.q]:m.gap!=null?['Gap',fmt(m.gap,2)]:['Center',center]
 if(breathing())last=['Polarization',m.polarization?.I.toExponential(3)??'Off patch']
 if(drifting())last=['Current / drift',m.drift?m.drift.j+' / '+m.drift.v:'Off cycle']
 const stats=[['Active sites',m.active],['Peak',fmt(m.peak)],['Regions',world==='graph'?'—':m.centers.length],last]
 $('metrics').innerHTML=stats.map(([a,b])=>'<div><span>'+a+'</span><b>'+b+'</b></div>').join('')
 $('definition').textContent=(breathing()?'All-channel norm':channels[0]==='A'?'|A|':'Primary norm')+' ≥ '+m.cutoff+(world==='graph'?' · arbitrary connectivity':' · connected sites')+(world==='square'?' · center loop only':moving()?' · loop at '+(m.loop?.join(', ')??'—'):'')
 if(drifting())$('definition').textContent='All-channel norm ≥ '+m.cutoff+(m.drift?' · left site '+m.drift.x+' · phase '+m.drift.phase+' · mask '+m.drift.mask:'')
 $('fingerprint').innerHTML='CSR '+d.csr.slice(0,14)+'…<br>g 11/32 · leak 1/2 · τ 2⁻²⁰<br>f64 · '+d.edits+' edits · '+d.reused+' ticks reused'
 $('comparison').textContent=d.at==null?'Keep an untouched twin at the same tick. Edit your branch and compare.':d.control?'Fork t '+d.at+' · '+d.changed+' sites differ (>10⁻⁹) · max |Δ| '+fmt(d.delta,6):'Before the fork at t '+d.at
 if(follow)selected=d.state.reduce((best,x,i)=>peak(x)>peak(d.state[best])?i:best,0)
 $('site').value=selected
 $('follow').classList.toggle('active',follow)
 $('values').innerHTML=d.state[selected].map((v,i)=>'<div class="row mono">'+channels[i]+'<div class="spacer"></div>'+fmt(v,7)+'</div><div class="meter"><i style="left:'+Math.min(50,50+50*v)+'%;width:'+50*Math.abs(v)+'%;background:'+(v>=0?mint:gold)+'"></i></div>').join('')
 draw()
}
async function update(action,params={},reset=false){
 if(busy)return
 busy=true;$('error').textContent=''
 try{
  d=await api(action,params)
  if(d.sid){sid=d.sid;catalog=d.catalog;$('anchor').hidden=!d.anchor}
  render(reset)
 }finally{busy=false}
}
async function idle(){
 pause()
 while(busy)await new Promise(r=>setTimeout(r,10))
}
async function load(config,t=0){
 await idle()
 await update('new',{config},true)
 if(t)await update('step',{n:t})
}
async function run(){
 if(playing){pause();return}
 playing=true;const version=++seq;$('play').textContent='Ⅱ Pause'
 while(playing&&version===seq){
  if(d.tick>=100000){pause();break}
  const hz=+$('speed').value,n=Math.min(100000-d.tick,Math.ceil(hz/24)),start=performance.now()
  await update('step',{n})
  await new Promise(r=>setTimeout(r,Math.max(0,1000*n/hz+start-performance.now())))
 }
}
function setup(id){
 const cv=$(id),w=cv.clientWidth,h=cv.clientHeight,k=Math.min(2,devicePixelRatio||1)
 cv.width=Math.round(w*k);cv.height=Math.round(h*k)
 const g=cv.getContext('2d');g.scale(k,k)
 return {g,w,h}
}
function stroke(g,x,y,u,v,c,width=1){
 g.strokeStyle=c;g.lineWidth=width;g.beginPath();g.moveTo(x,y);g.lineTo(u,v);g.stroke()
}
function dot(g,x,y,r,c,fill=true){
 g.beginPath();g.arc(x,y,r,0,tau);g.fillStyle=g.strokeStyle=c;g.lineWidth=1;fill?g.fill():g.stroke()
}
function text(g,s,x,y,c=muted,n=11){
 g.font=n+'px Consolas,monospace';g.fillStyle=c;g.textAlign='center';g.fillText(s,x,y)
}
function draw(){
 if(!d)return
 const {g,w,h}=setup('space'),cx=w/2,cy=h/2,r=Math.min(w*.42,h*.5-49)
 const ring=!!d.history,graph=world==='graph',layer=$('layer').value,N=d.state.length
 let size=Math.min(w-26,h-64)/d.shape[0]
 const place=(i,R=r)=>[cx+R*Math.sin(tau*i/N),cy-R*Math.cos(tau*i/N)]
 points=d.state.map((_,i)=>ring||graph?place(i):[cx+(i%d.shape[1]-(d.shape[1]-1)/2)*size,cy+(Math.floor(i/d.shape[1])-(d.shape[0]-1)/2)*size])
 if(ring||graph){
  for(const k of [.38,.68,1])dot(g,cx,cy,r*k,'#26404b',false)
  if(graph){for(const [a,b] of d.edges)stroke(g,...points[a],...points[b],a===selected||b===selected?'#72cabcaa':'#38596444')}
  if(ring){
   for(let i=0;i<N;i++){
    stroke(g,...place(i,r-12),...place(i,r+10),'#284352',i%4===0?3:1)
    if(i%8===0){const [x,y]=place(i,r+22);text(g,i,x,y+4)}
   }
   if(layer!=='diff'){
    for(let j=1;j<Math.min(d.history.length,24);j++){
     let row=d.history[d.history.length-1-j]
     g.globalAlpha=.42*(1-j/24)
     row.forEach((v,i)=>{if(Math.abs(v)>.015)dot(g,...place(i,r-17),1.3+2*Math.abs(v),v>0?mint:gold)})
    }
    g.globalAlpha=1
   }
   text(g,'SITE '+selected,cx,cy-r*.42)
   const v=d.state[selected],a=layer==='diff'&&d.control?v.map((x,i)=>x-d.control[selected][i]):v
   stroke(g,cx-r*.29,cy,cx+r*.29,cy,'#54717b');stroke(g,cx,cy-r*.29,cx,cy+r*.29,'#54717b')
   const x=cx+a[0]*r*.28,y=cy-(a[1]||0)*r*.28
   stroke(g,cx,cy,x,y,mint,2);dot(g,x,y,3,mint)
   text(g,channels.slice(0,2).join(' / ')+'   '+a.slice(0,2).map(x=>fmt(x,2)).join('  '),cx,cy+r*.49)
  }
 }
 const delta=(v,i)=>d.control?Math.max(...v.map((x,j)=>Math.abs(x-d.control[i][j]))):0
 d.state.forEach((v,i)=>{
  const [x,y]=points[i],r0=graph?6:ring?Math.max(3,r*.032):size*.44
  let value=peak(v),c=mint
  if(layer==='diff')value=delta(v,i)
  else if(layer==='phase'||layer==='q')c='hsl('+((Math.atan2(v[1],v[0])*360/tau+160)%360)+' 86% 67%)'
  else if(layer==='bond'){
   const u=d.state[i%d.shape[0]===d.shape[0]-1?i-d.shape[0]+1:i+1]
   value=v[0]*u[1]-v[1]*u[0]
  }else if(layer!=='activity')value=v[Number(layer)]
  else if(v[0]<0)c=gold
  if(value<0)c=gold
  const p=Math.min(1,Math.sqrt(Math.abs(value)))
  if(ring||graph)dot(g,x,y,r0,'#274350')
  else{g.fillStyle='#1b303d';g.fillRect(x-r0,y-r0,2*r0,2*r0)}
  if(p>0){
   g.globalAlpha=p
   if(p>.35){g.shadowColor=c;g.shadowBlur=11}
   if(ring||graph)dot(g,x,y,r0*(.55+.8*p),c)
   else{g.fillStyle=c;g.fillRect(x-r0,y-r0,2*r0,2*r0)}
   g.shadowBlur=0;g.globalAlpha=1
   if(!ring&&!graph&&size>17&&channels[0]==='x'){
    const a=Math.atan2(v[1],v[0]),ex=x+Math.cos(a)*r0*.74,ey=y-Math.sin(a)*r0*.74
    stroke(g,x,y,ex,ey,'#081e25',2);dot(g,ex,ey,2,'#081e25')
   }
  }
  if(d.control&&delta(v,i)>1e-9)dot(g,x,y,r0+1,blue,false)
 })
 if(layer==='q'&&d.metrics.loop){
  const [i,j]=d.metrics.loop,n=d.shape[0],r=d.metrics.q
  for(const y of i===n-1?[-1,i]:[i])for(const x of j===n-1?[-1,j]:[j]){
   const px=cx+(x+1-n/2)*size,py=cy+(y+1-n/2)*size
   dot(g,px,py,10,'#07111d');text(g,r==null?'?':r>0?'+1':r,px,py+4,'white',13)
  }
 }
 dot(g,...points[selected],(graph?6:ring?Math.max(3,r*.032):size*.44)+4,'white',false)
 $('legend').textContent=layer==='diff'?(d.control?'Absolute channel difference':'Fork and edit to compare'):layer==='q'?(moving()?'Strongest loop':'Center loop')+' · clockwise order':layer==='phase'?'Hue = angle · brightness = amplitude':layer==='bond'?'det(site, next) · horizontal bonds':(ring?'Faint trail · ':'')+'Mint +  /  Amber −'+(d.control?'  /  Blue Δ':'')
 if(!ring)return
 const a=setup('history'),sw=a.w/N,sh=a.h/64
 for(let i=0;i<N;i+=4)stroke(a.g,sw*i,0,sw*i,a.h,'#24343f')
 d.history.forEach((row,j)=>row.forEach((v,i)=>{
  if(!v)return
  a.g.globalAlpha=Math.sqrt(Math.abs(v));a.g.fillStyle=v>0?mint:gold
  a.g.fillRect(sw*i,(64-d.history.length+j)*sh,sw,Math.ceil(sh))
 }))
}
