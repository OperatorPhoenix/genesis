$('mult').innerHTML=Array.from({length:8},(_,i)=>opt(i+1,i+1)).join('')
$('worlds').onclick=guard(async e=>{const k=e.target.closest('button')?.dataset.world;if(k)await load({world:k})})
$('reset').onclick=guard(()=>load({world,...(breathing()||drifting()?{stimulus:$('stimulus').value}:{}),seed:+$('seed').value,mult:+$('mult').value,direction:+$('dir').value,phase:+$('phase').value,...(catalog.roller?{heading:+$('heading').value,noise:+$('noise').value}:{})}))
$('play').onclick=guard(run)
for(const [id,n] of [['next',1],['batch',64]])$(id).onclick=guard(async()=>{await idle();await update('step',{n})})
async function seek(t){await idle();await update('seek',{t:Math.max(0,Math.min(d.end,t))})}
$('back').onclick=guard(()=>seek(d.tick-1))
$('timeline').onpointerdown=pause
$('timeline').onchange=guard(()=>seek(+$('timeline').value))
$('history').onclick=guard(e=>seek(d.tick-63+Math.floor(e.offsetY*64/$('history').clientHeight)))
$('layer').onchange=draw
$('space').onclick=guard(async e=>{
 const dist=([x,y])=>Math.hypot(x-e.offsetX,y-e.offsetY)
 selected=points.reduce((a,p,i)=>dist(p)<dist(points[a])?i:a,0)
 follow=false;render()
})
$('follow').onclick=()=>{follow=!follow;render()}
$('site').onchange=()=>{selected=Math.min(d.state.length-1,Math.max(0,Math.floor(+$('site').value)));follow=false;render()}
$('close').onclick=()=>$('modal').close()
$('terms').onclick=guard(async()=>{
 await idle()
 const a=await api('inspect',{site:selected,channel:+$('channel').value})
 const showFactor=n=>channels[n%channels.length]+'['+Math.floor(n/channels.length)+']'
 show('Receiver '+showFactor(a.row),'<p>Autonomous next value '+fmt(a.next,9)+' · before any recorded edit. Signals are signed. All terms add load, including shunts.</p>'+
 '<button id="cut">Mute checked terms for one tick</button><div id="impact"></div>'+
 table(['Cut','Weight','Sources','Signal','Load'],a.terms.map((t,i)=>['<input type="checkbox" name="cohort" value="'+i+'" '+(t.load?'checked':'')+'>',(t.sign===0?'shunt × ':t.sign>0?'+':'−')+t.m,t.factors.map(showFactor).join(' · '),fmt(t.signal,6),fmt(t.load,6)])))
 $('cut').onclick=guard(async()=>{
 const edges=Array.from(document.querySelectorAll('[name=cohort]:checked'),x=>+x.value)
 if(!edges.length||edges.length>16){$('impact').textContent='Choose 1–16 terms.';return}
 const r=await api('cut',{site:selected,channel:+$('channel').value,edges})
 $('impact').innerHTML='<p>Autonomous twin from current state · intact minus muted. Signal '+fmt(r.signal,6)+' · load '+fmt(r.load,6)+' · before shrink '+fmt(r.pre,8)+' · joint drop '+fmt(r.joint,8)+' · excess over singles '+fmt(r.interaction,8)+'</p>'+
 table(['Input','Value','Right slope','Zero input drop'],r.sources.map(([i,v,h,x])=>[showFactor(i),fmt(v,6),fmt(h,6),fmt(x,6)]))+
 table(['Tick +','Changed','First index','Peak Δ','Target Δ'],r.history.map(h=>[h.tick,h.count,h.first??'—',fmt(h.peak,7),fmt(h.target,7)]))
 })
})
$('edit').onclick=guard(async()=>{
 await idle();follow=false
 show('Edit site '+selected,'<p>Change this tick’s state in [−1, 1]. Editing a past tick replaces its future. A control is kept automatically on the first edit.</p>'+
 d.state[selected].map((x,i)=>'<label>'+channels[i]+'<input type="number" step="any" min="-1" max="1" id="v'+i+'" value="'+x+'"></label>').join('')+
 '<div class="row"><button class="primary" id="apply">Apply</button><button id="zero">Silence</button><button id="flip">Reverse signs</button></div>')
 $('zero').onclick=()=>channels.forEach((_,i)=>$('v'+i).value=0)
 $('flip').onclick=()=>channels.forEach((_,i)=>$('v'+i).value=-Number($('v'+i).value))
 $('apply').onclick=guard(async()=>{
  const values=channels.map((_,i)=>$('v'+i).valueAsNumber)
  if(values.some(v=>!Number.isFinite(v)||Math.abs(v)>1)){alert('Each coordinate must be between −1 and 1.');return}
  $('modal').close();await update('edit',{site:selected,values})
 })
})
for(const action of ['fork','undo'])$(action).onclick=guard(async()=>{await idle();await update(action);if(action==='undo'){$('layer').value='activity';draw()}})
$('save').onclick=guard(async()=>{await idle();download(await api('export'),world+'-'+d.tick)})
$('load').onclick=()=>$('file').click()
$('file').onchange=guard(async()=>{
 await idle()
 let file=$('file').files[0];$('file').value=''
 if(file)await update('restore',{record:JSON.parse(await file.text())},true)
})
$('research').onclick=guard(async()=>{
 await idle()
 show('Discovery bench','<p><a href="/research.html">Research instruments ↗</a> · <a href="/encounters.html">Encounter archive ↗</a></p><p>Run an isolated CPU experiment. Architecture search screens cubic rules with no preferred spatial direction. Validation tests the pinned result and a separate filtered variant. Load a trial to replace the paused world.</p><div class="row" id="experiments"><button id="find">Search architectures</button><button id="verify">Validate motion</button><button id="scan">Ignition sweep</button><button id="check">Controls</button></div><div id="result"></div>')
 const result=$('result')
 async function test(kind){
  result.textContent=kind==='architectures'?'Screening symmetric interactions and replaying survivors…': 'Evolving comparison worlds…'
  const buttons=$('experiments').querySelectorAll('button')
  buttons.forEach(b=>b.disabled=true)
  let a
  try{a=await api(kind)}catch(e){result.textContent=e.message;return}finally{buttons.forEach(b=>b.disabled=false)}
  if(result!==$('result'))return
  const head='<p>'+a.protocol+'</p><button id="receipt">Save evidence</button>'
  if(kind==='architectures'){
   result.innerHTML=head+'<h3>'+a.seeds+' seeds · '+a.hits.length+' hits · '+a.wiring_count+' wirings</h3><p>'+a.interior.toLocaleString()+' interior choices and '+a.exterior.toLocaleString()+' exterior choices before pruning. The two signed rules reverse the clock. Each has four spatial rotations. Load the positive clock family below.</p>'+
    table(['CSR','Seed (45°)','Δ row, col','Turn',''],a.hits.map(r=>[r.csr.slice(0,8),r.angles.join(' '),r.offset.join(', '),r.trial.quarter*90+'°',r.trial.quarter===1?'<button data-heading="'+({'0,1':1,'1,0':2,'0,-1':3,'-1,0':4})[r.offset.join(',')]+'">Load</button>':'']))
   result.querySelectorAll('[data-heading]').forEach(b=>b.onclick=guard(async()=>{$('modal').close();await load({world:'roller',heading:+b.dataset.heading})}))
  }else if(kind==='validate'){
   result.innerHTML=head+'<h3>'+a.orbits.length+' clean orbits · '+a.orbits[0].ticks+' ticks each</h3><p>Both winding signs, rest and four headings, two grid sizes. The buffered version adds a local cubic stage and moves every other tick. Noise recovery below is a finite test, not a stability proof.</p>'+
     table(['Rule','Seed','Noise','Matched'],a.noise.map(r=>[r.buffered?'Buffered':'Direct',r.heading?'East':'Rest','±'+r.epsilon,r.matched+'/'+r.trials]))
  }else if(kind==='sweep'){
   result.innerHTML=head+'<h3>Interference ring · 96 ticks</h3>'+table(['m','Start','Outcome','Sites','Δ / 4t',''],a.results.map((r,i)=>[r.config.mult,r.config.world==='spark'?'seed '+r.config.seed:r.config.direction>0?'phase +':'phase −',r.verdict,r.sites,r.shift4??'—','<button data-run="'+i+'">Load</button>']))
   result.querySelectorAll('[data-run]').forEach(b=>b.onclick=guard(async()=>{$('modal').close();await load(a.results[+b.dataset.run].config,a.ticks)}))
  }else{
   result.innerHTML=head+'<h3>Clock • break opposing signs at t = 2</h3>'+table(['Seed','Edit','Q₀','Q₂','Q₁₂₈','Peak'],a.square.map(r=>[r.direction,r.knockout?'yes':'no',r.q0,r.q2,r.q128??'undefined',fmt(r.peak)]))+
   '<h3>Attraction • separation in sites</h3>'+table(['Tick','Pair','Isolated controls'],a.attraction.map(r=>[r.t,fmt(r.pair_gap),fmt(r.isolated_gap)]))
  }
  $('receipt').onclick=()=>download(a,kind)
 }
 $('scan').onclick=guard(()=>test('sweep'));$('check').onclick=guard(()=>test('controls'))
 $('find').onclick=guard(()=>test('architectures'));$('verify').onclick=guard(()=>test('validate'))
})
window.addEventListener('resize',()=>{
 const rail=$('worlds'),active=rail.querySelector('.active')
 if(active)rail.scrollLeft=active.offsetLeft-rail.offsetLeft-(rail.clientWidth-active.offsetWidth)/2
 draw()
})
document.addEventListener('keydown',e=>{if(e.code==='Space'&&!$('modal').open&&!['BUTTON','INPUT','SELECT'].includes(e.target.tagName)){e.preventDefault();$('play').click()}})
const preset=location.search.slice(1)
guard(()=>['return','momentum','carrier','detuned','breather','weakened','insulated'].includes(preset)?load({world:preset}):new URLSearchParams(location.search).has('retention')?load({world:'breather'}):new URLSearchParams(location.search).has('rolling')?load({world:'roller'}):load({world:'wave'},48))()
