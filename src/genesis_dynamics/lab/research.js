'use strict'
const $=id=>document.getElementById(id)
const put=(p,name,text)=>{const e=document.createElement(name);e.textContent=text;p.append(e);return e}
const box=()=>put($('result'),'article','')
const fmt=n=>typeof n==='number'&&!Number.isInteger(n)?Number(n.toPrecision(5)):n
function table(title,heads,rows){
 const el=box();put(el,'h3',title)
 const t=put(el,'table',''),tr=put(t,'tr','')
 heads.forEach(x=>put(tr,'th',x))
 rows.forEach(row=>{const a=put(t,'tr','');row.forEach(v=>put(a,'td',fmt(v)??'—'))})
 return el
}
function options(p,label,values,cb){
 const s=put(put(p,'label',label),'select','')
 values.forEach(x=>put(s,'option',String(x)))
 s.onchange=cb;return s
}
const description=t=>put($('result'),'p',t)
const views={
 T02(r){
 description('Exterior readings exclude the two original sites. A dash means no event observed by tick three.')
 table('First exterior difference vs full merger',['Masks','Exterior tick','Merger tick'],r.examples.map(x=>[x.masks,x.first||'—',x.merger||'—']))
 table('One-bit differences',['First exterior tick','First merger','Pairs'],r.rows.filter(x=>x.distance===1).map(x=>[x.first_exterior_by_three||'—',x.merge||'—',x.count]))
 table('Tick one images',['Left / right','Starts','Internal','Exterior','Joint'],r.groups.map(x=>[x.flags,x.n,...x.sizes]))
 },
 E14(r){
 description('Trial 19424 with a supplied field and feedback. The search tested '+r.rows.length+' distinct rules. Selected emission, spread, range, sign, gain and delay = '+r.best.params.join(', ')+'. The separate open search retained '+r.open.cells.length+' behavior bins.')
 table('Last 342 of 520 ticks',['Preparation','Ablation','Travel','Exterior peak','Cycle'],r.durability.map(x=>[x.stimulus,x.case,x.net342,x.outcome.outer,x.outcome.cycle]))
 table('Matched reset · receiver window retained, field erased',['Preparation','Gap','Phase','Release','Peak interaction','Final error','Alone','After exposure'],r.release.map(x=>[x.stimulus,x.gap,x.phase,x.release,x.peak.toExponential(2),x.retained.toExponential(2),...x.outcomes.map(y=>y.drift??'Unresolved')]))
 },
 E15(r){
 description('Float32 synchronous batches · '+r.batch+' inputs · CPU '+(r.cpu_seconds*1000).toFixed(2)+' ms for '+r.ticks+' ticks. Device times include state readback and exclude allocation. '+(r.uuid||'CPU only'))
 table('Device comparison',['Backend','Ticks','Identical','Bytes','Milliseconds'],r.gpu.map(x=>[x.name,x.ticks,x.accepted,x.bytes,x.seconds*1000]))
 table('Deadzone boundary',['Input','Output'],r.threshold.map(x=>x.map(v=>v.toExponential(9))))
 },
 E11(r){
 description(r.scope)
 table('Predict one mechanism from another',['Readout','Transferred to','Max error'],['periods','delays'].flatMap(k=>r.probes[k].map((x,i)=>[k,i+2,x.max_error])))
 table('Final weighted networks',['Sites','Initial density','Rule','Degree','Largest fraction','Clustering','Diameter','Reached','Local ticks'],r.graphs.map(x=>{const a=x.records.at(-1);return [x.n,x.p,x.mode,a.degree,a.largest,a.clustering,a.diameter,a.reached,a.ruler]}))
 },
 E12(r){
 description('A phase ring drives a two-stage delay. Input ports alias existing coordinates. Compare the assembled circuit against the component histories.')
 table('One-step interval tests',['Output range','Admitted','Contained'],r.contracts.map(x=>[x.emit.join(' … '),x.admit.join(' … '),x.holds]))
 table('Flat history',['Tick',...r.origin.map(a=>a[0]+' '+a[2])],r.history.map((a,i)=>[i+1,...a]))
 const s=options(box(),'Component',Object.keys(r.components),draw)
 function draw(){
 const parent=s.parentElement.parentElement
 while(parent.nextSibling)parent.nextSibling.remove()
 table('Incoming terms',['Target','Sign, multiplicity, factors'],r.components[s.value].map((a,i)=>[i,JSON.stringify(a)]))
 }
 draw()
 },
 E13(r){
 const p=r.program
 description('Supplied parity circuit · '+p.status+' symbolic result. Power and clock pulses are part of the apparatus. Trace begins after initialization.')
 put(box(),'pre',p.code)
 table('Decoded frames',['Input','State','Output','Expected'],p.inputs.map((x,i)=>[x.bit,p.states[i].odd,p.outputs[i].parity,r.reference[i]]))
 const ctrl=box(),b=put(ctrl,'button','Previous'),next=put(ctrl,'button','Next microtick'),s=put(ctrl,'input','')
 s.type='range';s.min=0;s.max=p.history.length-1;s.value=0;s.setAttribute('aria-label','Circuit microtick')
 b.onclick=()=>{s.stepDown();draw()};next.onclick=()=>{s.stepUp();draw()};s.oninput=draw
 function draw(){
 while(ctrl.nextSibling)ctrl.nextSibling.remove()
 const i=+s.value
 table('Microtick '+i+' / '+s.max,['Receiver','State','Next drive','Incoming terms'],p.history[i].map((v,j)=>[j,v,p.drive[i]?.[p.sens.indexOf(j)]??0,JSON.stringify(p.wiring[j])]))
 description(r.reason)
 }
 draw()
 },
 E09(r){
 description('Activity sums absolute coordinate changes. The latch first cleared 0.5 after 64 ticks at '+r.threshold+' initial amplitude on the tested grid. '+r.scope)
 table('Matched 64 ticks',['Start','Activity','Endpoint','Return','Travel','Activity at 16 sites'],r.worlds.map(x=>[x.tag,x.activity.path,x.activity.net,x.activity.return,x.distance,x.at_16?.path]))
 table('Alternating source',['Connected','Source active','Source','Load','Reset'],r.cycles.map(a=>[a.connected,a.active,a.source,a.load,a.reset_cost]))
 },
 E10(r){
 description('Clock order is supplied for the two-coordinate controls. The particle periods are measured from sign recurrences on identical wiring.')
 table('Measured recurrences',['Flanks','Ticks'],r.observed.map(x=>[x.stimulus,x.period]))
 table('After two sweeps',['Setting','Commutes','First then second','Second then first'],r.pairs.map((x,i)=>[i?'Coupled':'Independent',x.same,...x.runs.slice(0,2).map(a=>a.history.at(-1).join(' · '))]))
 table('Leaky latch',['Rate','Float32 after 6 ticks'],r.latch.map(x=>[x.rate,x.f32.at(-1)]))
 },
 E07(r){
 description('The active oracle reads the full output vector in '+r.probe_count+' calls. Each recorded episode supplies the initial state, drive and successor. Hidden channels use a separate zero-threshold model.')
 table('Recorded episodes · integer fit',['Noise bound','Matched edges','Rounding error'],r.noise.map(a=>[a.eps,a.correct,a.error]))
 table('Pole ambiguity',['Supplied pairs','Recovered pairs'],r.poles.map(x=>[JSON.stringify(x.planted),JSON.stringify(x.inferred.map(a=>[a.m1,a.m2_int]))]))
 table('Scalar minor oracle',['Accepted','Reason','Edges'],r.forest.map(x=>[x.accepted,x.reason,JSON.stringify(x.edges)]))
 },
 E08(r){
 description(r.scope+' The second model bit describes a disconnected hidden loop.')
 table('Model 00 · hypotheses left',['View','After calibration','Next probe','Final'],r.trials.slice(0,6).map(x=>[x.view,x.log[0].remaining.length,x.log[1]?.probe,x.remaining.length]))
 table('Motion from observed shifts',['Past steps','Preparation','Ambiguous words','Tested','Misses'],r.validation.map(x=>[x.width,x.stimulus,x.ambiguous,x.tested,x.failures.length]))
 },
 E06(r){
 description('Observed shifts divide the recurrent masks into '+r.sizes.join(' → ')+' classes. Six consecutive steps determine the next step on these isolated cycles. A collision can leave this domain.')
 table('Same rest seed · measured after tick 5',['Sites','Flanks','Phase','Drift','Travel in 1,026 ticks'],r.tests.map(x=>[x.n,({pulse:'A B',negative:'B A',none:'None'})[x.stimulus],x.release.phase,x.release.v,x.end.unwrapped-x.release.unwrapped]))
 table('Isolated motion challenged on pairs',['Trial','First raw failure','First support failure'],r.encounters.map(x=>[x.id,x.first_raw,x.first_support_failure]))
 const s=options(box(),'Trace',r.tests.map(x=>x.n+' · '+x.stimulus),draw)
 function draw(){
 const t=r.tests[s.selectedIndex]
 while(s.parentElement.parentElement.nextSibling)s.parentElement.parentElement.nextSibling.remove()
 table('Measured history',['Tick','Sign mask','Cycle','Phase','Left site','Unwrapped','Current','Corrected position'],t.prefix.map((a,i)=>[i,a?.mask,a?.cycle,a?.phase,a?.x,a?.unwrapped,a?.j,a?.corrected]))
 }
 draw()
 },
 E05(r){
 description('Counts use all channels. Each threshold changes the observation only. A merge, split or missing link ends a track. Undefined winding remains blank.')
 table('Same wiring, different starts',['Start','Active indices','Observed Betti numbers'],r.topology.prepared.map((x,i)=>[i,x.active,x.nerve.betti]))
 table('Final regions by cutoff',['Encounter','Earlier label','> 0','> .001','> .25','Ambiguous links at .001'],r.records.map(x=>[x.key,x.original,...x.levels.map(l=>l.counts.at(-1)),x.levels[1].ambiguities]))
 },
 E04(r){
 description('The first receiver difference is split in a fixed order. Pool the two isolated signal and load sums, shrink once, then admit mixed products. Muting edges and zeroing source coordinates answer different questions.')
 table('Planted controls',['Silenced input','Factual','Twin'],r.twins.map((x,i)=>[['Source','Equal bystander','Shunt'][i],x.factual_observed_next_z,x.counterfactual_twin_next_z]))
 for(const e of r.encounters)table(e.key+' · tick '+e.tick,['Row','Measured Δ','Pooling','Additional terms','First cut effect'],e.rows.map(x=>[x.row,x.raw,x.pooled,x.extra,x.cut?.joint]))
 },
 E01(r){
 description('A pulse can shift the activity center without moving the support. Compare phase and timing before interpreting a displacement.')
 table('Positive horizontal probe · site (5,7), x channel',['Heading','Phase','Vertical slope','Horizontal slope'],r.samples.filter(x=>x.site.join()==='5,7,0'&&x.sign===1).map(x=>[x.heading?'East':'Still',x.phase,...x.center]))
 table('Dimer control',['Amplitude','Sign','Centroid change','Support shift'],r.dimer.map(x=>[x.a,x.sigma,x.centroid,x.support_shift]))
 const ctrl=box(),mode=options(ctrl,'Intervention',['kick','port','edit','mute'],draw),phase=options(ctrl,'Phase',[0,1,2,3],draw)
 function draw(){
 while(ctrl.nextSibling)ctrl.nextSibling.remove()
 table('48-tick responses',['Heading','Site','Channel','Input','Duration','Peak error','Last error','Last shift'],r.probes.filter(x=>x.mode===mode.value&&x.phase===+phase.value).map(x=>[x.heading?'East':'Still',x.site,x.channel,x.amplitude,x.duration,Math.max(...x.error),x.error.at(-1),x.shift.at(-1)]))
 }
 draw()
 },
 E02(r){
 description('A three-site loop stores a signed imbalance while its shape recovers. Both controls keep a four-tick clock. Only one keeps the initial polarization.')
 table('Memory ablation · 1,024 ticks',['Rule','First I','Final I','4-step error','2-step error','Shift'],r.controls.map(x=>[x.name,x.first,x.last,x.return_error,x.half_error,x.shift]))
 table('Pulse response · 256 ticks',['Sites','Rule','Phase','Side','Pulse','Final I','Max drift'],r.rows.map(x=>[x.n,x.name,x.phase,x.side,x.epsilon,x.last,x.drift]))
 },
 T01(r){
 description('A signed pulse writes an internal record in a traveling two-site cell. The displacement remains one site per tick. Detection requires 33 consecutive matching observations.')
 table('Two-site ignition',['Start','Right','Left','Extinct','Other'],['independent','quadrature'].map(k=>[k,...['right','left','extinct','other'].map(t=>r.ignition.filter(x=>x.kind===k&&x.tag===t).length)]))
 table('Modified coupling · 512 ticks',['Direction','First I','Final I','Displacement'],r.detuned.map(x=>[x.side,x.first_I,x.final_I,x.travel]))
 table('Pulse response',['Size','Direction','Phase','Pulse','Final I','Max drift','Displacement'],r.pulses.map(x=>[x.n,x.side,x.phase,x.pulse,x.final_I,x.error,x.travel]))
 },
 E03(r){
 description('The signed roller has a separate small-disturbance bound. The positive-box test refuses a negative edge. Sampled perturbations only check the predicted behavior.')
 table('Quadratic latch',['Multiplicity','Isolated positive roots'],Object.entries(r.roots).map(([m,x])=>[m,x.length]))
 table('Pre-step forcing · 128 ticks on, 32 off',['Heading','Phase','Seed','Peak error','Final error'],r.forced.map(x=>[x.heading?'East':'Still',x.phase,x.seed,Math.max(...x.errors),x.errors.at(-1)]))
 }
}
let ledger=[],ticket=0
function list(){
 $('nav').replaceChildren()
 for(const r of ledger.filter(x=>JSON.stringify(x).toLowerCase().includes($('query').value.toLowerCase()))){
 const b=put($('nav'),'button','');put(b,'b',r.id);b.append(r.mechanism)
 b.className=(r.receipt?'available ':'')+(r.id===location.hash.slice(1)?'selected':'')
 b.onclick=()=>location.hash=r.id
 }
}
async function show(){
 const k=++ticket
 list()
 const r=ledger.find(x=>x.id===location.hash.slice(1))||ledger[0]
 $('result').replaceChildren();$('meta').textContent='';$('receipt').hidden=true
 $('id').textContent=r.id+'  /  '+r.status
 $('title').textContent=r.mechanism
 $('context').textContent=[r.owner,r.scope,r.evidence,r.gap].filter(Boolean).join(' · ')
 $('command').replaceChildren()
 put($('command'),'p',r.command?'Reproduce from tools/atlas_tools':'Next action')
 put($('command'),'code',r.command||r.action)
 if(!r.receipt)return
 const envelope=await (await fetch('/bench/'+r.id)).json()
 if(ticket!==k)return
 if(views[r.id])views[r.id](envelope.result)
 else put(box(),'pre',JSON.stringify(envelope.result,null,2))
 $('meta').textContent='Python '+envelope.python.split(' ')[0]+' · NumPy '+envelope.numpy+' · '+envelope.elapsed.toFixed(2)+' s · '+r.sha256.slice(0,16)
 $('receipt').hidden=false;$('raw').textContent=JSON.stringify(envelope,null,2)
}
$('query').oninput=list
window.onhashchange=show
fetch('/bench/').then(x=>x.json()).then(x=>{ledger=x;if(!location.hash)location.hash='E02';else show()}).catch(e=>description(e.message))
