'use strict';
// Run with Node.js on the accompanying reader: node tests/measurements.js measurements.html
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
if(!process.argv[2])throw Error('Provide the reader HTML path.');
const html=fs.readFileSync(process.argv[2],'utf8');
const parts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)];
assert.equal(parts.length,1);
const el=()=>({children:[],setAttribute(k,v){this[k]=v},appendChild(o){this.children.push(o)}});
const els=Object.fromEntries([...html.matchAll(/\sid="([A-Za-z0-9_-]+)"/g)].map(m=>[m[1],el()]));
const document={getElementById(id){assert.ok(els[id],id);return els[id]},documentElement:{},createElement:el};
const c={document};vm.createContext(c);
vm.runInContext(parts[0][1]+'\nthis.api={read,match,tag,selector,bits,hex,s00,m09,move};',c);
const {read,match,tag,selector,bits,hex,s00,m09,move}=c.api;
const N=65536, S=new Uint16Array(N), M=new Uint16Array(N), next=new Uint16Array(N);
// Independently derive neighbour parity and maximal occupied sites from coordinates.
const coords=Array.from({length:16},(_,i)=>[3-(i>>2),1-(i>>1&1),1-(i&1)]);
const above=coords.map(p=>coords.reduce((m,q,j)=>p!==q&&p.every((v,k)=>v<=q[k])?m|1<<j:m,0));
const adj=coords.map(p=>coords.reduce((m,q,j)=>p.reduce((d,v,k)=>d+Math.abs(v-q[k]),0)===1?m|1<<j:m,0));
const symbol='01232367293B3DEF';
for(let w=0;w<N;w++){
 S[w]=parseInt(w.toString(16).padStart(4,'0').split('').map(v=>symbol[parseInt(v,16)]).join(''),16);
 for(let i=0;i<16;i++)if(w&(1<<i)){
   next[w]^=adj[i];if(!(above[i]&w))M[w]|=1<<i;
 }
 assert.equal(move(w),next[w]);assert.equal(s00(w),S[w]);assert.equal(m09(w),M[w]);
 const b=i=>(w>>>i)&1;
 assert.equal(tag(w),(b(1)!==b(2)?b(1):b(9))+2*(b(5)!==b(6)?b(5):b(13)));
}
function reference(x,m){
 const r=[];for(let i=0;i<(m===6?6:m===3?3:4);i++){
 let s=S[x],y=M[x];
 if(m===9){if(i<2)s=null;y%=16}
 else if(m>4){y%=16;if(i>=2)s%=16}
 if(m===7&&i===2)s=null;
 if(m===6&&i>=2){s=null;if(i<4)y=null}
 r.push([s,y]);x=next[x]
 }return r
}
for(const m of [3,4,8,7,6,9]){
 const bare=new Set(),tagged=new Set();
 const fixtures=[0x033F,0x3F0C,0x03A3,0x03C3,0x05A5,0x05C5,0x3003,0,65535];
 const records=new Map(fixtures.map(x=>[JSON.stringify(reference(x,m)),[]]));
 for(let w=0;w<N;w++){
  const key=JSON.stringify(read(w,m));
  assert.equal(key,JSON.stringify(reference(w,m)));
  assert.equal(selector(w,m),tag(m===9?next[next[w]]:w));bare.add(key);tagged.add(key+'/'+selector(w,m));
  if(records.has(key))records.get(key).push(w)
 }
 for(const x of fixtures){
  const row=read(x,m);assert.deepEqual(Array.from(match(row,m)),records.get(JSON.stringify(row)));
 }
 assert.equal(tagged.size,m===3?64512:N);
 assert.equal(bare.size,({3:58135,4:61268,8:59044,7:58208,6:58564,9:58564})[m]);
 console.log('PASS',m===9?'Six_in_four':m,N,bare.size,tagged.size);
}
for(const [w,t] of [[0x03A3,'11'],[0x03C3,'01'],[0x05A5,'10'],[0x05C5,'00'],[0x033F,'11'],[0x3F0C,'10']])assert.equal(bits(tag(w)),t);
for(const lang of ['en','de']){
 els[lang].onclick();assert.equal(document.documentElement.lang,lang);
 els.examples.children[6].onclick();els.three.onclick();
 assert.ok(els.answer.innerHTML.includes('3003 / A003'));
 for(const mode of ['four','compact','seven','six','joint']){
  els[mode].onclick();assert.ok(!els.answer.innerHTML.includes('A003'));assert.ok(els.answer.innerHTML.includes('3003'));
  assert.equal((els.readings.innerHTML.match(/—/g)||[]).length,mode==='six'?6:mode==='seven'?1:mode==='joint'?2:0)
 }
 els.entry.value='fffF';els.form.onsubmit({preventDefault(){}});assert.ok(els.answer.innerHTML.includes('FFFF'));
 els.entry.value='bad!';els.form.onsubmit({preventDefault(){}});assert.ok(els.problem.textContent.length);
}
console.log('PASS controls and fixtures');
for(const lang of ['en','de']){
 els[lang].onclick();
 els.examples.children[4].onclick();els.joint.onclick();
 assert.equal(els.tagChoice.value,'2');
 assert(els.tagAnswer.textContent.endsWith('033F'));
 els.tagChoice.value='0';els.tagChoice.onchange();
 assert(els.tagAnswer.textContent.endsWith('035F'));
 els.tagChoice.value='1';els.tagChoice.onchange();
 assert(!els.tagAnswer.textContent.includes('→'));
}
console.log('PASS early selector 10 for 033F, 00 for 035F and 01 rejected');
