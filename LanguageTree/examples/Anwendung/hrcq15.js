/* HRC-Q 015.1. The caller supplies the agreed catalogue of term names.
   The last endpoint is cached. There is no global table of histories. */
function makeH15(names) {
  "use strict";
  const VERSION = "HRCQ-015.1";
  const modes = ["set","order","tree","set_id","order_id","tree_id"];
  const perm = [
    [[]], [[0]], [[0,1],[1,0]],
    [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
  ];
  const hex = x => x.toString(16).toUpperCase().padStart(4,"0");
  const width = n => n === 1 ? 0 : (n-1).toString(2).length;
  function must(ok,message) {
    if (!ok) throw new RangeError(message);
  }
  function word(value) {
    if (Number.isInteger(value) && value >= 0 && value <= 65535) return value;
    must(typeof value === "string" && /^[0-9A-Fa-f]{4}$/.test(value),"16-bit word required");
    return parseInt(value,16);
  }
  function anchor(x) {
    let a = 0;
    for (let j=0; j<16; j++) if (x & (32768 >> j)) a ^= 16+j;
    return a;
  }
  const dict = new Map();
  for (const [label,choices] of Object.entries(names)) {
    const x = word(label);
    must(x !== 0 && label === hex(x) && anchor(x) === 0,"Bad catalogue word");
    must(Array.isArray(choices) && choices.length > 0 &&
         choices.every((v,i)=>typeof v === "string" && v.length && (!i || v > choices[i-1])),
         "Use sorted distinct family codes");
    dict.set(x,choices.slice());
  }
  must(dict.size === 185,"185 nonzero D4 terms required");
  const words = [...dict.keys()].sort((a,b)=>a-b);

  function shortest(x) {
    if (x === 0) return [[]];
    if (dict.has(x)) return [[x]];
    const result = [];
    for (const a of words) {
      const b = x^a;
      if (b>a && dict.has(b)) result.push([a,b]);
    }
    if (result.length) return result;
    for (let i=0; i<words.length; i++) {
      const a=words[i];
      for (let j=i+1; j<words.length; j++) {
        const b=words[j], c=x^a^b;
        if (c>b && dict.has(c)) result.push([a,b,c]);
      }
    }
    must(result.length,"No shortest decomposition");
    return result;
  }

  let cache;
  function plan(end,mode) {
    must(modes.includes(mode),"Unknown mode");
    const x = word(end);
    must(anchor(x)===0,"End outside the XOR closure");
    if (!cache || x!==cache.x) cache={x,sets:shortest(x),byMode:new Map()};
    if (cache.byMode.has(mode)) return cache.byMode.get(mode);
    const sets = cache.sets, s=sets[0].length;
    const named=mode.endsWith("_id"), unordered=mode.startsWith("set");
    const orders = unordered ? [perm[s][0]] : perm[s];
    const groups = mode.startsWith("tree") && s===3 ? ["L","R"] : [""];
    const off = [0];
    let n=0;
    for (const terms of sets) {
      let size=groups.length*orders.length;
      if (named) for (const t of terms) size*=dict.get(t).length;
      n+=size;
      off.push(n);
    }
    const p={end:hex(x),mode,sets,orders,groups,off,n,w:width(n),named,unordered};
    cache.byMode.set(mode,p);
    return p;
  }
  function count(end,mode="order") { return plan(end,mode).n; }
  function bits(end,mode="order") { return plan(end,mode).w; }
  function at(end,rank,mode="order") {
    const p=plan(end,mode);
    must(Number.isInteger(rank) && rank>=0 && rank<p.n,"Rank outside the fibre");
    return {v:VERSION,mode,end:p.end,side:p.w ? rank.toString(2).padStart(p.w,"0") : ""};
  }
  function unpack(packet) {
    must(packet && typeof packet==="object" && !Array.isArray(packet) &&
      Object.keys(packet).sort().join(",")==="end,mode,side,v" &&
      ["end","mode","side","v"].every(k=>Object.prototype.hasOwnProperty.call(packet,k) &&
          typeof packet[k]==="string"),"Expected four string fields");
    const {v,mode,end,side}=packet;
    must(v===VERSION,"Wrong packet version");
    const p=plan(end,mode);
    must(p.end===end && side.length===p.w && !/[^01]/.test(side),"Noncanonical packet");
    const r=parseInt("0"+side,2);
    must(r<p.n,"Unused rank");
    let i=0, hi=p.sets.length;
    while (i+1<hi) {
      const mid=(i+hi)>>1;
      if (p.off[mid]<=r) i=mid;
      else hi=mid;
    }
    const terms=p.sets[i], g=p.groups.length;
    const group=p.groups[(r-p.off[i])%g];
    const block=(p.off[i+1]-p.off[i])/p.orders.length;
    const order=p.orders[Math.floor((r-p.off[i])/block)];
    let k=Math.floor(((r-p.off[i])%block)/g);
    const steps=new Array(terms.length);
    for (let j=order.length-1; j>=0; j--) {
      const a=terms[order[j]], labels=dict.get(a);
      steps[j]={word:hex(a),name:p.named ? labels[k%labels.length] : ""};
      if (p.named) k=Math.floor(k/labels.length);
    }
    return {steps,group};
  }

  function repack(history,mode="order") {
    must(history && Array.isArray(history.steps) && history.steps.length<=3,"Expected up to three steps");
    const {steps,group=""}=history;
    const seq=[], namesByWord=new Map();
    let x=0;
    for (const step of steps) {
      must(step && typeof step==="object" && Object.prototype.hasOwnProperty.call(step,"word"),"Word missing");
      const a=word(step.word), name=step.name===undefined ? "" : step.name;
      must(dict.has(a) && !namesByWord.has(a),"Only distinct nonzero D4 terms accepted");
      must(typeof name==="string","Expected a family code");
      x^=a;
      seq.push(a);
      namesByWord.set(a,name);
    }
    const p=plan(x,mode);
    const sorted=seq.slice().sort((a,b)=>a-b);
    const i=p.sets.findIndex(t=>t.length===sorted.length && t.every((a,j)=>a===sorted[j]));
    must(i>=0,"Not a shortest D4 derivation");
    const h=p.groups.indexOf(group);
    must(h>=0,"Group must be L/R exactly for a three-term tree");
    const order=p.unordered ? sorted : seq;
    let r=p.orders.findIndex(row=>row.every((j,k)=>sorted[j]===order[k]));
    must(r>=0,"Invalid order");
    for (const a of order) {
      const name=namesByWord.get(a);
      if (p.named) {
        const labels=dict.get(a), label=labels.indexOf(name);
        must(label>=0,"One valid family per term required");
        r=r*labels.length+label;
      } else must(name==="","Use an _id mode to keep names");
    }
    return at(x,p.off[i]+p.groups.length*r+h,mode);
  }
  function expression(history) {
    const z=history.steps.map(s=>(s.name ? s.name+"/" : "")+s.word);
    if (!z.length) return "∅";
    if (history.group==="L") { z[0]="("+z[0]; z[1]+=")"; }
    if (history.group==="R") { z[1]="("+z[1]; z[2]+=")"; }
    return z.join(" ⊕ ");
  }
  return Object.freeze({count,bits,at,unpack,repack,expression});
}
if(typeof module!=='undefined')module.exports=makeH15;
