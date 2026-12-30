// Local offline arithmetic and interaction check. No browser or graphics driver needed.
const fs=require("node:fs");
const vm=require("node:vm");
const html=fs.readFileSync("envelope.html","utf8");
const meta=JSON.parse(fs.readFileSync("certificate/meta.json","utf8"));
const script=html.split("<script>")[1].split("</script>")[0];
function element(value=""){return {value, appendChild(){}, setAttribute(k,v){this[k]=String(v)}}}
const ids={g:element("2000")};
const buttons=["0","1000","2000","3000"].map(element);
const doc={getElementById:k=>(ids[k]??=element()),querySelectorAll:()=>buttons,createElementNS:()=>element()};
const ctx={document:doc};
vm.runInNewContext(script,ctx);
for(let i=0;i<=3000;i++){
 const k=BigInt(i);
 const [m,z]=meta.chords[Math.min(Math.floor(i/1000),2)].map(BigInt);
 ids.g.value=String(i);
 ids.g.oninput();
 const [a,b]=ids.formula.textContent.trim().split(/\s+/).pop().split("/").map(BigInt);
 if(a*16000n*1000000000n!==b*(16000n*z+k*m))throw Error("interpolation "+i);
 if(ids.guide.x1!==ids.marker.cx||ids.guide.y1!==ids.marker.cy)throw Error("guide");
}
for(const [i,button] of buttons.entries()){
 button.onclick();
 if(button["aria-pressed"]!=="true"||ids.g.value!==String(1000*i))throw Error("button");
}
console.log("PASS 3001 exact slider fractions and 4 knot controls");
