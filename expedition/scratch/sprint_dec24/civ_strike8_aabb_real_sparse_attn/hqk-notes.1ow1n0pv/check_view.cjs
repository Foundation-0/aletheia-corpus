const {chromium}=require("playwright");
(async()=>{const browser=await chromium.launch({executablePath:'/usr/bin/chromium',args:['--disable-gpu','--disable-dev-shm-usage']});
try {
const page=await browser.newPage()
let errs=[]
page.on('pageerror',e=>errs.push(e.message))
await page.goto('file://'+process.cwd()+'/explorer.html')
const end=await page.locator('#hqkRows tr').last().innerText()
console.log('Default screen',end)
if (!end.includes('32.231%')) throw Error('3B 32K')
await page.locator('#controls select').nth(0).selectOption('1.5B')
await page.locator('#controls select').nth(4).selectOption('Two boxes')
console.log('Grid',await page.locator('#mean0').textContent(),'Corpus', await page.locator('tbody:not(#hqkRows) tr').last().innerText())
const draws=await page.evaluate(()=>{
 let n=0
 for(let a=0;a<3;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<3;d++)for(let e=0;e<3;e++){
  const x=[a,b,c,d,e]
  document.querySelectorAll('#hqkControls select').forEach((s,i)=>s.selectedIndex=x[i])
  screenTable()
  if (get('hqkRows').children.length!==12 || get('hqkRows').innerText.includes('NaN')) throw Error('screen')
  n++
 }
 return n
})
console.log('Valid configurations',draws)
if(errs.length||draws!==108||await page.locator('tbody:not(#hqkRows) tr').count()!==15||await page.locator('button').count()!==672)throw Error(JSON.stringify(errs))
}finally{await browser.close()}
})()
