import sys
sys.path.insert(0,'.')
import yosys_verify_asynccore as v
from concurrent.futures import ThreadPoolExecutor
for t in ('di_cca8','di_cca16','di_mac8'):
 n=v.protect(v.synth(t,v.read_rtl()))
 v.save_netlist('../work/'+t+'.json',n)
 c=v.core_of(n)
 print(t, v.census(n)[0],n['depth'])
 ts,gs,p=v.acknowledgement(c)
 print(len(ts),p)
 def go(i):
  r=v.sat_run('\n'.join(ts[i:i+10]),gs[2*i:2*i+20])
  for k,o in r.items():
   if o==k.startswith('vacuous'):
    print(k,o)
    open('../work/'+t+k+'.sv','w').write(ts[[q[0] for q in gs].index(k)//2])
 with ThreadPoolExecutor(5) as pool:
  list(pool.map(go,range(0,len(ts),10)))
