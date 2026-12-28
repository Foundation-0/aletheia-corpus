import glob, pathlib, json, subprocess, itertools,hashlib
from pre import protocol
from collections import Counter
B=pathlib.Path(__file__).parent
def produce(a,removed,side):
 rem=set(removed)
 old=a['checks']
 h={s:[[q for q in r if q not in rem] for r in rs if s!=side or not rem.intersection(r)]for s,rs in old.items()}
 h={s:[[q-sum(v<q for v in rem)for q in r] for r in rs]for s,rs in h.items()}
 n=a['n']-len(rem)
 return dict(n=n,k=n-sum(map(len,h.values())),d=9,w=6,period=1,checks=h,source=key,cut=removed,side=side)
def test(obj,target):
 obj['d']=target
 test=subprocess.run([B/'prove','find'],input=protocol(obj),text=True,capture_output=True)
 print(s,q,[r.split()[1]for r in test.stdout.splitlines()[1:]])
 return 0
 if test.returncode:
  if not 'shorter logical' in test.stderr: print('FAIL',test.stderr);raise ValueError()
  return 0
 label=f"{obj['n']}-{obj['k']}-{target}"
 print('FOUND',label,obj['source'],obj['side'],obj['cut'],test.stdout,flush=True)
 (B/(label+'.cut')).write_text(json.dumps(obj))
 (B/(label+'.answer')).write_text(test.stdout)
 return 1
if __name__=='__main__':
 for key,p,t in [('154-22-10-b',11,9),('216-36-10',18,9),('228-38-10',19,9),('240-40-10',20,9),('204-34-10',17,9),('168-24-10',12,9),('238-34-12',17,10),('128-16-9',8,8),('192-24-11',12,10),('208-26-11',13,10),('224-28-11',14,10)]:
  a=json.loads((B/(key+'.json')).read_text())
  print(key,flush=True)
  for s,q in itertools.product('XZ',range(0,a['n'],p)):
   obj=produce(a,[q],s)
   test(obj,2)
