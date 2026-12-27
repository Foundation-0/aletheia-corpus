import sys,json
sys.path.insert(0,'.')
import yosys_verify_asynccore as v
src=v.read_rtl()
def check(top,rtl,path):
 n=v.synth(top,rtl)
 if top=="di_mac8_stage" and not path.startswith("mutants/"):
  n["depth"]=None
 if not path.startswith("mutants/") and (top.startswith('di_cca') or top=='di_mac8'):
  with open("netlists/"+path+"_local.json") as f:
   if n!=json.load(f):raise ValueError(path)
  n=v.protect(n)
 with open("netlists/"+path+".json") as f:
  if n!=json.load(f):raise ValueError(path)
 print(path,'same netlist')
jobs=[(t,src,t) for t in v.TOPS]+[(t,v.mutate_rtl(src,e),name) for name,t,d,e in v.MUTANTS]
with v.ThreadPoolExecutor(4) as pool:
 for f in [pool.submit(check,t,s,n if n in v.TOPS else 'mutants/'+n) for t,s,n in jobs]:
  f.result()
