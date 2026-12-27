import sys,time,json;sys.path.insert(0,'.')
import yosys_verify_zeroskip as y
with open('netlists/di_zeroskip_mac8.json') as f:c=y.Core(json.load(f))
fn=y.function_checker(c); w=y.wide_checker(c)
def run(a):
 t=time.time();v,mod,out,extra=a
 try:print(y.sat_run(v,[(extra+out,mod,out,'vac',extra)]),time.time()-t,flush=True)
 except Exception as e:print(e,flush=True)
jobs=[(w,'fn','ok','-set T 2'),(fn,'fn','ok','-set T 1'),(fn,'fn','apart',''),(y.PRODUCT,'algebra','ok','')]
with y.ThreadPoolExecutor(3) as p:list(p.map(run,jobs[:1]))
