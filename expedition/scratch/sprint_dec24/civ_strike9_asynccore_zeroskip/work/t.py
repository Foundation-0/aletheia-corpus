import sys,time; sys.path.insert(0,'.')
from yosys_verify_zeroskip import *
nl=json.load(open('netlists/di_zeroskip_mac8.json')); c=Core(nl); fn=function_checker(c)
def r(n,ys):
    t=time.time(); log,_=yosys("read_verilog -sv chk.v\nhierarchy -check -top fn\nproc\nflatten -noscopeinfo\nopt_clean\n"+ys,{"chk.v":ENC+fn}); return n,round(time.time()-t,1),re.findall(r'(\d+) variables and (\d+) clauses',log),re.findall('SAT proof finished.*',log)
J=[('base',''),('ok','sat -set T 2 -set A 171 -prove ok 1 fn\n'),('vac','sat -set T 2 -set A 171 -prove vac 1 fn\n'),('optok','opt -full\nsat -set T 2 -set A 171 -prove ok 1 fn\n')]
with ThreadPoolExecutor(4) as P:
    for x in P.map(lambda j:r(*j),J): print(x)
