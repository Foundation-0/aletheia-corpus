import sys,time; sys.path.insert(0,'.')
from yosys_verify_zeroskip import *
nl=json.load(open('netlists/di_zeroskip_mac8.json')); c=Core(nl); fn=function_checker(c)
def r(n,ys):
    t=time.time(); log,_=yosys("read_verilog -sv chk.v\nhierarchy -check -top fn\nproc\nflatten -noscopeinfo\nopt_clean\n"+ys,{"chk.v":ENC+fn}); return n,round(time.time()-t,1),set(re.findall('SAT proof finished.*',log))
J=[]
for a in (171,255,93):
    J+=[('A%d'%a,'sat -set T 2 -set A %d -prove ok 1 fn\n'%a),
     ('A%d b76 x4'%a,''.join('sat -set T 2 -set A %d -set B[7:6] %d -prove ok 1 fn\n'%(a,k) for k in range(4))),
     ('A%d b30 x16'%a,''.join('sat -set T 2 -set A %d -set B[3:0] %d -prove ok 1 fn\n'%(a,k) for k in range(16))),
     ('A%d b74 x16'%a,''.join('sat -set T 2 -set A %d -set B[7:4] %d -prove ok 1 fn\n'%(a,k) for k in range(16)))]
with ThreadPoolExecutor(12) as P:
    for x in P.map(lambda j:r(*j),J): print(x)
