import sys,time; sys.path.insert(0,'.')
from yosys_verify_zeroskip import *
nl=json.load(open('netlists/di_zeroskip_mac8.json')); c=Core(nl); fn=function_checker(c)
# structured reference: same row order as the datapath
S="""wire [15:0] r0=ACC[7:0]+A[3:0]*B[1:0]; wire [15:0] r1=r0+((A[3:0]*B[3:2])<<2);
wire [15:0] r2=(ACC&16'hff00)+r1+((A[7:4]*B[1:0])<<4); wire [15:0] r3=r2+((A[7:4]*B[3:2])<<6);
wire [15:0] r4=r3+((A*B[5:4])<<4); wire [15:0] want=r4+((A*B[7:6])<<6);"""
f2=fn.replace("wire [15:0] want = ACC + A*B;",S)
f3=fn.replace("wire [15:0] want = ACC + A*B;","wire [15:0] want=(((ACC+A*B[1:0])+((A*B[3:2])<<2))+((A*B[5:4])<<4))+((A*B[7:6])<<6);")
def r(n,f,ys):
    log,_=yosys("read_verilog -sv chk.v\nhierarchy -check -top fn\nproc\nflatten -noscopeinfo\nopt_clean\n"+ys+"tee -o /dev/stdout stat\n",{"chk.v":ENC+f}); return n,set(re.findall('SAT proof finished.*',log))
import resource
def cpu(j):
    a=resource.getrusage(resource.RUSAGE_CHILDREN); t=time.time(); x=r(*j); b=resource.getrusage(resource.RUSAGE_CHILDREN)
    return x, round(b.ru_utime-a.ru_utime,1), round(time.time()-t,1)
import concurrent.futures as cf
if __name__=='__main__':
    q='sat -set T 2 -set A %d -prove ok 1 fn\n'
    J=[('%s A%d'%(n,a),f,q%a) for a in (171,93) for n,f in (('plain',fn),('lanes',f2),('rows',f3))]
    J+=[('opt lanes A171',f2,'opt -full\n'+q%171),('abc lanes A171',f2,'techmap\nopt -full\nabc -g AND,XOR\nopt_clean\n'+q%171),
        ('fixabc A171',f2,'connect -set A 8\'d171\nconnect -set T 2\'d2\ntechmap\nopt -full\n sat -prove ok 1 fn\n')]
    with cf.ProcessPoolExecutor(4) as P:
        for x in cf.as_completed([P.submit(cpu,j) for j in J]): print(x.result(),flush=True)
