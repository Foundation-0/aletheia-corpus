"""Repeats every number, table and figure of the article (version 1.0).

   python3 run_all.py          about 12 minutes on two cores (1000 made-up matrices in place of 4000, Table 3 taken from results/versions.txt if it is there)
   python3 run_all.py full     about 30 minutes (everything)"""
import subprocess,sys,os,time
from concurrent.futures import ThreadPoolExecutor
here=os.path.dirname(os.path.abspath(__file__)); os.chdir(here); os.makedirs('results',exist_ok=True); py=sys.executable; FULL='full' in sys.argv; W=min(os.cpu_count() or 1,4); bad=[]
os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
def run(cmd,out,inp=None,err=None):
    t=time.time()
    with open('results/'+out,'w') as f: r=subprocess.run(cmd,stdout=f,stderr=open(err,'w') if err else subprocess.STDOUT,stdin=open(inp) if inp else None)
    print('%-46s %-20s %s %.0f s'%(' '.join(os.path.basename(c) for c in cmd)[:46],out,'ok' if r.returncode==0 else 'FAILED',time.time()-t),flush=True)
    if r.returncode: bad.append(out)
def prog(n,*a): run([py,n+'.py',*a],n+'.txt')
def pool(jobs):
    with ThreadPoolExecutor(W) as e: list(e.map(lambda j:j[0](*j[1:]),jobs))
# 1. what others need
pool([(prog,n) for n in('model','oneloop','so10chk')]); prog('grid'); prog('fast'); pool([(prog,n) for n in('readr','final','kdata')])
for c,o in(('scan.c','scan'),('scan18.c','scan18'),('scan5.c','scan5')): run(['gcc','-O3','-o',o,c,'-lm'],'gcc_%s.txt'%o)
for e in('.003','.005','.01'): run([py,'scan_in.py','11.276',e],'in%s.txt'%e)
for L in('10.9','11.1','11.2','11.26','11.35','11.5','11.7'): run([py,'scan_in.py',L,'.005'],'inL%s.txt'%L)
run([py,'scan18_in.py'],'in18.txt')
# 2. the rest, side by side
S=[('main',['20000','0','0','1','2','1'],'.005','made_up_best.txt'),('err03',['20000','0','0','1','2'],'.003',None),('err10',['20000','0','0','1','2'],'.01',None),('null13',['20000','1','0','1','3'],'.005',None),('window',['20000','2','0','1','4'],'.005',None),('unary03',['20000','0','1','1','5'],'.003',None),('unary05',['20000','0','1','1','5'],'.005',None),('unary10',['20000','0','1','1','5'],'.01',None),('own',['20000','0','0','0','6'],'.005',None),('own_unary',['20000','0','1','0','6'],'.005',None)]
jobs=[(prog,'kchance','4000' if FULL else '1000')]+([(prog,'versions')] if FULL or not os.path.exists('results/versions.txt') else [])
jobs+=[(prog,n) for n in('relax','krobust','form23','common','kchoice','struct_rel','structure','vclock','carriers','share','stretch','waves','vary','dcp','drop','therr','relerr','reltab','mdfix','contact','relations','blind','export','bits','now','eon','down','reply','offdiag','finite','flux','turns','count','index','balance','critical','last','line','ends','fixby','onezero','condbits','strongcp','asked','zero','qwen','rounds89','loops','level','locked','darkcount','darkcount96','feedback','beads','nonumber','ksens')]
jobs+=[(run,['./scan']+a,'scan_%s.txt'%n,'results/in%s.txt'%e,d) for n,a,e,d in S]+[(run,['./scan','4000','0','0','1','7'],'scan_L%s.txt'%L,'results/inL%s.txt'%L) for L in('10.9','11.1','11.2','11.26','11.35','11.5','11.7')]+[(run,['./scan5','6000','0','0','1','9'],'scan5.txt','results/in.005.txt'),(run,['./scan18','4000','0','0','1','1'],'scan18.txt','results/in18.txt')]
pool(jobs)
# 3. tables, figures, checks
pool([(prog,n) for n in('mktable','poster','fig_twice','fig1','fig2','fig3','fig_field','fig_matrix','fig_eon','fig_count','fig_level','fig_social')]); prog('check')
print(open('results/check.txt').read().strip().splitlines()[-1]); print('failed steps:',len(bad),*bad)
