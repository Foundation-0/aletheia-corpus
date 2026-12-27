from dataclasses import replace
import os,sys
sys.path.insert(0,os.getcwd())
from verify_tfp6_s8_codesign import *
f=Fraction
def spec(i):
 return DoryLayerCertSpec(i, i in dict((j,k) for j,k,_ in DORY_23_DOWN_PROJ_X100),14<=i<=37, f(-1,32),f(817,10000),f(10),12288 if i in {j for j,_,_ in DORY_23_DOWN_PROJ_X100} else 3072, True,f(0),QInterval(f(-2),f(2)),f(1,8))
a=[spec(i) for i in range(52)]
def change(i,**kw):
 b=a.copy(); b[i]=replace(b[i],**kw); return b
for x in (change(1,k_acc_dim=-131072,ane_dot_bound_q=f(32768)),change(1,k_acc_dim=-2**32,ane_dot_bound_q=f(64364)),[],a[:-1],[a[1],a[0]]+a[2:],change(11,pass0_leak_coeff_q=f(2121,10000)),change(1,claimed_diff_bound_q=float('inf'))):
 print(verify_dory_52_layer_stack(x)[:2])
l=[(1,f(1))];z=ExactQZonotope(f(0),l);l.clear();print('list radius',zono_radius(z),'iterator radius',zono_radius(ExactQZonotope(f(0),iter([(1,f(1))]))))
print('square reused',zono_chebyshev_square(ExactQZonotope(f(0),((1,f(1)),)),1))
sp=[QInterval(f(-10000),f(10000))]*2
e=[DiffEdge(0,1,f(-1)),DiffEdge(1,0,f(-1))]
for edges in (e,[DiffEdge(0,1,float("nan"))],iter(e)):
 print(bounded_relax_diff_edges(sp,edges)[0])
print(verify_part_b_zonotope_and_dory52()['dory_52_layer_cert'])
