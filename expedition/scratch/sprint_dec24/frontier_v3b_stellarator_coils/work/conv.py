import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
import near_axis_theory as T
s=T.make_second_order(*T.derive())
for N,e,b in ((2,.7,.1),(3,1.1,-.3),(4,.8,.2)):
    for n in (41,61):
        print(N,n,['%.6f'%((lambda a:abs(a['iota'])/(a['B20var']*abs(a['tau']).max())*2*(N*N-1)/(2*N*N-1))(s([1,k/(N*N-1)],[0,k/(N*N-1)],N,e,b,n))-1) for k in (8e-3,4e-3,2e-3,1e-3,5e-4)])
