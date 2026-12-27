import sys,json,time; sys.path.insert(0,'../deliverable')
import independent_verifier as v
d=json.load(open('../deliverable/results.json')); cs={x['key']:x for x in d['cells']}
n,tip=sys.argv[1],int(sys.argv[2]); c=cs[n+'@0.1']; K=[]
for nx,ny,k in ((32,56,8),(64,112,16),(96,168,24)):
    t=time.time(); K.append(v.cracked(c,nx,ny,k,tip,grow=False)['K_heavy']*10); print(f"{n:11s} tip {tip} crack {k}: K_heavy {K[-1]:.4f} t {time.time()-t:.1f}",flush=True)
print(f"{n:11s} tip {tip} extrapolated 8,16: {2*K[1]-K[0]:.4f}  16,24: {3*K[2]-2*K[1]:.4f}  engine {c['K_tips'][tip][0]*10:.4f}")
