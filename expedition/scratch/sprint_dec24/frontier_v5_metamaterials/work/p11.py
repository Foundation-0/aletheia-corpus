import sys,json,time; sys.path.insert(0,'../deliverable')
import independent_verifier as v
d=json.load(open('../deliverable/results.json')); cs={x['key']:x for x in d['cells']}
n=sys.argv[1]
for nx,ny,k in ((96,96,32),(96,160,32),(32,56,8),(64,112,16),(128,224,32)):
    t=time.time(); print(f"{n:11s} nx {nx} ny {ny} crack {k}: G/(K2/E) {v.release_rate(cs[n+'@0.1'],nx,ny,k):.4f}  t {time.time()-t:.1f}",flush=True)
