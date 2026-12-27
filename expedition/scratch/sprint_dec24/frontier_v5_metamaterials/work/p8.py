import sys,json,time; sys.path.insert(0,'../deliverable')
import independent_verifier as v
d=json.load(open('../deliverable/results.json')); c={x['key']:x for x in d['cells']}[sys.argv[1]+'@0.1']; n,k,tip=map(int,sys.argv[2:5]); t=time.time()
r=v.cracked(c,n,n,k,tip); print(f"PERIODIC {sys.argv[1]:11s} tip {tip} n {n} crack {k}: heavy {r['K_heavy']*10:.3f} two {r['K_two']*10:.3f} t {time.time()-t:.1f}",flush=True)
