import sys,json,time; sys.path.insert(0,'../deliverable')
import independent_verifier as v
d=json.load(open('../deliverable/results.json')); c={x['key']:x for x in d['cells']}[sys.argv[1]+'@0.1']; n=int(sys.argv[2]); k=int(sys.argv[3]); t=time.time()
r=v.cracked(c,n,n,k); print(f"{sys.argv[1]:11s} n {n} crack {k}: heavy {r['K_heavy']*10:.3f} ({c['K_heavy']*10:.3f}) two {r['K_two']*10:.3f} ({c['K_two']*10:.3f}) res {r['residual']:.0e} 2a {2*r['a']:.2f} t {time.time()-t:.1f}")
