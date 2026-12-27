import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from energy import *
nl=load('proof_tile'); b=Bench('./simdbg',nl)
open('qnets.txt','w').write(' '.join(str(b.ids[nl['names'][f'u_v.s[{j}].u.q{i}'][0]]) for j in range(31) for i in range(3)))
rng=Random(9); vr=[random_words(rng,8,0) for _ in range(8)]; vb=random_words(rng,8)
print(simulate(b,vr,vb,10,w=4,seed=0)[0])
