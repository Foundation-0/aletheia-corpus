from scout import *
import json;T=np.array(json.load(open(sys.argv[1]))["T_core"])
import flint as f
R=f.fmpz_mpoly_ctx.get(tuple('abcdefgh'))
for i in range(3):
 U=np.rollaxis(T,i)
 print(Counter(rank((x@U.reshape(8,64)).reshape(8,8),p) for x in list(it.product(range(p),repeat=8)) ) for p in [])
 for p in (2,3): print(p,Counter(rank((x@U.reshape(8,64)).reshape(8,8),p) for x in list(it.product(range(p),repeat=8))))
 L=[[sum(int(v)*x for v,x in zip(U[:,j,k],R.gens())) for k in range(8)]for j in range(8)]
 D={0:1}
 for row in L:
  D={m:sum((-1)**((m>>(j+1)).bit_count())*row[j]*D[m^(1<<j)] for j in range(8) if m>>j&1) for m in range(256) if m.bit_count()==next(iter(D)).bit_count()+1}
 for p in [0,2,3]:
  V=f.nmod_mpoly_ctx.get(tuple("abcdefgh"),p).from_dict({e:int(v)%p for e,v in D[255].to_dict().items()}) if p else D[255]
  print(p,[(len(z),z.total_degree(),e,str(z)[:100]) for z,e in V.factor()[1]])
