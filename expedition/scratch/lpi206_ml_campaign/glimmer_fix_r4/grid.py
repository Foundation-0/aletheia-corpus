import torch,sys
sys.path.insert(0,'scripts')
import cathedral as c
torch.set_num_threads(1)
gen=torch.Generator().manual_seed(206)
for spread in (1.40625,2.,4.,8.):
 w=torch.randn(32,128,64,generator=gen)
 w=(w/w.abs().amax(1,keepdim=True)).bfloat16()
 x=torch.randn(32,256,64,generator=gen)
 x=x/x.abs().amax(1,keepdim=True)
 x[:,:,::11]*=spread
 x=x.bfloat16()
 h=c.metric(x.float())
 steps=c.plan(h)
 smooth=(x.float().abs().amax(1,keepdim=True)/w.float().abs().amax(1,keepdim=True)).sqrt()
 stats={}
 d,q,s=c.select(w,h,smooth,steps,4,True,stats)
 def score(r):
  e=w.float()-r
  return ((e@h)*e).sum((-1,-2))
 base=score(q.float()*s.float()/d)
 wide=(2.1*smooth.log2()).round().clamp(-4,4).exp2()
 alt=score(c.schur(w,wide,steps)[2])
 print('spread',spread,stats,'active',int((d!=1.).sum()),'wider improves',int((alt<base).sum()),'wider worse',int((alt>base).sum()),'ratio',float(alt.sum()/base.sum()))
