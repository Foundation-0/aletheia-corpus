"""Trace the four vetoes separately. No test samples or prompt scoring."""
from fit52 import *
from quarantine54 import *
def run(stage,board,label):
    enc=Encoder('instruct',label)
    seed=SEEDS[0]
    def bank(part,nq,np):
        rows=original(seed,part)+list(extras(seed,part,nq,np))
        return [(x,y,s) for k,x,r,y,s in rows],audit(rows)
    td,t=bank('train',720,1000);vd,v=bank('validation',120,240)
    x,m,_,_=features(enc,td)
    mask=m[:,:,2]>0
    torch.manual_seed(seed+1)
    ptr=Biaffine(enc.d).cuda()
    ptr.adapt(x,mask)
    joint,tags,intent=supervision(td,m.size(1))
    k=m.size(1)
    dst=(joint-1)%k
    def objective(i):
        j,t,w,roles=ptr(x[i],m[i])
        candidates=(tags[i]==1)&(joint[i,None]>0)
        role_label=(torch.arange(k,device='cuda')==dst[i,None]).long()
        aux=F.cross_entropy(roles.transpose(1,2),role_label.masked_fill(~candidates,-100))
        return F.cross_entropy(j,joint[i])+2*F.cross_entropy(t.transpose(1,2),tags[i])+F.cross_entropy(w,intent[i])+aux
    optimize(ptr,len(x),12,.001,objective)
    del x,m
    with torch.no_grad():
        z,vm,extent,_=features(enc,vd)
        gold,_,_=supervision(vd,vm.size(1))
        joint,tags,intent,_=ptr(z,vm)
        top=joint[:,1:].argmax(1)+1
        tag=tags.argmax(2)*(vm[:,:,2]>0)
        masks=[joint.argmax(1)==0,intent.argmax(1)!=1,(tag>=2).sum(1)!=1,((tag==1)&(vm[:,:,0]!=0)).sum(1)<2]
        data=torch.stack([*(m.long() for m in masks), (top!=gold).long()],1).tolist()
        c=Counter(''.join(map(str,r)) for r in data[:-360])
        dump('SHADOW_STRICT.json' if stage=='strict' else 'SHADOW.json',dict(seed=seed,train=t,validation=v,bits=['joint_null','intent_veto','relation_count','entity_count','wrong_best_nonnull'],patterns=dict(c)))
        print(c)
    enc.finish()
    del enc.net,enc
