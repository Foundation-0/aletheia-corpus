"""Last layer cache perturbations. Only the first 32 rows supply pilot labels."""
import torch
from data import hub,check,timed
from textdata import tokens,fit_temperature,measure,free

REV="060db6499f32faf8b98477b0a26969ef7d8b9987"
ARMS=["raw","static_dark","prefix_pilot","iso_shrink","orth","scramble","shuffle"]

def match(a,b):
    return a*(b.norm(dim=(-1,-2),keepdim=True)/a.norm(dim=(-1,-2),keepdim=True).clamp_min(1.e-12))

class Pilot:
    def __init__(self,clean,bits):
        # [record, store, head, time, coordinate]
        self.bits=bits
        x=clean.float() if bits else clean[:,1:].float()
        check(x.size(-2)==32,"calibration prefix")
        if bits:
            bounds=torch.quantile(x.transpose(0,2).flatten(2,3),torch.tensor([.01,.99],device="cuda"),dim=2,keepdim=True)
            self.lo,hi=bounds.transpose(1,2)
            self.step=(hi-self.lo).clamp_min(1.e-5)/(2**bits-1)
        q=self.quant(x)
        self.dark=(x-q).mean((0,3),keepdim=True)
        centred=q-q.mean(3,keepdim=True)
        gram=(centred.mT@centred).mean(0)
        self.basis=torch.linalg.eigh(gram).eigenvectors[...,-4:].contiguous()
        self.rotation=torch.linalg.qr(torch.randn_like(gram)).Q
        self.perm=torch.randperm(64,device="cuda")
        self.shuffle=torch.randperm(32,device="cuda")
        self.eye=torch.eye(4,device="cuda")

    def quant(self,x):
        if not self.bits:
            step=x.abs().amax((2,4),keepdim=True).clamp_min(1.e-6)/7
            out=(x/step).round().clamp(-7,7)*step
        else:
            codes=((x-self.lo)/self.step).round().clamp(0,2**self.bits-1)
            out=codes*self.step+self.lo
        return out.bfloat16().float()

    def affine(self,x,q,arm):
        check(x.size(-2)==32 and q.shape==x.shape,"pilot rows")
        bias=(x-q).mean(3,keepdim=True)
        centred=q-q.mean(3,keepdim=True)
        err=x-q-bias
        offset=self.dark+.125*(bias-self.dark)
        if arm=="iso_shrink":
            gain=(centred*err).sum((-2,-1),keepdim=True)/(centred.square().sum((-2,-1),keepdim=True)+1.e-6)
            return offset,gain
        z=centred@self.basis
        gram=z.mT@z
        reg=gram.diagonal(dim1=-2,dim2=-1).mean(-1,keepdim=True).unsqueeze(-1).clamp_min(1.e-6)
        factor=torch.linalg.solve_ex(gram+2*reg*self.eye,z.mT).result
        matrix=self.basis@(factor@err)
        if arm=="orth":
            return offset@self.rotation,self.rotation.mT@matrix@self.rotation
        if arm=="scramble":
            return offset[...,self.perm],matrix[...,self.perm,:][...,self.perm]
        if arm=="shuffle":
            false=self.basis@(factor@(x[...,self.shuffle,:]-q))
            return offset,match(false,matrix)
        return offset,matrix

    def apply(self,cache,arm,head=None,record=None):
        layer=cache.layers[-1]
        x=torch.stack((layer.keys,layer.values),1) if self.bits else layer.values[:,None]
        x=x.float()
        check(tuple(x.shape[2:])==(2,192,64),"two heads")
        q=self.quant(x)
        if arm=="static_dark":
            q[...,32:,:]+=self.dark
        elif arm!="raw":
            pilot=q[...,:32,:]
            offset,gain=self.affine(x[...,:32,:],pilot,arm)
            suffix=q[...,32:,:]
            h=suffix-pilot.mean(3,keepdim=True)
            update=h*gain if arm=="iso_shrink" else h@gain
            suffix.add_(offset+update)
        if head is not None:
            q[:,:,1-head]=x[:,:,1-head]
        out=q.bfloat16()
        if record is not None:
            residual=(x-out.float())[...,32:,:].double()
            mean=residual.mean(3).square().sum(-1)
            point=residual.square().mean(3).sum(-1)
            record.extend(torch.stack((mean,point),1).cpu().tolist())
        if self.bits:
            layer.keys=out[:,0].contiguous()
        layer.values=out[:,-1].contiguous()

@torch.inference_mode()
def run(s):
    from transformers import AutoModelForCausalLM
    root=next(hub.glob("models--*/snapshots/"+REV))
    report=dict(revision=REV,regimes={})
    model=AutoModelForCausalLM.from_pretrained(str(root),local_files_only=True,
             dtype=torch.bfloat16,attn_implementation="sdpa").eval().cuda()
    cal,dev,test=[tokens(root,report,part,start,n,257).cuda() for part,start,n in
        (("train",65536,128),("validation",32768,8),("test",131072,32))]
    def collect(ids):
        last=model.model(input_ids=ids[:,:32],use_cache=True).cache.layers[-1]
        return torch.stack((last.keys,last.values),1)
    prefixes=torch.cat([collect(ids) for ids in cal.split(8)])
    def evaluate(ids,op=None,arm=None,head=None,record=None):
        outputs=[]
        for batch in ids.split(4):
            cache=model.model(input_ids=batch[:,:192],use_cache=True).cache
            if op is not None:
                op.apply(cache,arm,head,record)
            h=model.model(input_ids=batch[:,192:256],cache=cache,use_cache=True)
            outputs.append(model.lm_head(h.last_hidden_state).flatten(0,1).cpu())
        return torch.cat(outputs)
    ref=evaluate(test)
    ops={key:Pilot(prefixes,bits) for key,bits in (("A",0),("B3",3),("B4",4))}
    for regime,op in ops.items():
        data=report["regimes"][regime]=dict(quality={},errors={})
        for arm in ARMS:
            data["errors"][arm]=[]
            quality=data["quality"][arm]={}
            for head in (None,0,1):
                temp=fit_temperature(evaluate(dev,op,arm,head),dev[:,193:])
                z=evaluate(test,op,arm,head,data["errors"][arm] if head is None else None)
                quality["both" if head is None else str(head)]=measure(z,ref,test[:,193:],temp)
                del z
            print(regime,arm,quality["both"]["kl"],quality["both"]["ppl"],flush=True)
    del ref,prefixes
    free()
    def generate(op,arm,prompt,n):
        result=model(input_ids=prompt,use_cache=True,logits_to_keep=1)
        op.apply(result.cache,arm)
        ids=[result.logits[:,-1].argmax(-1,keepdim=True)]
        for _ in range(n-1):
            result=model(input_ids=ids[-1],cache=result.cache,use_cache=True,logits_to_keep=1)
            ids.append(result.logits[:,-1].argmax(-1,keepdim=True))
        return torch.cat(ids,1)
    for rep in (-1,0,1,2):
        for regime,op in ops.items():
            j=(rep*2)%len(ARMS)
            prompt=(dev[:1] if rep<0 else test[rep:rep+1])[:,:192]
            n=16 if rep<0 else 64
            for arm in ARMS[j:]+ARMS[:j]:
                generated=[]
                row=timed(s,n,lambda:generated.append(generate(op,arm,prompt,n)))
                row.update(regime=regime,arm=arm,round=rep,ids=generated[0].flatten().tolist())
    return report
