"""Fit per-descriptor PCA and a diagonal Gaussian mixture by EM (all on fit only)."""
import torch,numpy as np,time
from model import Kernels,dense,DEFAULT,transform,pcs

def gather(imgs,k,count=16384,per=256,mode=1,fine=128,mod=None):
    groups=[]
    t=time.time()
    for j in range(0,count,64):
        ids=np.arange(j,j+64)*(196608//count)
        rgb=torch.as_tensor(imgs[ids],device='cuda')
        parts=dense(k,rgb,DEFAULT,mode,fine)
        if mod: parts=mod(parts)
        l=parts[2][0].float()
        if not j:
            w=(192/l[:,5].clamp(min=20))**1.5*l[:,6]
            w[l[:,5]<=fine]*=.25
        idx=torch.multinomial(w,64*per,replacement=True).view(64,per)
        groups.append([x[torch.arange(64,device='cuda')[:,None],idx].flatten(0,1) for x in parts])
    out=[torch.cat(t) for t in zip(*groups)]
    torch.cuda.synchronize()
    print("gather",len(out[0]),time.time()-t)
    return out

def pca(x,d,scale):
    x=x[:524288].float()
    mean=x.mean(0)
    if scale:
        sc=x.std(0).clamp(min=.001)
    else: sc=torch.ones_like(mean)
    z=(x-mean)/sc
    val,r=torch.linalg.eigh(z.T@z/len(z))
    print('pca',d, val[-1].item(),val[-d].item(),float(val[-d:].sum()/val.sum()))
    return (r[:,-d:]/sc[:,None]/val[-d:].clamp(min=1e-7).sqrt()).half(),mean

def projection(raw,sd,cd,extra):
    s,c,l=raw
    d=sd+cd+len(extra)
    par={}
    off=torch.zeros(d,device='cuda')
    if sd:
        par['P']=s.new_zeros(s.size(1),d)
        m,u=pca(s,sd,False)
        par['P'][:,:sd]=m
        off[:sd]=-u@m.float()
    if cd:
        par['Q']=c.new_zeros(96,d)
        m,u=pca(c,cd,True)
        par['Q'][:,sd:sd+cd]=m
        off[sd:sd+cd]=-u@m.float()
    L=off.new_zeros(8,d)
    if extra:
        u=l[:,extra].float()
        std=u.std(0)
        L[list(extra),torch.arange(sd+cd,d)]=1/std
        off[sd+cd:]=-u.mean(0)/std
    par.update(L=L,off=off)
    return par

def em(x,k,fac,floor=.10,it=30):
    n,d=x.shape
    z=torch.cat((x,x.square()),1).half()
    # progressive sample size, uniform initial variances
    mu=x[torch.randperm(n,device='cuda')[:k]].float()
    var=torch.ones_like(mu)
    prior=torch.ones_like(mu[:,0])/k
    for i in range(it):
        num=min(n, max(k*256,131072)*2**(i//6))
        A,b=transform(mu,var,prior,fac)
        H=x.new_zeros((k,d*2)); w=x.new_zeros(k)
        for t in z[:num].split(65536):
            q=(t@A.half()).float().add_(b).softmax(-1)
            w+=q.sum(0)
            H+=torch.mm(q.half().T,t,out_dtype=torch.float32)
        dead=w<3
        prior=w.clamp(min=3)/num
        mu,e=(H/w.clamp(min=1)[:,None]).chunk(2,1)
        var=(e-mu*mu).clamp(min=floor)
        mu=torch.where(dead[:,None],x[:k],mu)
        var=torch.where(dead[:,None],torch.ones_like(var),var)
        if i==it-1 or i==9:
            print("em",i,"count",num,"dead",int(dead.sum()),"avg var",round(var.mean().item(),3),"nll offset",float((var.log().sum(1)*prior).sum()))
    A,b=transform(mu,var,prior,fac)
    return dict(M=A.half(),bias=b,mu=mu,iv=var.rsqrt(),ip=prior[None,:,None].rsqrt().contiguous())

def fit(raw,sd=60,cd=0,extra=(0,1,2,3),k=256,floor=.1,spatial=1.,color=1.,it=30):
    t=time.time()
    print('vocab',sd,cd,extra,k,floor,spatial,color,it)
    p=projection(raw,sd,cd,extra)
    x=torch.cat([pcs(parts,p) for parts in zip(*(x.split(262144) for x in raw))])
    fac=x.new_ones(x.shape[1])
    fac[sd:sd+cd]=color
    fac[sd+cd:]=spatial
    p.update(em(x,k,fac,floor,it))
    torch.cuda.synchronize()
    print('elapsed',time.time()-t)
    return p

def sample():
    return np.memmap('sample.rgb','uint8','r').reshape(-1,384,384,3)

if __name__=='__main__':
    torch.manual_seed(0)
    torch.cuda.init()
    k=Kernels()
    raw=gather(sample(),k)
    for key,sd,cd in [('s',60,0),('c',0,60),('j',48,12),('a',60,16)]:
        torch.save(fit(raw,sd,cd),key+'.pt')
