"""Regularized discriminant from one set of pooled observations."""
import os,sys,json,shutil
from pathlib import Path
import torch as t
import numpy as np
from lab import tick,span,targets,pred
from fit import dual,order,unitblocks,adjust,solve,merge,nums
from post import condition,table,matrix
from quantify import shape
import deployed as M
import sample as s
t.set_grad_enabled(False)
t.manual_seed(0)

def read(i,name,final):
    """Keep data that would crowd out a Gram matrix on CPU."""
    path=name+str(i)
    with open(path+'.json') as f:meta=json.load(f)
    a,b,d,n=map(meta.get,['start','stop','dim','n'])
    assert 0<n<=len(s.fit) and a==(16000+n)*i//2 and b==(16000+n)*(i+1)//2
    off=16000 if i==0 and not final else 0
    if d<=126000:
        raw=np.memmap(path+'.i8',mode='c',dtype='i1',shape=(b-a,d))
        x=t.from_numpy(raw[off:]).cuda()
    else:
        data=np.fromfile(path+'.i8',dtype='i1',offset=off*d)
        x=t.from_numpy(data.reshape(b-a-off,d))
    ids=order[a+off:b]
    y=t.tensor(s.y[ids],device='cuda')
    total=t.zeros(d,device='cuda')
    for z in x[max(16000-a-off,0):].split(4096):
        total+=z.cuda().float().sum(0)
    return x,y,total,n

def gram(i,cache,center):
    x,y,_,_=cache[i]
    start=tick()
    mu=center.to(i)
    d=x.size(1)
    G=t.zeros((d,d),device='cuda').T
    S=t.zeros((d,1000),device='cuda')
    for j in range(0,len(x),32768):
        z=unitblocks(x[j:j+32768].cuda(),mu)
        S.add_(t.mm(z.T,targets(y[j:j+len(z)]).half(),out_dtype=t.float32))
        for k in range(0,d,16384):
            G.T[k:k+16384,k:].add_(t.mm(z[:,k:k+16384].T,z[:,k:],out_dtype=t.float32))
        del z
        if (j==0 or (j+32768)%262144==0 or j+32768>=len(x)):
            print('Gram',i,min(j+32768,len(x)),span(start),'peak GB',round(t.cuda.max_memory_allocated()/1e9,2))
    return G,S

def moment(i,cache,center,ws,top):
    x,y,_,_=cache[i]
    mu=center.to(i)
    w=t.cat([a.to(i,dtype=t.float16) for a in ws],1)
    ss=t.zeros(len(ws),1000,device='cuda',dtype=t.float64)
    sq=t.zeros_like(ss)
    groups=[]
    for j in range(0,len(x),8192):
        q=unitblocks(x[j:j+8192].cuda(),mu)
        v=t.mm(q,w,out_dtype=t.float32).view(len(q),len(ws),1000)
        v.scatter_(2,y[j:j+len(q),None,None].expand(-1,len(ws),1),-t.inf if top else 0.)
        if top:
            groups.append(v.argmax(2))
        else:
            ss+=v.sum(0)
            sq+=v.square().sum(0)
    if top:return t.cat(groups)
    return ss,sq

def pack(w,L,kind,block):
    sd=w.square().mean(0).sqrt()
    u=shape(w,L,kind,block)
    if kind=='4':
        b=(u/(sd*2.9/7)).round().clamp(-7,7).T.contiguous().to(t.uint8)+7
        return b[:,::2]+(b[:,1::2]<<4),sd*(2.9/7)
    if kind=='3':
        b=((u/sd)*1.6+3.5).round().clamp(0,7).T.contiguous().to(t.uint8)
        return pack3(b),sd/1.6
    if kind=='non':
        a=(u/sd).T.contiguous()
        v=t.bucketize(a,a.new_tensor([ -1.745,-1.045,-.5,0.,.5,1.045,1.745]))
        return pack3(v.to(t.uint8)),sd
    raise ValueError(kind)
def pack3(v):
    x=v.view(1000,8,-1)
    lo=(x[:,0:2]&3)+((x[:,2:4]&3)<<2)+((x[:,4:6]&3)<<4)+((x[:,6:8]&3)<<6)
    hi=sum((x[:,j]>>2)<<j for j in range(8))
    return t.cat([lo,hi[:,None]],1)

def extra(choices,neg,k=1):
    # A count table, with the diagonal removed, correcting for frequent high distractors.
    c=matrix(choices,neg[:,None],k)
    a,pop=table(c,2.)
    return pop.clamp_min(.03).log(),(a*16).round().clamp(-127,127).to(t.int8)

def archive(folder,cfg,d,info):
    path=Path(folder)
    path.mkdir(exist_ok=True)
    inp={k:v.cpu().contiguous().clone() for k,v in info.items()}
    import fast
    _,geo=fast.prepare(cfg,t.device('cuda:0'))
    resident=32768+geo+sum(x.untyped_storage().nbytes() for group in [d,inp] for x in group.values())
    t.save((cfg,d,inp),path/'data.pt')
    shutil.copyfile('fast.py',path/'model.py')
    data=os.path.getsize(path/'data.pt')
    size=max(data,resident)+os.path.getsize(path/'model.py')+65536
    print('archive',folder,'resident',resident,'file',data,'total',size)
    assert size<=64*1024**2

def train(name,out,lams,betas,exps,kind,block,variants):
    final=(out=='submission')
    start=tick()
    cfg,d=t.load(name+'.pt',map_location='cpu',weights_only=True)
    cache=dual(read,name,final)
    n=cache[0][3]
    assert n==cache[1][3]
    if final:
        assert n==len(s.fit) and all(len(a)==1 for a in (lams,betas,exps,variants))
        assert Path('freeze.md').exists() and Path('dev.npz').exists()
    assert np.array_equal(np.sort(order[:16000]),np.sort(s.dev))
    assert np.array_equal(np.sort(order[16000:]),np.sort(s.fit))
    y=t.cat([z[1].to(0) for z in cache])
    labels=s.y[order[(0 if final else 16000):16000+n]]
    assert np.array_equal(y.cpu().numpy(),labels)
    cnt=t.bincount(y,minlength=1000)
    mu=(cache[0][2]+cache[1][2].to(0))/n
    print('loaded',name,len(y),len(mu),span(start))
    if not final:
        raw=np.memmap(name+'0.i8',mode='c',dtype='i1',shape=(16000,len(mu)))
        q=unitblocks(t.from_numpy(raw).cuda(),mu)
    grams=dual(gram,cache,mu)
    G,S=merge(grams,len(lams)>1)
    print('merged',span(start))
    row=order[:16000]
    ranks={'row':row}
    best=-1
    ref=None
    def add(key,score):
        nonlocal ref
        p=pred(score)
        ranks[key]=p.astype(np.int16)
        s.score(p,row,ref,key)
        if ref is None:ref=p
        return int((p[:,0]==s.y[row]).sum())
    for it,r in enumerate(lams):
        if it:G.copy_(grams[1][0])
        w=solve(G,S,r)
        ws=[adjust(w,S,cnt.float(),b) for b in betas]
        val=dual(moment,cache,mu,ws,False)
        a,b=[val[0][j]+val[1][j].to(0) for j in range(2)]
        sigma=((b-a.square()/len(y))/(len(y)-1)).sqrt().float()
        for j,(beta,W) in enumerate(zip(betas,ws)):
            prefix=f'r{r:g}b{beta:g}'
            packed,step=pack(W,G,kind,block)
            info={'packed':packed,'center':mu}
            if kind=='non':info['levels']=mu.new_tensor([-2.15,-1.34,-.755,-.245,.245,.755,1.34,2.15])
            recon=M.expand(info)
            if not final:
                fp=q.float()@W
                add(prefix+'raw',fp)
                add(prefix+'fp',fp/sigma[j]**exps[0])
                rawscore=t.mm(q,recon.T,out_dtype=t.float32)
                add(prefix+'qraw',rawscore*step)
            gains=[step/sigma[j]**exp for exp in exps]
            if any(a!=0 or b!=0 for a,b in variants):
                # Scale after unpacking. Use exactly the same scores on the training negatives.
                neg=t.cat([a.to(0) for a in dual(pick,cache,mu,recon,gains)])
            for i,(exp,gain) in enumerate(zip(exps,gains)):
                if any(a!=0 or b!=0 for a,b in variants):
                    logfreq,tab=extra(y,neg[:,i])
                for freq,eta in variants:
                    z=dict(info,gain=gain)
                    if freq or eta:z.update(freq=freq*logfreq)
                    if eta:z.update(table=tab,eta=mu.new_tensor(eta/(16*9)))
                    key=prefix+f'e{exp:g}f{freq:g}t{eta:g}'
                    if final:
                        archive('submission',cfg,d,z)
                        with open('full-fit.json','w') as f:
                            json.dump(dict(n=len(y),counts=cnt.tolist(),seed=0),f,indent=1)
                    else:
                        n1=add(key,M.adjust(rawscore*gain,z))
                        if n1>best:
                            best=n1
                            print('best',key,best)
                            archive(out,cfg,d,z)
            print('beta',beta,'elapsed',span(start),'peak GB',round(t.cuda.max_memory_allocated()/1e9,2))
        if not final:np.savez_compressed(out+'.npz',**ranks)
    print('elapsed',span(start))

def pick(i,cache,center,recon,gains,num=1):
    x,y,_,_=cache[i]
    mu=center.to(i)
    w=recon.to(i)
    g=t.stack(gains).to(i)
    best=[]
    for j in range(0,len(x),8192):
        u=unitblocks(x[j:j+8192].cuda(),mu)
        a=t.mm(u,w.T,out_dtype=t.float32)
        a.scatter_(1,y[j:j+len(u),None],-t.inf)
        v=a[:,None]*g[None]
        best.append(v.argmax(2) if num==1 else v.topk(num,2).indices)
    return t.cat(best)

if __name__=='__main__':
    train(sys.argv[1],sys.argv[2],nums(sys.argv[3]),nums(sys.argv[4]),nums(sys.argv[5]),
          sys.argv[6],int(sys.argv[7]),[nums(k) for k in sys.argv[8:]])
