"""Matched 64/class pilot, rectangular RGB, full descriptor and dictionary."""
from extent import *
import encode_field
def spec(code):
    family,size,temp=code.split('-')
    if family=='orig':
        cfg,d=t.load('localimage.pt',weights_only=True,map_location='cpu')
    else:
        cfg=profile(family+'_100')
        d=learn(cfg,32768)
        d={k:v.cpu().clone() for k,v in d.items()}
    factor=int(temp)/100.
    d['coef']=d['coef']/factor
    d['bias']=d['bias']/factor
    size=int(size)
    if size>384:cfg['sizes']=(size,384,288,204,144,102,72,51,36)
    elif size==384:cfg['sizes']=(384,288,204,144,102,72,51,36)
    assert cfg['sizes'][0]==size
    return cfg,d
def draw(i,rows,cfg,d,bank):
    d={k:v.cuda() for k,v in d.items()}
    axes,_=m.prepare(cfg,d['mu'].device)
    a=len(rows)*i//2
    r=rows[a:len(rows)*(i+1)//2]
    j=0
    b=16 if cfg['sizes'][0]>384 else 24
    for n,groups in encode_field.batches(r,cfg['sizes'][0],2048):
        data=t.empty((n,bank.size(1)),device='cuda',dtype=t.int8)
        good=t.tensor(True,device='cuda')
        check=0
        for entries in groups.values():
            rgb=t.from_numpy(np.stack([u[1] for u in entries])).cuda()
            idx=t.tensor([u[0] for u in entries],device='cuda')
            for k in range(0,len(rgb),b):
                im=rgb[k:k+b]
                v=m.observe(im,cfg,d,axes,posterior.weights)
                good&=v.isfinite().all()
                data[idx[k:k+b]]=m.code(v)
                check+=len(v)
        assert good.item() and check==n
        bank[a+j:a+j+n].copy_(data)
        j+=n
        if j in [2048,16384,len(r)]:log('pilot',i,j)
    assert j==len(r)
def get(code,rows):
    if code=='initial':return arrays(False,'localimage')[0][:len(rows)].cuda()
    cfg,d=spec(code)
    log(code,cfg)
    dim=cfg['k']*(2*d['mu'].size(1)+1)
    x=t.empty((len(rows),dim),dtype=t.int8)
    both(draw,rows,cfg,d,x)
    return x.cuda()
def run():
    rows=order[:80000]
    y=t.tensor(s.y[rows[16000:]],device='cuda')
    for key in sys.argv[1:]:
        a=get(key,rows)
        ans=assess(a,y)
        del a
        for k,p in zip(['base','low','high'],ans):s.score(p,dev,name=key+k)
        np.savez_compressed('hp'+key+'.npz',row=dev,base=ans[0],low=ans[1],high=ans[2])
        pair('hp'+key,np.load('pilcontrol.npz')['base'],ans[0],64000)
        log('end',key)
if __name__=='__main__':run()
