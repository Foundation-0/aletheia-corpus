"""Encode with a frozen local dictionary in the exact order used by the fit."""
from high import spec
from core import *
import posterior, encode_field, hashlib
def observe(i,name,rows,suffix,block):
    cfg,d=t.load(name+'.pt',map_location='cuda:'+str(i),weights_only=True)
    axes,_=m.prepare(cfg,d['mu'].device)
    a=len(rows)*i//2
    b=len(rows)*(i+1)//2
    targets=rows[a:b]
    stem=name+suffix+str(i)
    filename=stem+'.i8'
    dim=cfg['k']*(2*d['mu'].size(1)+1)
    j=0
    t0=time.monotonic()
    with open(filename,'xb') as out:
        for n,groups in encode_field.batches(targets,cfg['sizes'][0],2048):
            data=t.empty(n,dim,device='cuda',dtype=t.int8)
            good=t.tensor(True,device='cuda')
            visits=[]
            for entries in groups.values():
                rgb=t.from_numpy(np.stack([u[1] for u in entries])).cuda()
                ids=[u[0] for u in entries]
                visits.extend(ids)
                idx=t.tensor(ids,device='cuda')
                for k in range(0,len(rgb),block):
                    im=rgb[k:k+block]
                    v=m.observe(im,cfg,d,axes,posterior.weights)
                    good&=v.isfinite().all()
                    data[idx[k:k+block]]=m.code(v)
                    if j==k==0 and len(visits)==len(ids):
                        direct=m.observe(im[:1],cfg,d,axes)
                        err=float((v[:1]-direct).norm())
                        assert err<.02
                        log('direct check',i,err)
            assert sorted(visits)==list(range(n)) and good.item()
            data.cpu().numpy().tofile(out)
            j+=n
            if j in [2048,16384] or j%65536==0 or j==len(targets):
                log('encode',i,j,'/',len(targets),'images/s',round(j/(time.monotonic()-t0),1),
                    'peak GB',round(t.cuda.max_memory_allocated()/1.e9,1))
    assert os.path.getsize(filename)==dim*len(targets) and j==len(targets)
    with open(stem+'.json','x') as f:
        json.dump(dict(start=a,stop=b,dim=dim,n=len(rows)-16000 if suffix=='' else len(rows),
                       rows=hashlib.sha256(targets.astype('<i8').tobytes()).hexdigest()),f)
    return filename
def append(name,rows,suffix='plus',dest='2',block=16):
    import shutil
    assert name=='observation'
    files=both(observe,name,rows,suffix,block)
    with open(name+dest+'.i8','xb') as f:
        for p in files:
            with open(p,'rb') as src:shutil.copyfileobj(src,f,2**25)
    return name+dest+'.i8'
def audit(name):
    if name!='observation':return
    for j in range(2):
        with open(name+str(j)+'.json') as f:meta=json.load(f)
        ids=order[meta['start']:meta['stop']]
        assert hashlib.sha256(ids.astype('<i8').tobytes()).hexdigest()==meta['rows']
def main():
    name='observation'
    t.manual_seed(0);np.random.seed(0)
    if sys.argv[1]=='build':
        assert not Path(name+'.pt').exists()
        cfg,d=spec(sys.argv[2])
        log(cfg)
        assert all(v.isfinite().all() for v in d.values())
        t.save((cfg,{k:v.contiguous().clone() for k,v in d.items()}),name+'.pt')
        both(observe,name,order,'',16)
        audit(name)
        log('validated',len(order))
    elif sys.argv[1]=='check':
        # Exercise the extra-image pipeline with a few existing fit rows only.
        rows=order[16000:16096]
        path=append(name,rows,'smoke','check')
        dim=os.path.getsize(path)//len(rows)
        a=arrays(False,name,dim)[0][16000:16096]
        b=t.from_numpy(np.fromfile(path,dtype='i1').reshape(len(rows),dim))
        delta=(a.float()-b.float()).norm()/a.float().norm()
        log('check',len(rows),dim,float(delta))
        assert delta<.02
    else:raise ValueError(sys.argv)
if __name__=='__main__':main()
