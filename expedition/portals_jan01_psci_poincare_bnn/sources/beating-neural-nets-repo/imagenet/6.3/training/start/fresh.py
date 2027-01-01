"""Build a fit-only local model, encode rows, or append new RGB observations."""
from common import *
import sensor,events,color,encode_field
from sampling import layouts

def build(file,mode,k,obs,n=32768):
    assert not Path(file+".pt").exists()
    t.manual_seed(0)
    events.attach=color.marks
    events.selection=color.selection
    cfg,d=events.learn(mode,k,n,count=144)
    cfg.update(sizes=layouts[obs])
    assert all(x.isfinite().all() for x in d.values())
    assert len(d['mu'])==k and d['mu'].size(1)==96
    t.save((cfg,{a:v.cpu().contiguous().clone() for a,v in d.items()}),file+'.pt')
    log("dictionary",file,mode,k,obs,n)
    del d
    t.cuda.empty_cache()

def encode(i,file,fn,ids,size,span,final=False,dry=False):
    device='cuda:'+str(i)
    cfg,d=t.load(file+'.pt',map_location=device,weights_only=True)
    if fn=='fast':
        import posterior
        fun=posterior.weights
    else:fun=sensor.weights
    axes,_=orig.prepare(cfg,t.device(device))
    a,b=len(ids)*i//2,len(ids)*(i+1)//2
    key=file+('extra' if final else '')+str(i)
    path=key+'.i8'
    nf=cfg['k']*193
    out=None if dry else open(path,'xb')
    j=0
    ts=time.monotonic()
    errs=[];timing=[]
    for n,groups in encode_field.batches(ids[a:b],cfg['sizes'][0],span):
        data=t.empty(n,nf,device=device,dtype=t.int8)
        good=t.tensor(True,device=device)
        step=time.monotonic()
        visits=0
        for entries in groups.values():
            rgb=t.from_numpy(np.stack([u[1] for u in entries])).cuda()
            idx=t.tensor([u[0] for u in entries],device=device)
            for k in range(0,len(rgb),size):
                im=rgb[k:k+size]
                v=sensor.observe(im,cfg,d,axes,fun)
                good&=v.isfinite().all()
                data[idx[k:k+size]]=orig.code(v)
                visits+=len(im)
                if (dry or j==0) and not errs:
                    test=sensor.observe(im[:1],cfg,d,axes)
                    assert test.isfinite().all()
                    errs.append(float((v[:1]-test).norm()))
        assert visits==n and good.item()
        timing.append(time.monotonic()-step)
        if out:data.cpu().numpy().tofile(out)
        j+=n
        if j in (span,2*span,8*span) or j%32768==0 or j==b-a:
            dur=time.monotonic()-ts
            log('observed',i,fn,j,'of',b-a,'elapsed',round(dur,2),'rate',round(j/dur,1),
                'compute ms',round(1000*sum(timing)/j,3),'first discrepancy',errs,
                'GB',round(t.cuda.max_memory_allocated()/1.e9,1))
    assert j==b-a
    if out:
        out.close()
        assert os.path.getsize(path)==j*nf
        with open(key+'.json','x') as f:
            json.dump(dict(start=a,stop=b,n=(len(ids) if final else len(ids)-16000),dim=nf),f)
def smoke(i,file,ids):
    encode(i,file,'fast' if i else 'torch',ids,24,1024,dry=True)

def extra(file,fn,ids):
    fit.dual(encode,file,fn,ids,24,1024,True)
    with open(file+'2.i8','xb') as g:
        import shutil
        for i in range(2):
            with open(file+'extra'+str(i)+'.i8','rb') as src:
                shutil.copyfileobj(src,g,2**25)
    cfg,_=t.load(file+'.pt',map_location='cpu',weights_only=True)
    assert os.path.getsize(file+'2.i8')==len(ids)*cfg['k']*193
if __name__=='__main__':
    task,file=sys.argv[1:3]
    assert file.startswith("local") and file.isalnum()
    if task=="smoke":
        build(file,sys.argv[3],int(sys.argv[4]),sys.argv[5],8192)
        fit.dual(smoke,file,order[16000:16000+12288])
    elif task=="full":
        build(file,sys.argv[3],int(sys.argv[4]),sys.argv[5])
        fit.dual(encode,file,sys.argv[6],order,24,2048)
    elif task=="resume":
        fit.dual(encode,file,sys.argv[3],order,24,2048)
    else:raise ValueError(task)
    log("done")
