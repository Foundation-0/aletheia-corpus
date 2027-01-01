"""One pooled statistic, changing the discretization of patch locations and sizes."""
from common import *
import encode_field
old=(384,288,204,144,102,72,51,36)
layouts={
    'control':old,
    'dens':(384,333,288,243,204,171,144,120,102,84,72,60,51,42,36),
    'fine':(480,*old),
    'big':(576,432,306,216,153,108,75,54,36),
    'oct':(384,270,192,135,96,66,48,33),
    'inter':(432,333,243,171,120,84,60,42,30)
}
def worker(i,rows,keys):
    cfg,d,p=seedstate('cuda:'+str(i))
    wt=orig.expand(p)
    r=rows[i*len(rows)//2:(i+1)*len(rows)//2]
    out=[]
    for key in keys:
        cfg=dict(cfg,sizes=layouts[key])
        axes,_=orig.prepare(cfg,wt.device)
        top=t.empty(len(r),5,dtype=t.int16,device=wt.device)
        j=0
        for n,groups in encode_field.batches(r,cfg["sizes"][0],512):
            for entries in groups.values():
                rgb=t.from_numpy(np.stack([u[1] for u in entries])).cuda()
                ix=t.tensor([u[0]+j for u in entries],device='cuda')
                for k in range(0,len(rgb),12):
                    v=orig.observe(rgb[k:k+12],cfg,d,axes)
                    assert v.isfinite().all()
                    q=orig.unit(orig.code(v).float()-p["center"]).half()
                    v=orig.adjust(t.mm(q,wt.T,out_dtype=t.float32)*p["gain"],p)
                    top[ix[k:k+12]]=v.topk(5).indices.short()
            j+=n
            if j==512 or j==len(r):log('field',key,i,j,round(t.cuda.max_memory_allocated()/1.e9,2))
        assert j==len(r)
        out.append(top.cpu().numpy())
    return np.stack(out)
if __name__=='__main__':
    r=dev[:int(sys.argv[1])]
    keys=sys.argv[2:]
    z=np.concatenate(fit.dual(worker,r,keys),1)
    origs=np.load("starter.npz")['top5'][:len(r)]
    s.score(origs,r,name="starter")
    for key,p in zip(keys,z):pair('scale'+key,origs,p,row=r)
    log("end")
