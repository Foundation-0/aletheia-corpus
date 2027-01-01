"""Stream variable aspect crops from the archive instead of caching rectangular photos."""
import sys,os,json,time
import numpy as np
from collections import defaultdict,deque
from concurrent.futures import ThreadPoolExecutor
import torch as t
import sample as s,lab,stage
import deployed as M
from lab import tick,span
t.set_grad_enabled(False)

def batches(rows,side,size=1024):
    def fetch(batch):
        return [M.rectangle(s.photo(i),side) for i in batch]
    with ThreadPoolExecutor(20) as pool:
        pending=deque()
        def consume(futures):
            groups=defaultdict(list)
            j=0
            for f in futures:
                for im in f.result():
                    groups[im.shape].append((j,im))
                    j+=1
            return j,groups
        for start in range(0,len(rows),size):
            r=rows[start:start+size]
            pending.append([pool.submit(fetch,r[k:k+16]) for k in range(0,len(r),16)])
            if len(pending)>=3:yield consume(pending.popleft())
        while pending:yield consume(pending.popleft())

def run(rank,name,n,bs):
    t.set_grad_enabled(False)
    t.cuda.set_device(rank)
    t.manual_seed(0)
    order=np.load('order.npy')
    ts=tick()
    cfg,d=t.load(name+'.pt',map_location=f'cuda:{rank}',weights_only=True)
    N=n+16000; start=N*rank//2; stop=N*(rank+1)//2
    path=name+str(rank)
    j=0
    with open(path+'.i8','wb') as out:
        for count,groups in batches(order[start:stop],cfg['sizes'][0]):
            v=None
            valid=t.tensor(True,device='cuda')
            for shp,entries in groups.items():
                rgb=t.from_numpy(np.stack([e[1] for e in entries])).cuda()
                ids=t.tensor([e[0] for e in entries],device=rgb.device)
                for u in range(0,len(rgb),bs):
                    a=M.observe(rgb[u:u+bs],cfg,d)
                    if v is None:
                        dim=a.size(1)
                        v=t.empty((count,dim),dtype=t.int8,device=rgb.device)
                    valid&=a.isfinite().all()
                    v[ids[u:u+bs]]=M.code(a)
            assert valid.item()
            v.cpu().numpy().tofile(out)
            j+=count
            if j in (1024,8192) or j%65536==0 or j==stop-start:
                print('field',rank,j,'of',stop-start,'d',dim,'sec',span(ts),'images/s',round(j/span(ts),1),'peak',round(t.cuda.max_memory_allocated()/1.e9,2))
    assert os.path.getsize(path+'.i8')==(stop-start)*dim
    with open(path+'.json','w') as f:json.dump(dict(start=start,stop=stop,n=n,dim=dim),f)

def main(name,n,k,ns,bs,side,weight,option):
    lab.setup()
    t.manual_seed(0)
    ts=tick()
    cfg,_=stage.options('small_center_surround_k'+str(k)+option)
    d=stage.learn(cfg,n=ns,count=144)
    if side>288:
        cfg.update(sizes=(side,*cfg['sizes']))
    cfg.update(weight=weight)
    t.save((cfg,{k:v.cpu().clone() for k,v in d.items()}),name+'.pt')
    print('dictionary',cfg,'fit',ns,span(ts))
    del d
    t.cuda.empty_cache()
    t.multiprocessing.spawn(run,args=(name,n if n>0 else len(s.fit),bs),nprocs=2)
if __name__=='__main__':
    main(sys.argv[1],*map(int,sys.argv[2:7]),float(sys.argv[7]),sys.argv[8] if len(sys.argv)>8 else '')
