"""Deploy from the candidate directory and call the unbatched CPU RGB interface."""
import sys,time,os,importlib.util
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import torch
import sample as s
torch.set_grad_enabled(False)

def read(i):
    return np.array(s.photo(i))
def check(p):
    assert len(p)==5 and len(set(p))==5 and all(type(k)==int and 0<=k<1000 for k in p)
def run(directory,n,path):
    folder=os.path.abspath(directory)
    spec=importlib.util.spec_from_file_location('instance',folder+'/model.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    f=mod.load(folder)
    assert type(f.resident_bytes)==int
    cost=max(f.resident_bytes,os.path.getsize(folder+'/data.pt'))+os.path.getsize(folder+'/model.py')+65536
    print('resident',f.resident_bytes,'charged',cost)
    assert cost<=64*2**20
    order=np.load('order.npy')
    rows=order[:n] if directory!='submission' else order[16000:16000+n]
    print('device',torch.cuda.get_device_name(0),'train selfcheck' if directory=='submission' else 'dev',len(rows))
    a=read(rows[0])
    ref=f(a)
    check(ref)
    for row in rows[1:33]:
        check(f(read(row)))
    assert f(a)==ref
    print('warm')
    t0=time.perf_counter()
    top=[];dt=[]
    with ThreadPoolExecutor(6) as pool:
        for j in range(0,len(rows),256):
            for rgb in pool.map(read,rows[j:j+256]):
                ts=time.perf_counter()
                p=f(rgb)
                dt.append(1000*(time.perf_counter()-ts))
                check(p)
                top.append(p)
            if j==0 or (j+256)%2048==0:print(len(dt),time.perf_counter()-t0,'ms p50/p95/p99',np.percentile(dt,[50,95,99]))
    top=np.array(top,dtype=np.int64)
    assert f(a)==ref==top[0].tolist()
    print('n',len(dt),'elapsed',time.perf_counter()-t0,'p50/p90/p95/p99/max',np.percentile(dt,[50,90,95,99,100]),'GB',torch.cuda.max_memory_allocated()/1e9)
    if directory!='submission':
        if path=='dev':
            assert n==16000 and np.array_equal(np.sort(rows),np.sort(s.dev))
            assert not os.path.exists('freeze.md')
        s.score(top,rows,name='unbatched')
        np.savez(path+'.npz',row=rows,top5=top)
        if os.path.isfile(directory+'.npz'):
            with np.load(directory+'.npz') as data:
                dif=[]
                for k in data.files:
                    if k=='row':continue
                    p=data[k][:len(rows)]
                    dif.append((int((p!=top).any(1).sum()),int((p[:,0]!=top[:,0]).sum()),k))
                print('closest batch result, differences in list and in first',min(dif))
    else:
        print('final function independent replay passed')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3])
