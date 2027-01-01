"""Time the CPU RGB interface. Every prediction is individually synchronized."""
from core import *
import importlib.util
from concurrent.futures import ThreadPoolExecutor
def read(i):return np.array(s.photo(i))
def validate(path,n,trial=False):
    folder=os.path.abspath(path)
    assert not Path(path).is_symlink()
    assert {v.name for v in Path(path).iterdir()}=={'data.pt','model.py'}
    assert all(p.is_file() and not p.is_symlink() for p in Path(path).iterdir())
    spec=importlib.util.spec_from_file_location('actual',folder+'/model.py')
    model=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(model)
    f=model.load(folder)
    if trial:
        f.cfg=dict(f.cfg,sizes=(480,384,288,204,144,102,72,51,36))
        f.axes,_=model.prepare(f.cfg,f.device)
    weights=os.path.getsize(folder+'/data.pt')
    cost=max(f.resident_bytes,weights)+os.path.getsize(folder+'/model.py')+65536
    log(path,'device',t.cuda.get_device_name(0),'resident',f.resident_bytes,'file',weights,'charged',cost,'trial timing only',trial)
    if not trial:assert cost<=64*2**20
    def check(p):
        assert len(p)==len(set(p))==5 and all(type(i)==int and 0<=i<1000 for i in p)
    rows=dev[:n]
    a=read(rows[0])
    ref=f(a)
    for i in rows[1:33]:check(f(read(i)))
    assert f(a)==ref
    out=[];dt=[]
    ts=time.perf_counter()
    with ThreadPoolExecutor(6) as pool:
        for j in range(0,n,256):
            for im in pool.map(read,rows[j:j+256]):
                tick=time.perf_counter()
                p=f(im)
                dt.append(1000*(time.perf_counter()-tick))
                check(p)
                out.append(p)
            if j==0 or (j+256)%4096==0 or j+256>=n:log('done',len(dt),np.percentile(dt,[50,95,99]))
    assert len(out)==n and out[0]==ref==f(a)
    log('elapsed',time.perf_counter()-ts,'peak GB',t.cuda.max_memory_allocated()/1.e9,'ms p50,p90,p95,p99,max',np.percentile(dt,[50,90,95,99,100]))
    if trial:return
    top=np.array(out,dtype='i2')
    orig=np.load('starter.npz')
    assert np.array_equal(rows,orig['row'][:n])
    if path=='choice':
        assert not Path('freeze.md').exists() and n==16000
        assert np.array_equal(np.sort(rows),np.sort(s.dev))
        np.savez_compressed('dev.npz',row=rows,top5=top)
        np.savez_compressed('timing.npz',row=rows,ms=np.asarray(dt,dtype='f4'))
        label='contrast'
    else:label='single'+path
    pair(label,orig['top5'][:n].astype('i2'),top,row=rows,detail=True)
    filename='pair_'+path+'.npz'
    if Path(filename).exists():
        prev=np.load(filename)
        assert np.array_equal(rows,prev['row'][:n])
        z=prev['after'][:n]!=top
        log('vs cached top1/top5 diffs',z[:,0].sum(),z.any(1).sum())
if __name__=='__main__':validate(sys.argv[1],int(sys.argv[2]),'trial' in sys.argv)
