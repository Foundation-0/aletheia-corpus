"""Compare GEMV tiles on a resident real-weight Spark projection stream."""
import sys,time,gc
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from run import tag,rt,dest,ev,tmp,torch,check,os,save
from variants import build,Projection
import lut4

def sweep():
    m=rt.load_packed(dest,'cuda')
    build(m,'DL','3',tag,ev,rt,tmp)
    mods=[w for w in m.modules() if isinstance(w,Projection)]
    xs=[torch.randn(1,w.in_features,device='cuda',dtype=torch.bfloat16) for w in mods]
    speed=[]
    for b,r in [(128,4),(128,2),(128,8),(64,4),(64,8),(32,4),(32,8),(32,16),(256,4)]:
        def run():
            for w,x in zip(mods,xs): lut4.fused(x,w.d,w.code,w.s,r,b)
        st=torch.cuda.Stream()
        st.wait_stream(torch.cuda.current_stream())
        with torch.cuda.stream(st): run()
        torch.cuda.current_stream().wait_stream(st)
        graph=torch.cuda.CUDAGraph()
        with torch.cuda.graph(graph,stream=st): run()
        for _ in range(5): graph.replay()
        torch.cuda.synchronize()
        t=time.monotonic()
        for _ in range(40): graph.replay()
        torch.cuda.synchronize()
        t=time.monotonic()-t
        print(b,r,40/t)
        speed.append(dict(b=b,r=r,stream_s=40/t))
        del graph
    save('tune.json',speed)
if __name__=='__main__':
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    with torch.inference_mode(): sweep()
    gc.collect()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    print('cleanup_bytes',torch.cuda.memory_allocated())
    check(torch.cuda.memory_allocated()==0,'teardown')
