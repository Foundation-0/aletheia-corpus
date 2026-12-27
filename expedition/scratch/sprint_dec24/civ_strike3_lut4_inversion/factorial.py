"""Same BF16 dense forward for every cell, independent of decode implementation."""
import sys,gc,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from run import tag,ev,rt,dest,quality,save,check,tmp,torch,os
from variants import build,select

def group(pair,keys):
    start=time.monotonic()
    m=rt.load_packed(dest,'cuda')
    stats=build(m,pair,keys,tag,ev,rt,tmp)
    for key in keys:
        select(m,key,False)
        name=pair+key
        res=quality(m,name)
        save(f'{tag}-{name}-dense.json',dict(**res,**stats[key]))
        print(name,stats[key]['sqnr'],stats[key]['gain'],time.monotonic()-start)

if __name__=='__main__':
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    torch.set_float32_matmul_precision('highest')
    with torch.inference_mode():
        for arg in sys.argv[2:]:
            group(arg[:2],arg[2:] or 'RLMGAV')
            gc.collect()
            torch.cuda.synchronize()
            torch._C._cuda_clearCublasWorkspaces()
            torch.cuda.empty_cache()
            print('cleanup_bytes',torch.cuda.memory_allocated())
            check(torch.cuda.memory_allocated()==0,'teardown')
