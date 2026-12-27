import sys,gc
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from run import tag,ev,rt,dest,save,check,tmp,torch,os,p,tel,subprocess
import variants
def bench(arm,s):
    m=rt.load_packed(dest,'cuda')
    if arm!='ih': variants.change(m,arm,tag,ev,rt,tmp)
    if tag=='spark':
        import stream
        return stream.measure(m,rt,s,tel,arm)
    if tag=='qwen':
        import qgraph
        return qgraph.bench(m,p,ev,s,tel)
    raise ValueError(tag)
if __name__=='__main__':
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    uuid=subprocess.check_output(['nvidia-smi','--id=0','--query-gpu=uuid','--format=csv,noheader'],text=True).strip()
    torch.manual_seed(20261226)
    with torch.inference_mode(),tel.Sampler(uuid) as s:
        for arm in sys.argv[2:]:
            res=bench(arm,s)
            gc.collect()
            torch.cuda.synchronize()
            torch._C._cuda_clearCublasWorkspaces()
            torch.cuda.empty_cache()
            res['cleanup_bytes']=torch.cuda.memory_allocated()
            check(res['cleanup_bytes']==0,'teardown')
            save(tag+'-'+arm+'-extra.json',res)
