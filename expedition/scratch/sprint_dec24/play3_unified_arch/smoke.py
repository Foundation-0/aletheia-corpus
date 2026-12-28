import sys,torch,pathlib,gc
sys.path.insert(0,'deliverable/src')
from unified_graph_engine.dory import Dory
@torch.inference_mode()
def test():
    stream=torch.cuda.Stream()
    with torch.cuda.stream(stream):
        d=Dory(pathlib.Path(sys.argv[1]))
        print(d.infer("Is the sky blue?",'AB','turbo','\nEvidence: yes'),flush=True)
        print(d.infer("Explain Python sets.",None,'suffix-pld'),flush=True)
        print(d.infer("Is the sky blue?",'AB','suffix-pld','\nEvidence: yes'),flush=True)
test()
gc.collect()
torch._C._cuda_clearCublasWorkspaces()
torch.cuda.empty_cache()
print(torch.cuda.memory_allocated(),torch.cuda.max_memory_allocated())
