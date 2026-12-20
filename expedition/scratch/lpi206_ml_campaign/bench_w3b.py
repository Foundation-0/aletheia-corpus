import os, time, glob
os.environ["HF_HUB_OFFLINE"]="1"; os.environ["CUDA_VISIBLE_DEVICES"]=""
os.environ["TRANSFORMERS_OFFLINE"]="1"; os.environ["TOKENIZERS_PARALLELISM"]="false"
import torch, numpy as np
torch.set_num_threads(8)
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.utils import logging as tfl
tfl.disable_progress_bar(); tfl.set_verbosity_error()
SNAP=os.path.expanduser("~/.cache/huggingface/hub")
def snap(repo):
    return sorted(glob.glob(os.path.join(SNAP,"models--"+repo.replace("/","--"),"snapshots","*/")))[-1]

PROMPT="Compute 13 + 24. Is the result odd? Answer yes or no:"

for name, path, trc in [("qwen05", snap("Qwen/Qwen2.5-0.5B"), False),
                        ("smollm2", snap("HuggingFaceTB/SmolLM2-360M"), False)]:
    t0=time.time()
    tok=AutoTokenizer.from_pretrained(path, local_files_only=True)
    mdl=AutoModelForCausalLM.from_pretrained(path, local_files_only=True, dtype=torch.float32, attn_implementation="eager")
    mdl.eval()
    t1=time.time()
    ids=tok(PROMPT, return_tensors="pt").input_ids
    print(name, "load", round(t1-t0,2), "s; tokens", ids.shape[1], flush=True)
    with torch.no_grad():
        t0=time.time()
        out=mdl(ids, output_hidden_states=True, use_cache=True)
        t1=time.time()
        print(name, "full fwd", round(t1-t0,3), "s; layers", len(out.hidden_states), flush=True)
        pkv=out.past_key_values
        print(name, "pkv type", type(pkv).__name__, "len", len(pkv) if hasattr(pkv,'__len__') else '?', flush=True)
        last=ids[:, -1:]
        # replay last token with cache
        t0=time.time()
        out2=mdl(last, past_key_values=pkv, use_cache=True)
        t1=time.time()
        d=(out2.logits[0,-1]-out.logits[0,-1]).abs().max().item()
        print(name, "replay fwd", round(t1-t0,4), "s; maxlogitdiff vs full", d, flush=True)
        # replay with a hook at layer 3
        h=mdl.model.layers[3].register_forward_hook(lambda m,i,o: (o+0.01))
        t0=time.time()
        out3=mdl(last, past_key_values=pkv, use_cache=True)
        t1=time.time()
        h.remove()
        print(name, "hooked replay", round(t1-t0,4), "s; logitdiff", (out3.logits[0,-1]-out.logits[0,-1]).abs().max().item(), flush=True)
    del mdl
    import gc; gc.collect()

# hone
t0=time.time()
HP=os.path.expanduser("~/hf-releases/Hone-0-v2-600Cell-Muon-125M")
tok=AutoTokenizer.from_pretrained(HP, local_files_only=True, trust_remote_code=True)
mdl=AutoModelForCausalLM.from_pretrained(HP, local_files_only=True, trust_remote_code=True, dtype=torch.float32)
mdl.eval()
t1=time.time()
ids=tok(PROMPT, return_tensors="pt").input_ids
print("hone load", round(t1-t0,2), "s; tokens", ids.shape[1], flush=True)
with torch.no_grad():
    t0=time.time(); out=mdl(ids); t1=time.time()
    print("hone full fwd (raw dequant)", round(t1-t0,3), "s", flush=True)
    t0=time.time(); out=mdl(ids); t1=time.time()
    print("hone full fwd 2nd", round(t1-t0,3), "s", flush=True)
    # dequant cache patch
    import torch.nn.functional as F
    n=0
    for mod in mdl.modules():
        if hasattr(mod, "dequant_weight"):
            w=mod.dequant_weight(torch.float32).detach()
            mod.forward=(lambda x, w=w: F.linear(x, w))
            n+=1
    print("patched", n, "packed linears", flush=True)
    t0=time.time(); out2=mdl(ids); t1=time.time()
    print("hone full fwd (cached dequant)", round(t1-t0,4), "s; logitdiff", (out2.logits-out.logits).abs().max().item(), flush=True)
    t0=time.time(); out2=mdl(ids); t1=time.time()
    print("hone full fwd cached 2nd", round(t1-t0,4), "s", flush=True)
