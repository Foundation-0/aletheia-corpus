import os, time, glob
os.environ["HF_HUB_OFFLINE"]="1"; os.environ["CUDA_VISIBLE_DEVICES"]=""
os.environ["TRANSFORMERS_OFFLINE"]="1"; os.environ["TOKENIZERS_PARALLELISM"]="false"
import torch, numpy as np
torch.set_num_threads(8)
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache
from transformers.utils import logging as tfl
tfl.disable_progress_bar(); tfl.set_verbosity_error()
SNAP=os.path.expanduser("~/.cache/huggingface/hub")
def snap(repo):
    return sorted(glob.glob(os.path.join(SNAP,"models--"+repo.replace("/","--"),"snapshots","*/")))[-1]

def build_cache(kvs):
    return DynamicCache(ddp_cache_data=[(k, v) for k, v in kvs])

for name, path in [("qwen05", snap("Qwen/Qwen2.5-0.5B")), ("smollm2", snap("HuggingFaceTB/SmolLM2-360M"))]:
    tok=AutoTokenizer.from_pretrained(path, local_files_only=True)
    mdl=AutoModelForCausalLM.from_pretrained(path, local_files_only=True, dtype=torch.float32, attn_implementation="eager")
    mdl.eval()
    P="Compute 13 + 24. Is the result odd? Answer yes or no:"
    ids=tok(P, return_tensors="pt").input_ids
    L=ids.shape[1]
    with torch.no_grad():
        out=mdl(ids, output_hidden_states=True, use_cache=True)
        cache=out.past_key_values
        kvs=[(lay.keys[..., :L-1, :].clone(), lay.values[..., :L-1, :].clone()) for lay in cache.layers]
        c2=build_cache(kvs)
        print(name, "L=",L, "truncated seq len:", c2.get_seq_length(), "nlayers:", len(c2.layers), flush=True)
        last=ids[:, -1:]
        r=mdl(last, cache=c2, use_cache=False)
        d=(out.logits[0,-1]-r.logits[0,-1]).abs().max().item()
        print(name, "replay fidelity maxlogitdiff:", d, flush=True)
        # batched across prompts x layers x interventions timing test
        B=1; NL=len(cache.layers); NINT=5
        # fake multi-prompt: repeat same prompt 16x
        ids16=ids.repeat(16,1)
        out16=mdl(ids16, use_cache=True)
        c16=out16.past_key_values
        kvs16=[(lay.keys[..., :L-1, :].clone(), lay.values[..., :L-1, :].clone()) for lay in c16.layers]
        NP=16; TOT=NP*NL*NINT
        big_kvs=[(k.repeat_interleave(NL*NINT, dim=0), v.repeat_interleave(NL*NINT, dim=0)) for k,v in kvs16]
        t0=time.time()
        bc=build_cache(big_kvs)
        t1=time.time()
        print(name, "build big cache B=",TOT, round(t1-t0,3), "s", flush=True)
        big_ids=ids16[:, -1:].repeat_interleave(NL*NINT, dim=0)
        # hooks: layer m modifies slices where (idx//NINT)%NL==m ... define slice index s = p*(NL*NINT) + l*NINT + i
        hooks=[]
        def make_hook(m):
            def hook(mod, inp, o):
                b=o.shape[0]
                s=torch.arange(b, device=o.device)
                l=(s//NINT)%NL
                mask=(l==m)
                if mask.any():
                    o=mask.view(b,1,1)*0.0+o  # no-op placeholder
                return o
            return hook
        for m in range(NL):
            hooks.append(mdl.model.layers[m].register_forward_hook(make_hook(m)))
        t0=time.time()
        rr=mdl(big_ids, cache=bc, use_cache=False)
        t1=time.time()
        for h in hooks: h.remove()
        print(name, "ONE big replay B=",TOT,"(all layers x 5 int):", round(t1-t0,3), "s", flush=True)
        # raw throughput reference: full fwd B=64 T=L
        t0=time.time()
        o64=mdl(ids.repeat(64,1))
        t1=time.time()
        print(name, "full fwd B=64 T=",L, round(t1-t0,3), "s", flush=True)
    del mdl
    import gc; gc.collect()
