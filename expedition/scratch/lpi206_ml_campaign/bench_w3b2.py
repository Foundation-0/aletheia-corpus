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

PROMPTS=["Compute 13 + 24. Is the result odd? Answer yes or no:",
         "The sky is blue. Does the sentence contain the word 'not'? Answer yes or no:",
         "In the sentence 'The cat chased the mouse.' is the word 'cat' the subject? Answer yes or no:",
         "Is Paris the capital of France? Answer yes or no:"]

def make_cache_like(src_cache, keys_list, values_list):
    c = DynamicCache()
    for lay, (k, v) in zip(c.layers, zip(keys_list, values_list)):
        lay.lazy_initialization(k, v)
        lay.keys = k; lay.values = v
    return c

for name, path in [("qwen05", snap("Qwen/Qwen2.5-0.5B")), ("smollm2", snap("HuggingFaceTB/SmolLM2-360M"))]:
    tok=AutoTokenizer.from_pretrained(path, local_files_only=True)
    if tok.pad_token is None: tok.pad_token=tok.eos_token
    mdl=AutoModelForCausalLM.from_pretrained(path, local_files_only=True, dtype=torch.float32, attn_implementation="eager")
    mdl.eval()
    idslist=[tok(p, return_tensors="pt").input_ids[0] for p in PROMPTS]
    L=max(len(x) for x in idslist)
    pad_id=tok.pad_token_id
    ids=torch.stack([torch.cat([torch.full((L-len(x),), pad_id, dtype=torch.long), x]) for x in idslist])
    B=ids.shape[0]
    print(name, "L=",L, "B=",B, flush=True)
    with torch.no_grad():
        t0=time.time()
        out=mdl(ids, output_hidden_states=True, use_cache=True)
        t1=time.time()
        print(name, "clean batched fwd", round(t1-t0,3), "s", flush=True)
        full_logits=out.logits[:, -1, :].clone()
        cache=out.past_key_values
        nlayers=len(cache.layers)
        # truncate cache to L-1
        ks=[lay.keys[..., :L-1, :].clone() for lay in cache.layers]
        vs=[lay.values[..., :L-1, :].clone() for lay in cache.layers]
        pcache=make_cache_like(cache, ks, vs)
        last=ids[:, -1:]
        t0=time.time()
        r0=mdl(last, cache=pcache, use_cache=False)
        t1=time.time()
        d=(r0.logits[:, -1, :]-full_logits).abs().max().item()
        print(name, "replay fwd", round(t1-t0,4), "s; fidelity maxlogitdiff", d, flush=True)
        # batched replay: B x NINT slices with per-slice hook at layer 3
        NINT=17
        rep=1
        big_ids=last.repeat_interleave(NINT, dim=0)  # (B*NINT, 1)
        bks=[k.repeat_interleave(NINT, dim=0) for k in ks]
        bvs=[v.repeat_interleave(NINT, dim=0) for v in vs]
        bcache=make_cache_like(cache, bks, bvs)
        state={"call":0}
        def hook(mod, inp, o):
            x=inp[0]
            # per-slice: add slice-index * 0.001 to output
            b=o.shape[0]
            idx=torch.arange(b, device=o.device) % NINT
            return o + (idx.to(o.dtype)*0.001).view(b,1,1)
        h=mdl.model.layers[3].register_forward_hook(hook)
        t0=time.time()
        r1=mdl(big_ids, cache=bcache, use_cache=False)
        t1=time.time()
        h.remove()
        print(name, "batched replay B*NINT=",B*NINT, round(t1-t0,4), "s", flush=True)
        # verify slice 0 (idx%NINT==0 -> +0) matches r0
        d0=(r1.logits[0::NINT, -1, :]-r0.logits[:, -1, :]).abs().max().item()
        print(name, "slice0 vs r0 maxdiff", d0, flush=True)
        # timing: 24 sequential batched replays
        t0=time.time()
        for i in range(24):
            rr=mdl(big_ids, cache=bcache, use_cache=False)
        t1=time.time()
        print(name, "24 batched replays:", round(t1-t0,3), "s -> per call", round((t1-t0)/24,4), flush=True)
    del mdl
    import gc; gc.collect()
