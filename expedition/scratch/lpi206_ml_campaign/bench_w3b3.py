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

path=snap("Qwen/Qwen2.5-0.5B")
tok=AutoTokenizer.from_pretrained(path, local_files_only=True)
mdl=AutoModelForCausalLM.from_pretrained(path, local_files_only=True, dtype=torch.float32, attn_implementation="eager")
mdl.eval()
P="Compute 13 + 24. Is the result odd? Answer yes or no:"
ids=tok(P, return_tensors="pt").input_ids
L=ids.shape[1]
print("L=",L)
with torch.no_grad():
    out=mdl(ids, output_hidden_states=True, use_cache=True)
    cache=out.past_key_values
    print("cache seq len:", cache.get_seq_length(), "n layers:", len(cache.layers))
    lay0=cache.layers[0]
    print("keys shape:", lay0.keys.shape)
    # truncate to L-1
    c2=DynamicCache()
    for src, dst in zip(cache.layers, c2.layers):
        k=src.keys[..., :L-1, :].clone(); v=src.values[..., :L-1, :].clone()
        dst.lazy_initialization(k, v); dst.keys=k; dst.values=v
    print("truncated seq len:", c2.get_seq_length())
    last=ids[:, -1:]
    r=mdl(last, cache=c2, use_cache=True, output_hidden_states=True)
    print("replay cache len after:", r.past_key_values.get_seq_length())
    # compare hidden states per layer at last position
    for l in range(len(out.hidden_states)):
        a=out.hidden_states[l][0, -1, :]
        b=r.hidden_states[l][0, -1, :]
        d=(a-b).abs().max().item()
        if d>1e-4:
            print(f"layer {l}: maxdiff {d:.6f}")
    print("logit diff:", (out.logits[0,-1]-r.logits[0,-1]).abs().max().item())
    # also try: replay with position_ids explicit
    r2=mdl(last, cache=c2, use_cache=True, position_ids=torch.tensor([[L-1]]))
    print("logit diff with explicit pos:", (out.logits[0,-1]-r2.logits[0,-1]).abs().max().item())
