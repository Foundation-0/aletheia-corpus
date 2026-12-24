import os, time, glob
os.environ["HF_HUB_OFFLINE"]="1"; os.environ["TRANSFORMERS_OFFLINE"]="1"
os.environ["CUDA_VISIBLE_DEVICES"]=""; os.environ["TOKENIZERS_PARALLELISM"]="false"
import torch, numpy as np
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.utils import logging as tf_logging
tf_logging.disable_progress_bar(); tf_logging.set_verbosity_error()
torch.set_num_threads(8)
SNAP=os.path.expanduser("~/.cache/huggingface/hub")
def snap(r):
    return sorted(glob.glob(os.path.join(SNAP,"models--"+r.replace("/","--"),"snapshots","*/")))[-1]

# tokenizer checks
for name,path,trc in [("smollm2",snap("HuggingFaceTB/SmolLM2-360M"),False),
                      ("qwen05",snap("Qwen/Qwen2.5-0.5B"),False),
                      ("hone",os.path.expanduser("~/hf-releases/Hone-0-v2-600Cell-Muon-125M"),True)]:
    tok=AutoTokenizer.from_pretrained(path, local_files_only=True, trust_remote_code=trc)
    y=tok.encode(" yes",add_special_tokens=False); n=tok.encode(" no",add_special_tokens=False)
    t=tok.encode("Compute 13 + 24. Is the result odd? Answer yes or no:",add_special_tokens=False)
    print(f"{name}: yes={y} no={n} prompt_ntok={len(t)} vocab={tok.vocab_size}", flush=True)

# SVD benchmark
for shape in [(260,1536),(260,1024),(130,1536)]:
    A=np.random.default_rng(0).standard_normal(shape)
    t0=time.time()
    for _ in range(5): np.linalg.svd(A, compute_uv=False)
    print(f"svd{shape}: {(time.time()-t0)/5*1000:.1f}ms", flush=True)
A=np.random.default_rng(0).standard_normal((260,1536))
t0=time.time()
for _ in range(5): np.linalg.svd(A, full_matrices=False)
print(f"svd-full(260,1536): {(time.time()-t0)/5*1000:.1f}ms", flush=True)

# 64-prompt extraction timing on qwen15
texts=[f"Compute {a} + {b}. Is the result odd? Answer yes or no:" for a,b in [(13,24),(10,20),(7,8),(100,23),(44,12),(9,9),(31,14),(50,50)]*8]
tok=AutoTokenizer.from_pretrained(snap("Qwen/Qwen2.5-1.5B"), local_files_only=True)
if tok.pad_token is None: tok.pad_token=tok.eos_token
mdl=AutoModelForCausalLM.from_pretrained(snap("Qwen/Qwen2.5-1.5B"), local_files_only=True, dtype=torch.float32, attn_implementation="eager")
mdl.eval()
t0=time.time()
with torch.no_grad():
    for s in range(0,64,8):
        enc=tok(texts[s:s+8], return_tensors="pt", padding=True)
        out=mdl(**enc, output_hidden_states=True)
print(f"qwen15 extract 64 prompts: {time.time()-t0:.1f}s", flush=True)
