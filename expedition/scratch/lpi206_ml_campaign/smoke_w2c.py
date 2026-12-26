import os, sys, time, glob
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
specs=[
 ("smollm2_360m", snap("HuggingFaceTB/SmolLM2-360M"), False),
 ("qwen05", snap("Qwen/Qwen2.5-0.5B"), False),
 ("qwen15", snap("Qwen/Qwen2.5-1.5B"), False),
 ("hone125m", os.path.expanduser("~/hf-releases/Hone-0-v2-600Cell-Muon-125M"), True),
]
texts=["Compute 13 + 24. Is the result odd? Answer yes or no:"]*4 + \
      ["The sky is not blue. Does the sentence contain the word 'not'? Answer yes or no:"]*4
for name,path,trc in specs:
    t0=time.time()
    try:
        tok=AutoTokenizer.from_pretrained(path, local_files_only=True, trust_remote_code=trc)
        if tok.pad_token is None: tok.pad_token=tok.eos_token
        mdl=AutoModelForCausalLM.from_pretrained(path, local_files_only=True, trust_remote_code=trc, dtype=torch.float32, attn_implementation="eager")
        mdl.eval()
        t1=time.time()
        enc=tok(texts, return_tensors="pt", padding=True)
        with torch.no_grad():
            out=mdl(**enc, output_hidden_states=True)
        t2=time.time()
        hs=out.hidden_states
        print(f"{name}: load={t1-t0:.1f}s fwd8={t2-t1:.2f}s n_layers={len(hs)-1} d={hs[0].shape[-1]} seq={hs[0].shape[1]} logits={out.logits.shape}", flush=True)
        del mdl; import gc; gc.collect()
    except Exception as e:
        print(f"{name}: FAILED {type(e).__name__}: {e}", flush=True)
