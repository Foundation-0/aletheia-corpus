import os, sys, time, json, warnings
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TRANSFORMERS_OFFLINE"] = "1"
os.environ["HF_DATASETS_OFFLINE"] = "1"
import torch
import transformers
from transformers import AutoTokenizer, AutoModelForCausalLM
from transformers.utils import logging as tf_logging
tf_logging.disable_progress_bar()
tf_logging.set_verbosity_error()

torch.set_num_threads(8)
SNAP = os.path.expanduser("~/.cache/huggingface/hub")
CASES = [
    ("qwen15_base", f"{SNAP}/models--Qwen--Qwen2.5-1.5B/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306", False),
    ("qwen15_inst", f"{SNAP}/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987", False),
    ("qwen05_base", f"{SNAP}/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987", False),
    ("siliq05", os.path.expanduser("~/hf-releases/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw"), True),
]
# fix: find real snapshot hashes dynamically
import glob
def snap(repo):
    d = glob.glob(f"{SNAP}/models--{repo.replace('/', '--')}/snapshots/*/")
    return d[0] if d else None
CASES = [
    ("qwen15_base", snap("Qwen/Qwen2.5-1.5B"), False),
    ("qwen15_inst", snap("Qwen/Qwen2.5-1.5B-Instruct"), False),
    ("qwen05_base", snap("Qwen/Qwen2.5-0.5B"), False),
    ("siliq05", os.path.expanduser("~/hf-releases/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw"), True),
]
out = {}
for name, path, trc in CASES:
    t0 = time.time()
    rec = {"path": path}
    try:
        tok = AutoTokenizer.from_pretrained(path, local_files_only=True, trust_remote_code=trc)
        mdl = AutoModelForCausalLM.from_pretrained(
            path, local_files_only=True, trust_remote_code=trc,
            dtype=torch.float32, attn_implementation="eager",
        )
        mdl.eval()
        rec["load_s"] = round(time.time() - t0, 1)
        rec["n_layers"] = len(mdl.model.layers)
        rec["hidden"] = mdl.config.hidden_size
        txt = "Compute 13 + 24. Is the result even or odd? Answer:"
        ids = tok(txt, return_tensors="pt")
        with torch.no_grad():
            o = mdl(**ids, output_hidden_states=True)
        t1 = time.time()
        with torch.no_grad():
            o = mdl(**ids, output_hidden_states=True)
        rec["fwd_s"] = round(time.time() - t1, 2)
        rec["n_hid"] = len(o.hidden_states)
        rec["logits_ok"] = bool(torch.isfinite(o.logits).all())
        rec["warns"] = "none"
        del mdl
    except Exception as e:
        rec["error"] = f"{type(e).__name__}: {e}"[:600]
    out[name] = rec
    print(name, json.dumps(rec), flush=True)
print("TORCH", torch.__version__, "TFM", transformers.__version__)
