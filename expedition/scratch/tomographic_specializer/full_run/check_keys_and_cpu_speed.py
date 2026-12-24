#!/usr/bin/env python3
import json
import time
import torch
from pathlib import Path
from transformers import AutoModelForCausalLM, AutoTokenizer

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run")
rep = json.loads((OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json").read_text())
print("MXFP8_KEYS:", json.dumps(rep["scan1_expert_census"]["mxfp8_layers"]["layer_20"]["per_expert"][0], default=str)[:300])
s4_l6 = rep["scan4_llm_core"]["layers"]["layer_6"]
ctrl0_k = sorted(s4_l6["controllers"].keys())[0]
attn0_k = sorted(s4_l6["attention"].keys())[0]
print("S4_CTRL_SAMPLE:", ctrl0_k, json.dumps(s4_l6["controllers"][ctrl0_k], default=str)[:260])
print("S4_ATTN_SAMPLE:", attn0_k, json.dumps(s4_l6["attention"][attn0_k], default=str)[:260])

# Quick CPU step timing on Qwen2.5-0.5B
MODEL = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987"
t0 = time.monotonic()
m = AutoModelForCausalLM.from_pretrained(MODEL, dtype=torch.bfloat16, local_files_only=True)
m.requires_grad_(False)
# Add tiny LoRA-like grad on layer 0 q_proj just to time fwd+bwd
p = torch.nn.Parameter(torch.randn(8, m.config.hidden_size) * 0.01)
t1 = time.monotonic()
x = torch.randint(0, 1000, (4, 192))
y = x.clone()
with torch.no_grad():
    out = m(input_ids=x, labels=y)
t2 = time.monotonic()
# Fwd+bwd with grad on last layer proj
m.model.layers[0].self_attn.q_proj.weight.requires_grad_(True)
out2 = m(input_ids=x, labels=y)
out2.loss.backward()
t3 = time.monotonic()
print(f"CPU_TIMING Qwen2.5-0.5B bf16 (B=4,T=192): load={t1-t0:.2f}s eval_fwd={t2-t1:.2f}s train_fwdbwd={t3-t2:.2f}s threads={torch.get_num_threads()}")
