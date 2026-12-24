#!/usr/bin/env python3
import time, torch
from transformers import AutoModelForCausalLM
MODEL = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987"
t0 = time.monotonic()
m = AutoModelForCausalLM.from_pretrained(MODEL, dtype=torch.float32, local_files_only=True)
m.requires_grad_(False)
x = torch.randint(0, 1000, (2, 192))
t1 = time.monotonic()
with torch.no_grad():
    _ = m(input_ids=x, labels=x)
t2 = time.monotonic()
m.model.layers[0].self_attn.q_proj.weight.requires_grad_(True)
out = m(input_ids=x, labels=x)
out.loss.backward()
t3 = time.monotonic()
print(f"F32_CPU Qwen2.5-0.5B (B=2,T=192): load={t1-t0:.2f}s eval_fwd={t2-t1:.2f}s fwdbwd={t3-t2:.2f}s")
