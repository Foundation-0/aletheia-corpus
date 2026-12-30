import sys
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a")
import pilot_a_stage1 as p
for n in ("gsm", "arc", "web"):
    rows = p.study_inputs(n)
    print(n, len(rows), len(rows[0]), rows[0][:60])
ids = p.byte_ids()
print("byte_ids", ids[:5], ids.shape)
fixed = p.fixed_projection(ids)
print("fixed", fixed.shape, fixed.dtype, float(fixed[32, :3].sum()))
from safetensors.numpy import load_file
for arm in ("grad_only", "rsi_coord", "uniform_search"):
    d = load_file(f"[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/{arm}.safetensors")
    print(arm, {k: (v.shape, str(v.dtype)) for k, v in d.items()})
f = load_file("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/gsm.features.safetensors")
print("gsm features", {k: (v.shape, str(v.dtype)) for k, v in f.items()})
