"""Exercise vanilla model surgery, export, reload and cached decode on a tiny CPU Qwen2."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

import numpy as np
import torch
from transformers import AutoModelForCausalLM, Qwen2Config, Qwen2ForCausalLM

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import pilot_d_stage1 as p


def cold(path, result):
    torch.set_num_threads(1)
    model = AutoModelForCausalLM.from_pretrained(path, trust_remote_code=False, local_files_only=True,
                                                use_safetensors=True, dtype=torch.bfloat16,
                                                attn_implementation="sdpa").eval()
    ids = torch.arange(16).reshape(1, -1)
    with torch.inference_mode():
        logits = model(input_ids=ids, use_cache=False).logits.float().numpy()
    saved = np.fromfile(path.parent / "reference.f32", dtype="<f4").reshape(logits.shape)
    p.emit(result, dict(num_hidden_layers=model.config.num_hidden_layers,
                        architecture=type(model).__name__,
                        max_abs_logit_diff=float(np.max(np.abs(logits - saved)))))


def smoke():
    torch.set_num_threads(1)
    torch.manual_seed(420)
    config = Qwen2Config(vocab_size=128, hidden_size=32, intermediate_size=64, num_hidden_layers=4,
                         num_attention_heads=4, num_key_value_heads=2, max_position_embeddings=64,
                         tie_word_embeddings=True)
    config._attn_implementation = "sdpa"
    model = Qwen2ForCausalLM(config).to(dtype=torch.bfloat16).eval().requires_grad_(False)
    model_cfg = dict(depth=4, pruned_depth=2, dropped=2, hidden=32, vocab=128)
    ids = torch.arange(16).reshape(1, -1)
    with tempfile.TemporaryDirectory(prefix="lpi420-d-cpu-vanilla-") as root, torch.inference_mode(), \
            patch.dict(p.MODEL, **model_cfg), patch.object(p, "INTERIOR", (1, 2)):
        root = Path(root)
        initial = root / "initial"
        model.save_pretrained(initial)
        model = AutoModelForCausalLM.from_pretrained(initial, trust_remote_code=False, local_files_only=True,
                                                    use_safetensors=True, dtype=torch.bfloat16,
                                                    attn_implementation="sdpa").eval().requires_grad_(False)
        engine = p.gpu_engine(torch, model)
        original = p.state(())
        plan = p.state((1, 2), [0, 1, 3, 4])
        warm = model(input_ids=ids, use_cache=True, logits_to_keep=1)
        token = warm.logits.argmax(-1)
        nxt = model(input_ids=token, use_cache=True, cache=warm.cache, logits_to_keep=1)
        p.require(nxt.cache.get_seq_length() == 17 and len(nxt.cache.layers) == 4,
                  "vanilla cached decode contract drift")
        teacher_tiles = list(p.projected_tiles(model, ids, 15))
        ref = teacher_tiles[0][1]
        parity = p.runtime_fold_parity(engine, ids, plan)
        logits = model(input_ids=ids, use_cache=False).logits
        pair = p.tile_metrics(torch, ref, logits.reshape(-1, 128)[:15], ids[0, 1:])
        t = torch.log_softmax(ref.double(), dim=-1)
        s = torch.log_softmax(logits.reshape(-1, 128)[:15].double(), dim=-1)
        exact = torch.stack(((t.exp() * (t - s)).sum(-1), -s.gather(1, ids[:, 1:].T).squeeze(1)), -1)
        metric_error = float((pair - exact).abs().max())
        p.require(metric_error <= 1e-6, "full-vocabulary objective drift")
        logits.float().numpy().astype("<f4", copy=False).tofile(root / "reference.f32")
        count = sum(param.numel() for param in model.parameters())
        with patch.dict(p.CFG["base"], pruned_parameters=count):
            target, weight_size, _ = p.export_model(engine, plan, root)
        p.activate(engine, original)
        p.require(len(model.model.layers) == 4 and model.config.num_hidden_layers == 4,
                  "restoring the intact teacher failed")
        receipt = root / "cold.json"
        subprocess.run([sys.executable, "-I", "-B", str(Path(__file__)), str(target), str(receipt)],
                       check=True, capture_output=True)
        measured = json.loads(receipt.read_bytes())
        p.require(measured == dict(num_hidden_layers=2, architecture="Qwen2ForCausalLM", max_abs_logit_diff=0.0),
                  f"tiny vanilla cold reload mismatch: {measured}")
        return dict(status="PASS", device="cpu", synthetic_model=True, metric_fp64_reference_max_abs_diff=metric_error,
                    bf16_runtime_scaled_vs_folded_max_abs_diff=parity, export_safetensors_bytes=weight_size,
                    cold_reload=measured, cached_steps="PASS")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        cold(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        print(p.canonical(smoke()), end="")
