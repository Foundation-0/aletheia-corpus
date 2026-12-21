"""PARTIAL W18-A2 feasibility probe; this is not the requested E2/E3 study.

Measures the actual full-vocabulary Gram computation and quantizer on cached
weights, and evaluates exact Gram clipping on the first 128-column block only.
It does not measure held-out language, arithmetic, activation calibration, or
network quantization. Timings go to stderr and are excluded from the JSON.
"""
import ast
import hashlib
import json
import os
from pathlib import Path
import sys
import time

os.environ.update(MKL_CBWR='COMPATIBLE', MKL_DYNAMIC='FALSE', OMP_DYNAMIC='FALSE',
                  OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='6', MKL_NUM_THREADS='6')
import torch
from safetensors import safe_open

torch.set_num_threads(6)
torch.set_num_interop_threads(1)
torch.use_deterministic_algorithms(True)
torch.manual_seed(2101601)
ROOT = Path(__file__).resolve().parent.parent
HUB = Path.home() / '.cache/huggingface/hub'
PATHS = {
    'B': HUB / 'models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323/model.safetensors',
    'I': HUB / 'models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306/model.safetensors',
}
ALPHAS = (0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.0)


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def quantize(w, bits, alpha=1.0):
    """Symmetric signed absmax RTN; groups of 128 along input dimension."""
    shape = w.shape
    grouped = w.reshape(-1, 128)
    qmax = (1 << (bits - 1)) - 1
    scale = (grouped.abs().amax(dim=1, keepdim=True) * alpha / qmax).clamp_min(1e-30)
    return ((grouped / scale).round().clamp(-qmax, qmax) * scale).reshape(shape)


def run_model(name):
    with safe_open(PATHS[name], framework='pt', device='cpu') as f:
        weight = f.get_tensor('model.layers.27.mlp.down_proj.weight').float()
        require(tuple(weight.shape) == (1536, 8960), 'unexpected down shape')
        gate = f.get_tensor('model.layers.27.mlp.gate_proj.weight').float()
        start = time.monotonic()
        q = quantize(gate, 3)
        print(f'{name} gate quantize seconds: {time.monotonic()-start:.3f}', file=sys.stderr, flush=True)
        del q, gate
        emb = f.get_tensor('model.embed_tokens.weight').float()
        gain = f.get_tensor('model.norm.weight').float()
        start = time.monotonic()
        gram = emb.T @ emb
        print(f'{name} full-vocabulary Gram seconds: {time.monotonic()-start:.3f}', file=sys.stderr, flush=True)
        del emb
        gain_gram = gain[:, None] * gram * gain[None, :]
        block = weight[:, :128].contiguous()
        result = {}
        for bits in (2, 3):
            losses = {'frob': [], 'raw_e': [], 'gain_egamma': []}
            for alpha in ALPHAS:
                delta = block - quantize(block, bits, alpha)
                losses['frob'].append(float(delta.square().sum()))
                losses['raw_e'].append(float((delta * (gram @ delta)).sum()))
                losses['gain_egamma'].append(float((delta * (gain_gram @ delta)).sum()))
            result[str(bits)] = {key: {'values': values, 'best_alpha': ALPHAS[min(range(len(values)), key=values.__getitem__)]} for key, values in losses.items()}
        return {'first_block_global_clip_objectives': result}


def main():
    require(sys.flags.isolated and sys.dont_write_bytecode, 'requires -I -B')
    require(os.environ.get('CUDA_VISIBLE_DEVICES') == '' and os.environ.get('HF_HUB_OFFLINE') == '1', 'requires offline CPU')
    script = Path(__file__).resolve()
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(script.read_text()))), 'bare assert')
    result = {'status': 'INCOMPLETE_FEASIBILITY_ONLY', 'scope': 'E3 first input block, global clip objectives; E2 and held-out evaluation not run',
              'script_sha256': hashlib.sha256(script.read_bytes()).hexdigest(), 'alphas': ALPHAS, 'models': {}}
    with torch.inference_mode():
        for name in ('B', 'I'):
            result['models'][name] = run_model(name)
    (ROOT / 'w18a2_results.json').write_text(json.dumps(result, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n')


if __name__ == '__main__':
    main()
