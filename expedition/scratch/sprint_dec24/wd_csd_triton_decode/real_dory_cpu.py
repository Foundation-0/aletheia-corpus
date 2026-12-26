"""CPU Triton decode on cached BF16 Dory L5 projections and a separate passkey test.

The Dory fixture feeds real embeddings of synthetic token IDs directly to L5,
bypassing earlier layers. The passkey fixture is entirely synthetic. Both
certificates refer to the stored keys and values after projection and rounding.
"""
import json
import math
import os
from pathlib import Path
import sys

if os.environ.get("CUDA_VISIBLE_DEVICES") != "" or os.environ.get("TRITON_INTERPRET") != "1":
    raise RuntimeError("Set CUDA_VISIBLE_DEVICES='' and TRITON_INTERPRET=1 for this CPU benchmark")

import torch
from safetensors import safe_open

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "frontier_multiplier/wd_csd_engine"))
from wd_csd_calibrator import compute_kubo_ando_congruence
from fused_wd_csd_decode import build_index, decode, fold_nope

SNAPSHOT = "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"
HUB = Path.home() / ".cache/huggingface/hub"
MODEL_DIR = "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots"
SHARD = "model-00001-of-00002.safetensors"
D, N, MARGIN = 128, 2048, 20.0


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _checked_decode(q, k, v, block, needle=None):
    hq, hkv, c = q.size(0), k.size(0), N // block
    index = build_index(k, v, cluster_size=block, use_box=True)
    out, sel = decode(q[None], index, scale=D**-0.5, margin=MARGIN, return_selection=True)
    # Independent grouped dense FP64 reference, with no expansion of the KV cache.
    score = (q.double().view(hkv, -1, D) @ k.double().transpose(1, 2)) * D**-0.5
    p = score.softmax(-1)
    value = v.double()
    dense = (p @ value).reshape(hq, D)
    s = score.view(hq, c, block)
    _require((sel.lb[0] <= s.amin(-1)).all() and (s.amax(-1) <= sel.ub[0]).all(),
             "FP64 score outside cluster enclosure")
    kept = torch.zeros(hq, c, dtype=torch.bool)
    for row, count in enumerate(sel.active_count[0].tolist()):
        ids = sel.active_ids[0, row, :count].long()
        _require(0 < count <= c and ((ids >= 0) & (ids < c)).all(), "invalid compact list")
        kept[row, ids] = True
        _require(kept[row].sum() == count, "duplicate compact ID")
    omitted = p.view(hq, c, block).sum(-1).masked_fill(kept, 0.0).sum(-1).max().item()
    mask = kept.repeat_interleave(block, 1).view_as(score)
    sparse = score.masked_fill(~mask, -math.inf).softmax(-1) @ value
    _require((sparse.reshape_as(dense) - dense).abs().max() <= 1e-6, "FP64 sparse parity")
    _require(torch.equal(dense.bfloat16(), out[0].bfloat16()), "BF16 output mismatch")
    error = (dense - out[0].double()).abs().max().item()
    _require(omitted <= N * math.exp(-MARGIN) and error <= 1e-6, "mass or output error")
    if needle is not None:
        rows = torch.arange(hq)
        _require((p.view(hq, N)[rows, needle] > 0.99).all(), "needle is not dominant")
        _require(kept[rows, needle // block].all(), "needle cluster missed")
        _require((kept.sum(1) < 0.30 * c).all(), "expected >70% pruning for every query")
        payload = v[rows // (hq // hkv), needle, :16]
        _require(torch.equal(out[0, :, :16].sign(), payload.float()), "passkey mismatch")
    pruned = kept.numel() - int(kept.sum())
    stats = (f"Bc={block} pruned={pruned}/{kept.numel()} ({pruned / kept.numel():.2%}) "
             f"mass_max={omitted:.3e} attn_linf={error:.3e}")
    return out[0], dense, stats


def _dory():
    # Prefer the pinned checkpoint. Only absent or unreadable files permit a skip.
    hf_home = Path(os.environ.get("HF_HOME", HUB.parent))
    hubs = (HUB, Path(os.environ.get("HF_HUB_CACHE", hf_home / "hub")))
    for hub in dict.fromkeys(hubs):
        root = hub / MODEL_DIR
        for snapshot in (root / SNAPSHOT, *sorted(root.glob("*"))):
            if all(os.access(snapshot / f, os.R_OK) for f in ("config.json", SHARD)):
                return _project_dory(snapshot)
    return "Dory L5 skipped (no readable BF16 snapshot)"


def _project_dory(snapshot):
    cfg = json.loads((snapshot / "config.json").read_text())
    hq, hkv = cfg["num_attention_heads"], cfg["num_key_value_heads"]
    _require(cfg["layer_types"][5] == "full_attention" and (hq, hkv, cfg["head_dim"]) == (24, 8, D),
             "unexpected Dory checkpoint layout")
    block, nc = 64, 256
    with safe_open(str(snapshot / SHARD), framework="pt", device="cpu") as f:
        emb = f.get_slice("model.embed_tokens.weight")[1024:1024 + nc + N]
        norm = f.get_tensor("model.layers.5.norm.weight")
        wq, wk, wv, wo = [f.get_tensor(f"model.layers.5.mixer.{p}_proj.weight") for p in "qkvo"]
    _require(all(w.dtype == torch.bfloat16 for w in (emb, norm, wq, wk, wv, wo)), "expected BF16")
    x = emb.float()
    x = (x * torch.rsqrt(x.square().mean(-1, True) + cfg["rms_norm_eps"])).bfloat16() * norm
    calib, x = x.float().split([nc, N])
    # Fit one metric per KV head, pooling the three associated Q heads.
    qc = (calib @ wq.float().T).view(nc, hkv, -1, D).transpose(0, 1).reshape(hkv, -1, D)
    kc = (calib @ wk.float().T).view(nc, hkv, D).transpose(0, 1).reshape(hkv, -1, block, D)
    resid = (kc - kc.mean(2, keepdim=True)).reshape(hkv, nc, D).double()
    qc = qc.double()
    pair = compute_kubo_ando_congruence(qc.mT @ qc / qc.size(1), resid.mT @ resid / nc)
    # Fold one GQA group at a time to avoid full FP64 copies of the projections.
    def logits(qw, kw):
        q_test = qw.double() @ x[-1].double()
        k_test = kw[0].double() @ x[:8].double().T
        return (q_test @ k_test) * D**-0.5

    q = torch.empty(hq, D, dtype=torch.bfloat16)
    k = torch.empty(hkv, N, D, dtype=torch.bfloat16)
    group = hq // hkv
    drift = 0.0
    for h in range(hkv):
        rows = slice(h * group, (h + 1) * group)
        wq_h, wk_h = wq.view(hq, D, -1)[rows], wk.view(hkv, D, -1)[h:h+1]
        fq, fk = fold_nope(wq_h, wk_h, pair.L_q[h:h+1], pair.L_k_inv[h:h+1])
        # Check folded FP64 projections on a held-out slice before BF16 rounding.
        err = (logits(fq, fk) - logits(wq_h, wk_h)).abs().max().item()
        _require(err < 1e-10, "FP64 projection fold changed logits")
        drift = max(drift, err)
        q[rows] = fq.float() @ x[-1]
        k[h] = x @ fk[0].float().T
    v = (x @ wv.float().T).view(N, hkv, D).transpose(0, 1).bfloat16().contiguous()
    out, dense, stats = _checked_decode(q, k, v, block)
    projections = torch.stack((out.double(), dense)).flatten(1).bfloat16().float() @ wo.float().T
    o_error = (projections[0] - projections[1]).abs().max().item()
    _require(o_error <= 1e-6, "L5 output projection mismatch")
    return (f"Dory2.0-4B-BF16 L5 NoPE GQA=24/8 synthetic_ids direct_embeddings "
            f"fold_linf={drift:.3e} {stats} o_proj_linf={o_error:.3e}")


def _passkeys():
    rng = torch.Generator(device="cpu").manual_seed(7773)

    def noise(*shape):
        return torch.randn(*shape, generator=rng)

    block = 32
    # Shared topic per block, adjacent-channel correlation, independent token noise.
    z = noise(2, N // block, D)
    topic = torch.nn.functional.normalize(z + 0.6 * z.roll(1, -1), dim=-1) * math.sqrt(D)
    k = topic.repeat_interleave(block, 1) + 0.16 * noise(2, N, D)
    group = torch.arange(8) // 4
    needle = torch.tensor([0, 319, 717, 2047, 89, 974, 1431, 1984])
    signal = topic[group, needle // block]
    k[group, needle] += 0.24 * signal
    q = 4.8 * (signal + 0.30 * noise(8, D))
    v = torch.tanh(0.75 * k + 0.55 * noise(2, N, D))
    v[group, needle, :16] = noise(8, 16).sign()
    _, _, stats = _checked_decode(q.bfloat16(), k.bfloat16(), v.bfloat16(), block, needle)
    return f"synthetic correlated GQA=8/2 needles=8/8 (100%) passkeys=8/8 {stats}"


@torch.no_grad()
def run():
    return f"BF16 (output parity exact) N={N} D={D} margin={MARGIN:g} | {_dory()} | {_passkeys()}"


if __name__ == "__main__":
    import argparse
    import time

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", action="store_true", help="print elapsed benchmark time to stderr")
    args = parser.parse_args()
    start = time.perf_counter()
    print(run())
    if args.time:
        print(f"CPU end-to-end including calibration + interpreter + audit {time.perf_counter()-start:.3f}s",
              file=sys.stderr)
