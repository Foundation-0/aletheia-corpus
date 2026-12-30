"""Supplement: true repulsion (gain<0), diag alignment long-vector, init-vs-trained embedding drift. CPU-only."""
import json
import os
import sys
from pathlib import Path

if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise RuntimeError("CUDA must be hidden")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import why_peel as wp  # noqa: E402
import pilot_stage1_v1_1 as p  # noqa: E402
import torch  # noqa: E402
import numpy as np  # noqa: E402

out = {}
# diag alignment with long vector
align = {}
for lag in wp.LAGS:
    v = torch.arange(130, dtype=torch.float32).reshape(1, 130)
    m = torch.diag_embed(v[:, lag - 1:], offset=1 - lag)[0]
    nz = [(int(r), int(c)) for r in range(130) for c in range(130) if m[r, c] != 0]
    ok = all(c == r - lag + 1 and float(m[r, c]) == float(r) for r, c in nz)
    align[str(lag)] = dict(ok=bool(ok), first=nz[0], last=nz[-1], n=len(nz))
out["diag_alignment_long"] = align

# pow4 sign erasure proof
r = torch.tensor([0.3, 0.8])
out["pow4_sign"] = dict(neg=float(((-r) ** 4).sum()), pos=float((r ** 4).sum()),
                        equal=bool(torch.equal((-(-r)) ** 4, r ** 4)) if False else bool(torch.equal(((-1.0 * r) ** 4), r ** 4)))

models = {k: wp.load_model(k) for k in wp.CKPT}
gm = p.initialized("plain").eval()
with torch.no_grad():
    init_emb = gm.tokens.weight.clone()
for ck, model in models.items():
    e = model.tokens.weight.detach()
    out[f"init_drift_{ck}"] = dict(
        rel_l2_vs_init=float(((e - init_emb).norm() / init_emb.norm())),
        init_norm=float(init_emb.norm()), trained_norm=float(e.norm()),
        first16_rel=float(((e[:, :16] - init_emb[:, :16]).norm() / init_emb[:, :16].norm())))

# per-block pairwise rel diffs
sd = {ck: m.state_dict() for ck, m in models.items()}
out["per_block_rel"] = {}
for a, b in (("treatment", "plain"), ("plain", "stale")):
    out["per_block_rel"][f"{a}_vs_{b}"] = {}
    for bi in range(4):
        for suffix in ("qkv.weight", "out.weight", "norm.weight"):
            k = f"blocks.{bi}.{suffix}"
            out["per_block_rel"][f"{a}_vs_{b}"][k] = float(((sd[a][k] - sd[b][k]).norm() / sd[b][k].norm()))
    out["per_block_rel"][f"{a}_vs_{b}"]["readout.1.weight"] = float(
        ((sd[a]["readout.1.weight"] - sd[b]["readout.1.weight"]).norm() / sd[b]["readout.1.weight"].norm()))

# true repulsion: gain -0.5,-1,-2 on (1,0) direction (= bias * gain)
out["true_repulsion"] = {}
for sname in ("gsm", "arc", "web"):
    rows = p.tensor(p.dataset(p.read_plan(sname)))
    out["true_repulsion"][sname] = {}
    for ck, model in models.items():
        out["true_repulsion"][sname][ck] = {}
        for g in (-2.0, -1.0, -0.5, -0.25):
            out["true_repulsion"][sname][ck][str(g)] = float(wp.per_token_loss(model, rows, (1, 0), gain=g).mean())

# pooled hit precision (raw r_t>0.707) across 3 held-out studies per lag
out["pooled_hit"] = {}
for lag in wp.LAGS:
    tp = fp = fn = 0
    tp_s = fp_s = 0
    for sname in ("gsm", "arc", "web"):
        rows = p.tensor(p.dataset(p.read_plan(sname)))
        ids = rows[:, :-1].numpy(); tgt = rows[:, 1:].numpy()
        rr = wp.r_raw(rows[:, :-1])[lag].numpy()
        t = np.arange(128); valid = t >= lag
        j = np.clip(t - lag + 1, 0, 127)
        event = (tgt == ids[:, j]) & valid[None, :]
        for arr, (a_tp,) in ((None, (0,)),):
            pass
        pred = (rr > 0.70710678) & valid[None, :]
        rprev = np.concatenate([np.zeros((rr.shape[0], 1)), rr[:, :-1]], axis=1)
        preds = (rprev > 0.70710678) & valid[None, :]
        tp += int((pred & event).sum()); fp += int((pred & ~event).sum()); fn += int((~pred & event).sum())
        tp_s += int((preds & event).sum()); fp_s += int((preds & ~event).sum())
    out["pooled_hit"][str(lag)] = dict(
        r_t_precision=tp / max(tp + fp, 1), r_t_recall=tp / max(tp + fn, 1),
        r_tminus1_precision=tp_s / max(tp_s + fp_s, 1), n_pred=tp + fp)

path = HERE / "supp_results.json"
path.write_text(json.dumps(out, indent=1, allow_nan=True))
print(json.dumps(out, indent=1))
