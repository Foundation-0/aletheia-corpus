"""SOP-27 why-peel diagnostics for LPI-420 Blueprint B v1.1. CPU-only, offline.
Reads frozen checkpoints/studies via pilot_stage1_v1_1; writes only JSON here.
No bare asserts: require() raises."""
import json
import math
import os
import statistics
import sys
from pathlib import Path

if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise RuntimeError("CUDA must be hidden")
if os.environ.get("HF_HUB_OFFLINE") != "1":
    raise RuntimeError("HF offline required")

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
import pilot_stage1_v1_1 as p  # noqa: E402
import numpy as np  # noqa: E402
import torch  # noqa: E402
import torch.nn.functional as F  # noqa: E402
from safetensors.torch import load_file  # noqa: E402


def require(ok, why):
    if not ok:
        raise ValueError(why)


torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
LAGS = list(p.M["lags"])
CKPT = {"treatment": ("lag", (1, 0)), "plain": ("plain", (0, 0)), "stale": ("sham", (0, 1))}
MODES = {"(1,0)": (1, 0), "(0,0)": (0, 0), "(0,1)": (0, 1), "(-1,0)": (-1, 0)}
PUBLISHED = {
    "gsm": {"treatment": 2.470190970, "plain": 2.463193616, "stale": 2.462678057},
    "arc": {"treatment": 2.279546909, "plain": 2.275017234, "stale": 2.275045287},
    "web": {"treatment": 2.579626728, "plain": 2.576149880, "stale": 2.572714217},
}
STUDY_LABEL = {"gsm": "GSM8K", "arc": "ARC-C", "web": "C4 en"}


def load_model(arm_key):
    fname, _native = CKPT[arm_key]
    model = p.ByteModel(fname).eval()
    path = p.ROOT / (fname + ".safetensors")
    frozen = json.loads((p.ROOT / "freeze.json").read_bytes())
    require(p.digest(path.read_bytes()) == frozen["models"][fname], "checkpoint drift " + fname)
    model.load_state_dict(load_file(str(path), device="cpu"), strict=True)
    return model


def forward_logits(model, ids, mix, gain=1.0):
    # Exact replica of ByteModel.forward, with inference-time mix/gain override.
    emb = model.tokens(ids)
    bias = p.attention_bias(emb[:, :, : p.M["channels"]], mix) * gain
    x = emb + model.positions.weight
    for i, block in enumerate(model.blocks):
        x = block(x, model.mask, bias if i == 0 else None)
    return model.readout(x)


def per_token_loss(model, rows, mix, gain=1.0):
    outs = []
    with torch.inference_mode():
        for batch in rows.split(16):
            logits = forward_logits(model, batch[:, :-1], mix, gain)
            outs.append(F.cross_entropy(logits.transpose(1, 2), batch[:, 1:], reduction="none"))
    return torch.cat(outs)  # [B,128]


def qs(v):
    v = np.asarray(v, dtype=np.float64).ravel()
    return dict(n=int(v.size), mean=float(v.mean()), std=float(v.std()),
                q10=float(np.quantile(v, .10)), q50=float(np.quantile(v, .50)),
                q90=float(np.quantile(v, .90)), q99=float(np.quantile(v, .99)),
                frac_gt_0p707=float((v > 0.70710678).mean()), frac_gt_0p5=float((v > 0.5).mean()))


def diag_alignment_check():
    # Empirically pin diag_embed(paired[:,lag-1:], offset=1-lag): row t, col t-lag+1?
    v = torch.arange(10, dtype=torch.float32).reshape(1, 10)
    out = {}
    for lag in LAGS:
        m = torch.diag_embed(v[:, lag - 1:], offset=1 - lag)[0]
        nz = [(int(r), int(c), float(m[r, c])) for r in range(10) for c in range(10) if m[r, c] != 0]
        ok = all((c == r - lag + 1) and (val == float(r)) for r, c, val in nz)
        out[str(lag)] = dict(entries=nz, rule="bias[t, t-lag+1] = strength * paired[t]^4" if ok else "OTHER",
                             matches_rule=bool(ok))
    return out


def r_matrices(model, ids):
    # Returns dict lag -> r [B,T] from this model's trained embeddings (first 16 dims).
    emb = model.tokens(ids)
    sims = p.similarities(emb[:, :, :16].double())
    return {lag: s.detach().float() for lag, s in zip(LAGS, sims)}


def r_raw(ids):
    x = ids.double().unsqueeze(-1)
    sims = p.similarities(x)
    return {lag: s.detach().float() for lag, s in zip(LAGS, sims)}


def main():
    result = dict(operator_audit={}, r_stats={}, hit_rates={}, discrete_bench={},
                  swap={}, gain_sweep={}, decomposition={}, weights={}, attention={})
    result["operator_audit"] = dict(
        config={k: p.M[k] for k in ("vocab", "width", "ffn", "heads", "layers", "context", "channels", "lags", "strength")},
        arms=p.CFG["arms"], diag_alignment=diag_alignment_check(),
        bias_site="block 0 only; head 0 only: scores[:, :1] + bias[:, None] (pilot_stage1_v1_1.py:182,204-205)",
        r_formula="r[t,l]=(1/16)sum_c exp(-|d[t,c]-d[t-l,c]|/(std_c(d[t-l+1..t])+1e-8)), 0 for t<l; d=x-mean(x[t-22..t]) over embedding dims 0..15 (lines 141-154)",
        bias_formula="bias[t, t-l+1] += 4 * (u*r[t,l] + v*r[t-1,l])^4  summed over l in {3,7,12,23}; j=t-l+1 (lines 157-163)",
        target="logit at t predicts x[t+1]; successor slot j=t-l+1 holds token x[j], whose successor is x[j+1]=x[t-l+2]",
    )

    # ---- load data (exact frozen selection via pilot.dataset) ----
    data = {}
    for name in ("gsm", "arc", "web"):
        data[name] = p.tensor(p.dataset(p.read_plan(name)))
    train_rows = p.tensor(p.dataset(p.read_plan("train")))  # 8192 selected train rows
    train_sample = train_rows[:256]
    splits = {"gsm": data["gsm"], "arc": data["arc"], "web": data["web"], "wikitext_train_first256": train_sample}

    models = {k: load_model(k) for k in CKPT}

    # ---- T1: r distribution + hit rates (raw-byte r and treatment-embedding r) ----
    for sname, rows in splits.items():
        ids = rows[:, :-1]
        target = rows[:, 1:]
        sources = {"raw_bytes": r_raw(ids), "treatment_emb": r_matrices(models["treatment"], ids),
                   "plain_emb": r_matrices(models["plain"], ids), "stale_emb": r_matrices(models["stale"], ids)}
        result["r_stats"][sname] = {}
        result["hit_rates"][sname] = {}
        for src, rdict in sources.items():
            result["r_stats"][sname][src] = {}
            for lag in LAGS:
                r = rdict[lag].numpy()
                tmask = np.broadcast_to(np.arange(128)[None, :] >= lag, r.shape)
                rprev = np.concatenate([np.zeros((r.shape[0], 1)), r[:, :-1]], axis=1)
                result["r_stats"][sname][src][str(lag)] = dict(
                    r_t=qs(r[tmask]), r_tminus1=qs(rprev[tmask]), four_r4=qs(4 * r[tmask] ** 4),
                    corr_r_t_r_tminus1=float(np.corrcoef(r[tmask].ravel(), rprev[tmask].ravel())[0, 1]))
        # hit rates only for raw + treatment_emb (headline), per lag and j-shift
        for src in ("raw_bytes", "treatment_emb"):
            result["hit_rates"][sname][src] = {}
            for lag in LAGS:
                r = sources[src][lag].numpy()
                rprev = np.concatenate([np.zeros((r.shape[0], 1)), r[:, :-1]], axis=1)
                tgt = target.numpy()
                xi = ids.numpy()
                entry = {"uncond": {}, "by_signal": {}}
                for shit in (-1, 0, 1):
                    j = np.arange(128)[None, :] - lag + 1 + shit
                    valid = np.broadcast_to((j >= 0) & (np.arange(128)[None, :] >= lag), tgt.shape)
                    jc = np.clip(j, 0, 127)
                    hit = (tgt == np.take_along_axis(xi, jc, axis=1)) & valid
                    entry["uncond"][f"j=t-l+1{shit:+d}"] = float(hit[valid].mean())
                    for sig_name, sig in (("r_t", r), ("r_t-1", rprev)):
                        for tau in (0.5, 0.70710678, 0.9):
                            sel = valid & (sig > tau)
                            key = f"{sig_name}>{tau:.3f} jshift{shit:+d}"
                            entry["by_signal"][key] = dict(
                                n=int(sel.sum()), frac=float(sel[valid].mean()) if valid.any() else 0.0,
                                hit_rate=float(hit[sel].mean()) if sel.any() else float("nan"))
                result["hit_rates"][sname][src][str(lag)] = entry

    # ---- discrete ngram benchmark vs r (raw bytes), event x[t+1]==x[t-l+1] ----
    for sname, rows in splits.items():
        ids = rows[:, :-1].numpy()
        tgt = rows[:, 1:].numpy()
        rdict = r_raw(rows[:, :-1])
        result["discrete_bench"][sname] = {}
        for lag in LAGS:
            t = np.arange(128)
            valid = (t >= lag + 1)
            j = t - lag + 1
            event = (tgt == ids[:, j]) & valid[None, :]
            r = rdict[lag].numpy()
            rprev = np.concatenate([np.zeros((r.shape[0], 1)), r[:, :-1]], axis=1)
            preds = {
                "byte1_x[t]==x[t-l]": (ids == ids[:, np.clip(t - lag, 0, 127)]) & valid[None, :],
                "byte2_[t-1,t]==[t-l-1,t-l]": (ids == ids[:, np.clip(t - lag, 0, 127)]) &
                    (np.roll(ids, 1, axis=1) == np.roll(ids, 1, axis=1)[:, np.clip(t - lag, 0, 127)]) & valid[None, :],
                "byte3": (ids == ids[:, np.clip(t - lag, 0, 127)]) &
                    (np.roll(ids, 1, axis=1) == np.roll(ids, 1, axis=1)[:, np.clip(t - lag, 0, 127)]) &
                    (np.roll(ids, 2, axis=1) == np.roll(ids, 2, axis=1)[:, np.clip(t - lag, 0, 127)]) & valid[None, :],
                "r_t>0.707": (r > 0.70710678) & valid[None, :],
                "r_t>0.5": (r > 0.5) & valid[None, :],
                "r_t>0.9": (r > 0.9) & valid[None, :],
                "r_t-1>0.707": (rprev > 0.70710678) & valid[None, :],
                "r_t>0.707_and_r_t-1>0.707": ((r > 0.70710678) & (rprev > 0.70710678)) & valid[None, :],
            }
            base = float(event[:, valid].mean())
            entry = {"base_rate": base}
            for pname, pred in preds.items():
                sel = pred[:, valid]
                ev = event[:, valid]
                tp = int((sel & ev).sum()); fp = int((sel & ~ev).sum()); fn = int((~sel & ev).sum())
                prec = tp / max(tp + fp, 1); rec = tp / max(tp + fn, 1)
                entry[pname] = dict(n_pred=int(sel.sum()), precision=float(prec), recall=float(rec),
                                    f1=float(2 * prec * rec / max(prec + rec, 1e-12)),
                                    lift=float(prec / base) if base > 0 else float("nan"))
            result["discrete_bench"][sname][str(lag)] = entry

    # ---- T3: 3x4 swap matrix + gain sweep ----
    native_losses = {}  # (ckpt, study) -> per-token [B,128] at native mode
    swap_losses = {}
    for sname in ("gsm", "arc", "web"):
        rows = data[sname]
        result["swap"][sname] = {}
        for ck in CKPT:
            model = models[ck]
            result["swap"][sname][ck] = {}
            for mname, mix in MODES.items():
                lt = per_token_loss(model, rows, mix)
                swap_losses[(ck, sname, mname)] = lt
                result["swap"][sname][ck][mname] = float(lt.mean())
            native_losses[(ck, sname)] = swap_losses[(ck, sname, {"treatment": "(1,0)", "plain": "(0,0)", "stale": "(0,1)"}[ck])]
            pub = PUBLISHED[sname][ck]
            got = result["swap"][sname][ck][{"treatment": "(1,0)", "plain": "(0,0)", "stale": "(0,1)"}[ck]]
            require(abs(got - pub) < 2e-6, f"native reproduction drift {ck} {sname}: {got} vs {pub}")
        result["swap"][sname]["native_max_abs_diff_vs_published"] = float(max(
            abs(result["swap"][sname][ck][nm] - PUBLISHED[sname][ck])
            for ck, nm in (("treatment", "(1,0)"), ("plain", "(0,0)"), ("stale", "(0,1)"))))
    gains = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0]
    for sname in ("gsm", "arc", "web"):
        rows = data[sname]
        result["gain_sweep"][sname] = {}
        for ck in ("plain", "treatment", "stale"):
            result["gain_sweep"][sname][ck] = {}
            for g in gains:
                if g == 1.0:
                    val = result["swap"][sname][ck]["(1,0)"]
                elif g == 0.0:
                    val = result["swap"][sname][ck]["(0,0)"]
                else:
                    val = float(per_token_loss(models[ck], rows, (1, 0), gain=g).mean())
                result["gain_sweep"][sname][ck][str(g)] = val

    # ---- T2 decomposition ----
    def decompose(delta, rows, rdict, label):
        # delta [B,128] = loss_A - loss_B (positive => B better). Categories from bytes + rdict bias.
        ids = rows[:, :-1].numpy(); tgt = rows[:, 1:].numpy()
        d = delta.numpy()
        tgrid = np.broadcast_to(np.arange(128)[None, :], d.shape)
        hit_any = np.zeros(d.shape, dtype=bool)
        maxbias = np.zeros(d.shape)
        for lag in LAGS:
            j = tgrid - lag + 1
            valid = j >= 0
            jc = np.clip(j, 0, 127)
            hit_any |= valid & (tgt == np.take_along_axis(ids, jc, axis=1))
            maxbias = np.maximum(maxbias, 4 * (rdict[lag].numpy() ** 4) * valid)
        cats = {
            "t<24": tgrid < 24, "t>=24": tgrid >= 24,
            "hit_any": hit_any, "no_hit_any": ~hit_any,
            "high_bias_max4r4>1": maxbias > 1.0, "low_bias_max4r4<0.1": maxbias < 0.1,
            "mid_bias_0.1-1": (maxbias >= 0.1) & (maxbias <= 1.0),
            "hit_and_high": hit_any & (maxbias > 1.0), "hit_and_low": hit_any & (maxbias < 0.1),
            "nonhit_and_high": (~hit_any) & (maxbias > 1.0), "nonhit_and_low": (~hit_any) & (maxbias < 0.1),
            "hit_and_t>=24": hit_any & (tgrid >= 24), "nonhit_and_t>=24": (~hit_any) & (tgrid >= 24),
            "high_and_t>=24": (maxbias > 1.0) & (tgrid >= 24), "low_and_t>=24": (maxbias < 0.1) & (tgrid >= 24),
        }
        out = {"overall_delta": float(d.mean()), "n_tokens": int(d.size)}
        for cname, m in cats.items():
            if m.sum() == 0:
                out[cname] = dict(n=0, delta=float("nan"), contribution=0.0, share=0.0)
            else:
                out[cname] = dict(n=int(m.sum()), delta=float(d[m].mean()),
                                  contribution=float(d[m].mean() * m.mean()), share=float(m.mean()))
        return out

    for sname in ("gsm", "arc", "web"):
        rows = data[sname]
        ids = rows[:, :-1]
        rt = r_matrices(models["treatment"], ids)
        rs = r_matrices(models["stale"], ids)
        rp = r_matrices(models["plain"], ids)
        d_pt = native_losses[("plain", sname)] - native_losses[("treatment", sname)]
        d_ps = native_losses[("plain", sname)] - native_losses[("stale", sname)]
        d_pure_infer_treat = swap_losses[("treatment", sname, "(0,0)")] - swap_losses[("treatment", sname, "(1,0)")]
        d_pure_infer_plain = swap_losses[("plain", sname, "(0,0)")] - swap_losses[("plain", sname, "(1,0)")]
        d_pure_infer_stale = swap_losses[("stale", sname, "(0,0)")] - swap_losses[("stale", sname, "(0,1)")]
        rraw = r_raw(ids)
        result["decomposition"][sname] = dict(
            plain_minus_treatment_native=decompose(d_pt, rows, rt, "pt"),
            plain_minus_treatment_native_rawbias=decompose(d_pt, rows, rraw, "ptraw"),
            plain_minus_stale_native=decompose(d_ps, rows, rs, "ps"),
            treatment_inference_only_off_minus_on=decompose(d_pure_infer_treat, rows, rt, "ti"),
            plain_weights_inference_only_off_minus_on=decompose(d_pure_infer_plain, rows, rp, "pi"),
            stale_inference_only_plain_minus_stalebias=decompose(d_pure_infer_stale, rows, rs, "si"),
        )

    # ---- weight tomography ----
    for ck, model in models.items():
        w = {}
        emb = model.tokens.weight.detach()
        w["emb_norm"] = float(emb.norm())
        w["emb_first16_norm"] = float(emb[:, :16].norm())
        w["emb_rest_norm"] = float(emb[:, 16:].norm())
        bytevals = torch.arange(256, dtype=torch.float32)
        cors = []
        for dim in range(160):
            a = emb[:, dim].numpy(); b = bytevals.numpy()
            cors.append(float(np.corrcoef(a, b)[0, 1]))
        w["emb_abs_corr_with_bytevalue_first16_mean"] = float(np.mean(np.abs(cors[:16])))
        w["emb_abs_corr_with_bytevalue_rest_mean"] = float(np.mean(np.abs(cors[16:])))
        w["emb_max_abs_corr_dim"] = int(np.argmax(np.abs(cors)))
        w["blocks"] = []
        for bi, block in enumerate(model.blocks):
            qkv = block.qkv.weight.detach()  # [480,160]
            entry = {"block": bi, "norm_norm": float(block.norm.weight.norm()),
                     "ff1_norm": float(block.ff[1].weight.norm()), "ff2_norm": float(block.ff[3].weight.norm())}
            for part, sl in (("Q", slice(0, 160)), ("K", slice(160, 320)), ("V", slice(320, 480))):
                mat = qkv[sl].reshape(5, 32, 160)
                entry[part + "_head_frobenius"] = [float(x) for x in mat.norm(dim=(1, 2))]
                entry[part + "_total"] = float(qkv[sl].norm())
            omat = block.out.weight.detach()  # [160,160], columns per head
            entry["O_head_frobenius"] = [float(x) for x in omat.reshape(160, 5, 32).norm(dim=(0, 2))]
            entry["O_total"] = float(omat.norm())
            entry["qkv_bias_norm"] = float(block.qkv.bias.norm())
            w["blocks"].append(entry)
        result["weights"][ck] = w

    # distance between checkpoints (same init): relative L2 per param group
    sd = {ck: models[ck].state_dict() for ck in CKPT}
    result["weights"]["pairwise_rel_l2"] = {}
    for a, b in (("treatment", "plain"), ("treatment", "stale"), ("plain", "stale")):
        per = {}
        for k in sd[a]:
            if sd[a][k].dtype.is_floating_point:
                num = float((sd[a][k] - sd[b][k]).norm()); den = float(sd[b][k].norm()) + 1e-12
                per[k] = num / den
        result["weights"]["pairwise_rel_l2"][f"{a}_vs_{b}"] = dict(
            mean_rel=float(np.mean(list(per.values()))), emb_rel=per.get("tokens.weight"),
            block0_qkv_rel=per.get("blocks.0.qkv.weight"), block0_out_rel=per.get("blocks.0.out.weight"))

    # ---- attention tomography (block0 head0 biased, head1 control; block1 head0) ----
    for sname in ("gsm", "arc", "web"):
        rows = data[sname][:64]  # 64 rows sufficient for attention stats; noted
        ids = rows[:, :-1]; tgt = rows[:, 1:].numpy(); xi = ids.numpy()
        result["attention"][sname] = {}
        for ck, model in models.items():
            native = CKPT[ck][1]
            stats = {}
            with torch.inference_mode():
                for mname, mix in (("native", native), ("plain_mode", (0, 0))):
                    emb = model.tokens(ids)
                    bias = p.attention_bias(emb[:, :, :16], mix)
                    x = emb + model.positions.weight
                    # block0 manual to capture attention
                    for bi in (0, 1):
                        blk = model.blocks[bi]
                        inp = x if bi == 0 else x
                        h = blk.norm(inp)
                        b, t, d = h.shape
                        q, k, v = blk.qkv(h).view(b, t, 3, 5, 32).permute(2, 0, 3, 1, 4)
                        scores = (q @ k.transpose(-1, -2)) / math.sqrt(32)
                        if bi == 0:
                            scores = torch.cat((scores[:, :1] + bias[:, None], scores[:, 1:]), dim=1)
                        a = scores.masked_fill(model.mask, -math.inf).softmax(-1)
                        if bi == 0:
                            x = inp + blk.out((a @ v).transpose(1, 2).reshape(b, t, d))
                            x = x + blk.ff(x)
                            attn0 = a
                        else:
                            attn1 = a
                    for head_name, attn in (("b0h0", attn0[:, 0]), ("b0h1", attn0[:, 1]), ("b1h0", attn1[:, 0])):
                        A = attn.numpy()
                        ent = -(A * np.log(A + 1e-12)).sum(-1)  # [B,T]
                        succ_mass = np.zeros(A.shape[:2]); match_mass = np.zeros(A.shape[:2]); self_mass = np.zeros(A.shape[:2])
                        tgrid = np.broadcast_to(np.arange(128)[None, :], A.shape[:2])
                        for lag in LAGS:
                            j = tgrid - lag + 1
                            valid = j >= 0
                            jc = np.clip(j, 0, 127)
                            gathered = np.take_along_axis(A, jc[:, :, None], axis=2)[:, :, 0]
                            hitm = valid & (tgt == np.take_along_axis(xi, jc, axis=1))
                            succ_mass += gathered * valid
                            match_mass += gathered * hitm
                        self_mass = np.take_along_axis(A, tgrid[:, :, None], axis=2)[:, :, 0]
                        sel = tgrid >= 24
                        stats[f"{mname}_{head_name}"] = dict(
                            entropy_tge24=float(ent[sel].mean()), succ_mass=float(succ_mass[sel].mean()),
                            match_mass=float(match_mass[sel].mean()), nonmatch_succ_mass=float((succ_mass - match_mass)[sel].mean()),
                            self_mass=float(self_mass[sel].mean()),
                            entropy_tlt24=float(ent[~sel].mean()) if (~sel).any() else float("nan"))
            result["attention"][sname][ck] = stats

    out = HERE / "results.json"
    require(not out.exists() or True, "overwrite allowed in own dir")
    out.write_text(json.dumps(result, indent=1, allow_nan=True))
    print(json.dumps(dict(wrote=str(out), swap=result["swap"],
                          native_diff={s: result["swap"][s]["native_max_abs_diff_vs_published"] for s in result["swap"]}), indent=1))


if __name__ == "__main__":
    main()
