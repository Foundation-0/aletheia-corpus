"""SOP-25 x SOP-27 diagnostic peel for LPI-420 Blueprint A. CPU-only, frozen features."""
import json, math, sys, time
from pathlib import Path
import numpy as np

BASE_A = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a")
REL = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1")
sys.path.insert(0, str(BASE_A))
import pilot_a_stage1 as pilot  # read-only reuse: study_inputs, byte_ids, fixed_projection
from safetensors.numpy import load_file

def require(ok, why):
    if not ok:
        raise ValueError(why)

STUDIES = ["gsm", "arc", "web"]
GAINS = {"grad_only": [1.0]*8,
         "rsi_coord": [0.5, 1.0, 2.0, 0.0, 0.5, 1.0, 1.5, 0.0],
         "uniform_search": [0.0, 1.0, 1.5, 0.0, 2.0, 0.5, 1.5, 0.0]}
GRID = np.array([0.0, 0.5, 1.0, 1.5, 2.0], dtype=np.float32)
THR = np.float32(0.67); N = 96*128

def score_logits(z, y):
    """z: (n,256) float32 logits, y: (n,) target bytes. Returns counts + winner/emit."""
    m = z.max(axis=1, keepdims=True)
    e = np.exp(z - m)
    pmax = e.max(axis=1) / e.sum(axis=1)
    win = z.argmax(axis=1)
    emit = pmax >= THR
    C = int((emit & (win == y)).sum()); W = int((emit & (win != y)).sum())
    return C, W, win, emit

def pack(C, W):
    return dict(C=C, W=W, points=C-2*W, U=(C-2*W)/N, coverage=(C+W)/N, false_rate=W/N,
                correct_rate=C/N, acc_emitted=(C/(C+W) if C+W > 0 else 0.0))

def byte_class(b):
    if 48 <= b <= 57: return "digits"
    if b in (9, 10, 13, 32): return "whitespace"
    if 65 <= b <= 90 or 97 <= b <= 122: return "ascii_letters"
    if 33 <= b <= 126: return "math_punct_ascii"
    return "other_nonascii_ctrl"

def main():
    t0 = time.time()
    ids = pilot.byte_ids()
    fixed = pilot.fixed_projection(ids)  # (256,1536) rows indexed by byte value
    adapters = {arm: load_file(str(REL/f"{arm}.safetensors")) for arm in GAINS}
    A = adapters["grad_only"]["A"]; B = adapters["grad_only"]["B_folded"]
    fold = {"A_identical": all(np.array_equal(adapters[a]["A"], A) for a in adapters),
            "B_fold_maxdiff": {}}
    for arm, g in GAINS.items():
        fold["B_fold_maxdiff"][arm] = float(np.abs(adapters[arm]["B_folded"] - B*np.array(g, dtype=np.float32)).max())
    print("fold check:", fold, flush=True)

    expected = {}
    dec = json.loads((REL/"decision.json").read_text())
    for s in STUDIES:
        for arm in GAINS:
            m = dec["studies"][s]["metrics"][arm]
            expected[(s, arm)] = m

    data = {}   # per study: y flat, L0 base logits, H = h@A.T
    repro = {}
    for s in STUDIES:
        rows = pilot.study_inputs(s)
        feats = load_file(str(REL/f"{s}.features.safetensors"))["hidden"]  # (96,128,1536)
        y = pilot.bytes_xy(rows)[1].reshape(-1)
        # exact pilot-style reproduction with each arm's own adapter file
        for arm in GAINS:
            st = adapters[arm]; C = W = 0
            for h, yy in zip(feats, y.reshape(96, 128), strict=True):
                z = pilot.logits(pilot.readout_terms(h, fixed, st["A"]), st["B_folded"])
                c, w, _, _ = score_logits(z.reshape(-1, 256), yy.reshape(-1)); C += c; W += w
            got = pack(C, W); exp = expected[(s, arm)]
            du = abs(got["U"] - exp["utility"])
            repro[f"{s}:{arm}"] = dict(C=C, W=W, U=got["U"], expected_U=exp["utility"], abs_du=du)
            require(du < 1e-12, f"reproduction mismatch {s} {arm}: {du}")
        hflat = feats.reshape(-1, 1536)
        data[s] = dict(y=y, L0=(hflat @ fixed.T).astype(np.float32), H=(hflat @ A.T).astype(np.float32))
        print(f"[{time.time()-t0:.1f}s] reproduced {s}; features {feats.shape}", flush=True)

    def logits_of(s, a, temp=1.0, base_only=False):
        d = data[s]
        if base_only:
            z = d["L0"].astype(np.float32)
        else:
            z = d["L0"] + (d["H"]*np.array(a, dtype=np.float32)) @ B.T
        if temp != 1.0:
            z = (z / np.float32(temp)).astype(np.float32)
        return z

    def eval_a(s, a, temp=1.0):
        C, W, _, _ = score_logits(logits_of(s, a, temp), data[s]["y"]); return pack(C, W)

    out = dict(fold_check=fold, reproduction=repro, studies={})

    # ---------- 1. baselines: a=0, alpha grid, temperature grid (all DIAGNOSTIC oracle on held-out) ----------
    alpha_grid = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0]
    alpha_fine = [round(0.05*i, 2) for i in range(0, 41)]
    temp_grid = [round(0.7+0.05*i, 2) for i in range(0, 27)]  # 0.70..2.00
    base_res = {s: {} for s in STUDIES}
    for s in STUDIES:
        r = base_res[s]
        r["a0_base_qwen"] = eval_a(s, [0.0]*8)
        r["grad_only_a1"] = eval_a(s, GAINS["grad_only"])
        r["rsi_coord"] = eval_a(s, GAINS["rsi_coord"])
        r["uniform_search"] = eval_a(s, GAINS["uniform_search"])
        r["alpha_grid"] = {str(a): eval_a(s, [a]*8) for a in alpha_grid}
        r["alpha_fine"] = {str(a): eval_a(s, [a]*8) for a in alpha_fine}
        r["temp_on_grad_grid"] = {str(t): eval_a(s, GAINS["grad_only"], temp=t) for t in temp_grid}
        r["temp_on_base_grid"] = {str(t): eval_a(s, [0.0]*8, temp=t) for t in temp_grid}
        r["temp_on_rsi_grid"] = {str(t): eval_a(s, GAINS["rsi_coord"], temp=t) for t in temp_grid}
        # oracle bests (diagnostic only: fitted on the same held-out study)
        def best(d, key="U"):
            k = max(d, key=lambda kk: d[kk][key]); return dict(param=float(k), **d[k])
        r["alpha_star_oracle"] = best(r["alpha_fine"])
        r["temp_star_grad_oracle"] = best(r["temp_on_grad_grid"])
        r["temp_star_base_oracle"] = best(r["temp_on_base_grid"])
        r["temp_star_rsi_oracle"] = best(r["temp_on_rsi_grid"])
        print(f"[{time.time()-t0:.1f}s] baselines {s}: a0 U={r['a0_base_qwen']['U']:.6f} "
              f"alpha*={r['alpha_star_oracle']['param']} U={r['alpha_star_oracle']['U']:.6f} "
              f"T*(grad)={r['temp_star_grad_oracle']['param']} U={r['temp_star_grad_oracle']['U']:.6f}", flush=True)
    # pooled-oracle alpha/T (best macro U across 3 studies; still oracle, diagnostic)
    def pooled(kind, grid):
        res = []
        for g in grid:
            us = [base_res[s][kind][str(g)]["U"] for s in STUDIES]
            res.append((float(np.mean(us)), g, us))
        res.sort(reverse=True); return dict(param=res[0][1], macro_U=res[0][0], per_study_U=res[0][2])
    out["pooled_oracle"] = dict(alpha_star=pooled("alpha_fine", alpha_fine),
                                temp_star_grad=pooled("temp_on_grad_grid", temp_grid),
                                temp_star_base=pooled("temp_on_base_grid", temp_grid),
                                temp_star_rsi=pooled("temp_on_rsi_grid", temp_grid))
    for s in STUDIES:
        out["studies"][s] = base_res[s]
    print("pooled oracle:", json.dumps(out["pooled_oracle"]), flush=True)
    (BASE_A/"why_peel_a"/"part1_baselines.json").write_text(json.dumps(out, indent=1))
    print(f"part1 done {time.time()-t0:.1f}s", flush=True)
    return out, data, A, B, eval_a, logits_of

if __name__ == "__main__":
    main()
