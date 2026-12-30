"""Part 2: anatomy, leave-one-out, swap path, byte-class decomp, temp/threshold-matched contrasts."""
import json, sys, time
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).parent))
from peel_a import GAINS, STUDIES, REL, BASE_A, byte_class, pack, score_logits, THR, N
import pilot_a_stage1 as pilot
from safetensors.numpy import load_file

def require(ok, why):
    if not ok:
        raise ValueError(why)

def byte_repr(b):
    if b == 32: return "SP"
    if b == 10: return "LF"
    if b == 9: return "TAB"
    if 33 <= b <= 126: return repr(chr(b))
    return f"0x{b:02x}"

def main():
    t0 = time.time()
    fixed = pilot.fixed_projection(pilot.byte_ids())
    A = load_file(str(REL/"grad_only.safetensors"))["A"]
    B = load_file(str(REL/"grad_only.safetensors"))["B_folded"]
    data = {}
    for s in STUDIES:
        rows = pilot.study_inputs(s)
        feats = load_file(str(REL/f"{s}.features.safetensors"))["hidden"]
        y = pilot.bytes_xy(rows)[1].reshape(-1)
        h = feats.reshape(-1, 1536)
        data[s] = dict(y=y, L0=(h@fixed.T).astype(np.float32), H=(h@A.T).astype(np.float32),
                       feats=feats)
    def logits_of(s, a):
        d = data[s]; return d["L0"] + (d["H"]*np.array(a, dtype=np.float32)) @ B.T
    def U_of(s, a):
        C, W, _, _ = score_logits(logits_of(s, a), data[s]["y"]); return pack(C, W)

    out = {}
    # ---- coordinate anatomy ----
    anat = []
    for k in range(8):
        col = B[:, k]; row = A[k, :]
        top_pos = np.argsort(-col)[:8]; top_neg = np.argsort(col)[:8]
        # mean activation magnitude on held-out features (diagnostic scale)
        act = {s: float(np.abs(data[s]["H"][:, k]).mean()) for s in STUDIES}
        anat.append(dict(k=k, norm_B=float(np.linalg.norm(col)), norm_A=float(np.linalg.norm(row)),
                         prod_norm=float(np.linalg.norm(col)*np.linalg.norm(row)),
                         mean_abs_Ah=act,
                         top_pos=[(int(b), byte_repr(int(b)), float(col[b])) for b in top_pos],
                         top_neg=[(int(b), byte_repr(int(b)), float(col[b])) for b in top_neg],
                         a_rsi=GAINS["rsi_coord"][k], a_uniform=GAINS["uniform_search"][k]))
    out["anatomy_gradB_A"] = anat

    # ---- leave-one-out / zeroing from rsi and from grad; single-coordinate rsi values from grad ----
    loo = {}
    for s in STUDIES:
        dloo = {}
        rsi = U_of(s, GAINS["rsi_coord"]); grad = U_of(s, GAINS["grad_only"])
        for k in range(8):
            a = list(GAINS["rsi_coord"]); a[k] = 0.0
            zr = U_of(s, a)
            a2 = [1.0]*8; a2[k] = 0.0
            zg = U_of(s, a2)
            a3 = [1.0]*8; a3[k] = GAINS["rsi_coord"][k]
            sg = U_of(s, a3)
            # also: from-grad zeroing k=3 context note, and rsi-context a3 variants
            dloo[str(k)] = dict(U_rsi_minus_zero_k=int(rsi["points"]-zr["points"]),
                                U_grad_minus_zero_k=int(grad["points"]-zg["points"]),
                                U_grad_plus_rsi_value_k_minus_grad=int(sg["points"]-grad["points"]),
                                zero_from_rsi=pack(zr["C"], zr["W"]), zero_from_grad=pack(zg["C"], zg["W"]))
        loo[s] = dloo
    out["leave_one_out_points"] = loo

    # a3-focused context sweep (held-out analogue of calibration step 16)
    a3sweep = {}
    for s in STUDIES:
        ctx_before = [1.0, 1.0, 1.0, 1.0, 0.0, 1.0, 1.5, 1.0]  # rsi incumbent just before step 16
        vals = {}
        for v in [0.0, 0.5, 1.0, 1.5, 2.0]:
            a = list(ctx_before); a[3] = v; vals[str(v)] = U_of(s, a)
        a3sweep[s] = dict(context=ctx_before, by_a3=vals,
                          points_a3_1_to_0=int(vals["1.0"]["points"]-vals["0.0"]["points"]))
    out["a3_context_sweep_heldout"] = a3sweep

    # ---- sequential swap path rsi -> uniform over differing coords, and reverse ----
    swap = {}
    cur = list(GAINS["rsi_coord"]); path = [dict(step="rsi_start", a=list(cur))]
    for s in STUDIES:
        pass
    seqs = {}
    for s in STUDIES:
        steps = []
        cur = list(GAINS["rsi_coord"]); prev = U_of(s, cur); steps.append(dict(coord=None, a=list(cur), **prev))
        for k in [0, 2, 4, 5]:
            cur = list(cur); cur[k] = GAINS["uniform_search"][k]; u = U_of(s, cur)
            steps.append(dict(coord=k, a=list(cur), delta_points_vs_prev=int(u["points"]-prev["points"]), **u)); prev = u
        # reverse: uniform -> rsi one coord at a time (same order)
        steps_r = []; cur = list(GAINS["uniform_search"]); prev = U_of(s, cur)
        steps_r.append(dict(coord=None, a=list(cur), **prev))
        for k in [0, 2, 4, 5]:
            cur = list(cur); cur[k] = GAINS["rsi_coord"][k]; u = U_of(s, cur)
            steps_r.append(dict(coord=k, a=list(cur), delta_points_vs_prev=int(u["points"]-prev["points"]), **u)); prev = u
        seqs[s] = dict(rsi_to_uniform=steps, uniform_to_rsi=steps_r)
    out["swap_paths"] = seqs

    # ---- argmax quality + threshold sweep + temp-matched rsi vs uniform ----
    arms_extra = {}
    for s in STUDIES:
        y = data[s]["y"]; rec = {}
        for arm, a in [("base_a0", [0.0]*8), ("grad_only", GAINS["grad_only"]),
                       ("rsi_coord", GAINS["rsi_coord"]), ("uniform_search", GAINS["uniform_search"])]:
            z = logits_of(s, a)
            m = z.max(axis=1, keepdims=True); e = np.exp(z-m); pmax = e.max(axis=1)/e.sum(axis=1)
            win = z.argmax(axis=1)
            thr_sweep = {}
            for thr in [0.5, 0.6, 0.67, 0.75, 0.8, 0.85, 0.9, 0.95, 0.99]:
                em = pmax >= np.float32(thr)
                C = int((em & (win == y)).sum()); W = int((em & (win != y)).sum())
                thr_sweep[str(thr)] = pack(C, W)
            best_thr = max(thr_sweep, key=lambda kk: thr_sweep[kk]["U"])
            temp_at = {}
            for T in [1.0, 1.25, 1.5, 1.6, 1.75, 2.0]:
                zt = (z/np.float32(T)).astype(np.float32)
                C, W, _, _ = score_logits(zt, y); temp_at[str(T)] = pack(C, W)
            rec[arm] = dict(argmax_acc=float((win == y).mean()), thr_sweep=thr_sweep,
                            best_thr_oracle=dict(thr=float(best_thr), **thr_sweep[best_thr]),
                            temp_at=temp_at, pmax_mean=float(pmax.mean()))
        arms_extra[s] = rec
    out["argmax_and_thresholds"] = arms_extra

    # ---- byte-class decomposition: per-position points diff rsi-uniform, rsi-grad, rsi-base ----
    def points_vec(s, a):
        C, W, win, emit = score_logits(logits_of(s, a), data[s]["y"])
        y = data[s]["y"]
        pts = np.where(emit & (win == y), 1, np.where(emit & (win != y), -2, 0)).astype(np.int64)
        return pts, win, emit
    decomp = {}
    for s in STUDIES:
        y = data[s]["y"]
        pr, wr, er = points_vec(s, GAINS["rsi_coord"])
        pu, wu, eu = points_vec(s, GAINS["uniform_search"])
        pg, wg, eg = points_vec(s, GAINS["grad_only"])
        pb, wb, eb = points_vec(s, [0.0]*8)
        classes = np.array([byte_class(int(b)) for b in y])
        dd = {}
        for cname in sorted(set(classes.tolist())):
            m = classes == cname
            dd[cname] = dict(n=int(m.sum()),
                             d_points_rsi_minus_uniform=int((pr-pu)[m].sum()),
                             d_points_rsi_minus_grad=int((pr-pg)[m].sum()),
                             d_points_rsi_minus_base=int((pr-pb)[m].sum()),
                             dC_rsi_uniform=int((((er)&(wr==y)).astype(int)-((eu)&(wu==y)).astype(int))[m].sum()),
                             dW_rsi_uniform=int((((er)&(wr!=y)).astype(int)-((eu)&(wu!=y)).astype(int))[m].sum()))
        # transition table rsi vs uniform
        tr = {}
        for lab, m in [("both_emit_same", er & eu & (wr == wu)), ("both_emit_diff", er & eu & (wr != wu)),
                       ("rsi_only", er & ~eu), ("uniform_only", eu & ~er), ("both_abstain", ~er & ~eu)]:
            tr[lab] = dict(n=int(m.sum()), d_points=int((pr-pu)[m].sum()) if m.sum() else 0)
        # winner-change positions where both emit: by class
        both = er & eu
        wc = {}
        for cname in sorted(set(classes.tolist())):
            m = both & (classes == cname)
            wc[cname] = dict(n=int(m.sum()), d_points=int((pr-pu)[m].sum()) if m.sum() else 0,
                             winner_differs=int((wr[m] != wu[m]).sum()) if m.sum() else 0)
        decomp[s] = dict(by_target_class=dd, transitions=tr, both_emit_by_class=wc)
    out["byte_class_decomp"] = decomp

    (BASE_A/"why_peel_a"/"part2_anatomy.json").write_text(json.dumps(out, indent=1))
    print(json.dumps({s: {k: v["points"] for k, v in loo[s].items() if False} for s in STUDIES}))
    for s in STUDIES:
        print(s, "LOO_from_rsi(points lost if zeroed k0..7):", [loo[s][str(k)]["U_rsi_minus_zero_k"] for k in range(8)])
        print(s, "LOO_from_grad(points gained if zeroed k0..7):", [-loo[s][str(k)]["U_grad_minus_zero_k"] for k in range(8)])
        print(s, "swap rsi->uniform deltas:", [st.get("delta_points_vs_prev") for st in seqs[s]["rsi_to_uniform"][1:]])
        print(s, "a3 sweep points by value:", {k: v["points"] for k, v in a3sweep[s]["by_a3"].items()})
    print(f"part2 done {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
