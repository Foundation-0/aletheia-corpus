"""Part 3: calibration-trajectory audit + 20-seed oracle search stability (held-out-as-calibration, diagnostic only)."""
import json, sys, time
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).parent))
from peel_a import GAINS, STUDIES, REL, BASE_A, pack, score_logits, N
import pilot_a_stage1 as pilot
from safetensors.numpy import load_file

def require(ok, why):
    if not ok:
        raise ValueError(why)

GRID = np.array([0.0, 0.5, 1.0, 1.5, 2.0], dtype=np.float32)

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
        data[s] = dict(y=y, L0=(h@fixed.T).astype(np.float32), H=(h@A.T).astype(np.float32))
    def U_of(s, a):
        d = data[s]; z = d["L0"] + (d["H"]*np.array(a, dtype=np.float32)) @ B.T
        C, W, _, _ = score_logits(z, d["y"]); return (C-2*W)/N, C, W

    # ---- trajectory audit from freeze.json (true WikiText calibration proposals) ----
    freeze = json.loads((REL/"freeze.json").read_text())
    traj = {}
    for arm in ("rsi_coord", "uniform_search"):
        props = freeze["calibration"][arm]["proposals"]
        init = freeze["calibration"][arm]["initial"]
        inc = init; acc = 0; above_init = 0; coords_changed = []
        seen = set(); dups = 0
        improving_over_incumbent = 0
        for p in props:
            key = tuple(p["proposal"])
            if key in seen: dups += 1
            seen.add(key)
            if p["utility"] > init: above_init += 1
            if p["utility"] > inc + 1e-12: improving_over_incumbent += 1
            if p["accepted"]:
                acc += 1
                coords_changed.append([i for i in range(8) if abs(p["proposal"][i] - (props[props.index(p)-1]["proposal"][i] if False else 0)) >= 0])  # placeholder overwritten below
                inc = p["utility"]
        # accepted coordinates recomputed properly
        prev = [1.0]*8; acc_coords = []
        for p in props:
            if p["accepted"]:
                acc_coords.append([i for i in range(8) if p["proposal"][i] != prev[i]])
                prev = list(p["proposal"])
        traj[arm] = dict(n_proposals=len(props), accepted=acc, above_initial=above_init,
                         improving_over_running_incumbent=improving_over_incumbent,
                         unique_proposals=int(len(seen)), duplicate_evals=int(dups),
                         accepted_changed_coords=acc_coords,
                         final=float(freeze["calibration"][arm]["final"]), initial=float(init),
                         best_proposal_U=float(max(p["utility"] for p in props)),
                         frac_uniform_random_above_init=None)
    # for uniform: fraction of random draws above initial is a clean hit-rate; for coord, draws are incumbent-relative
    print("trajectory:", json.dumps(traj, indent=1)[:2000], flush=True)

    # ---- 20-seed oracle searches: pseudo-calibration = each held-out study (DIAGNOSTIC ORACLE ONLY) ----
    seeds = list(range(1000, 1020))
    results = {}
    for cal in STUDIES:
        results[cal] = {"rsi_coord": [], "uniform_search": []}
        for seed in seeds:
            rng = np.random.Generator(np.random.PCG64(seed))
            coords = rng.integers(8, size=64); repl = rng.integers(4, size=64)
            full = rng.integers(5, size=(64, 8))
            for arm in ("rsi_coord", "uniform_search"):
                best_idx = np.array([2]*8)  # grid index of 1.0
                best_u, _, _ = U_of(cal, GRID[best_idx]); nacc = 0
                for i in range(64):
                    if arm == "rsi_coord":
                        prop = best_idx.copy(); c = int(coords[i]); r = int(repl[i])
                        prop[c] = r + (1 if r >= best_idx[c] else 0)
                    else:
                        prop = full[i].astype(int)
                    u, _, _ = U_of(cal, GRID[prop])
                    if u - best_u > 1e-12:
                        best_idx = prop.copy(); best_u = u; nacc += 1
                a_fin = [float(x) for x in GRID[best_idx]]
                per = {}
                for s in STUDIES:
                    u, C, W = U_of(s, a_fin); per[s] = dict(U=u, C=C, W=W)
                macro = float(np.mean([per[s]["U"] for s in STUDIES]))
                transfer = float(np.mean([per[s]["U"] for s in STUDIES if s != cal]))
                results[cal][arm].append(dict(seed=seed, a=a_fin, accepted=nacc, cal_U=float(best_u),
                                              per_study=per, macro_U_oracle=macro, transfer_U=transfer))
            print(f"[{time.time()-t0:.1f}s] cal={cal} seed={seed} done", flush=True)

    summ = {}
    for cal in STUDIES:
        summ[cal] = {}
        for arm in ("rsi_coord", "uniform_search"):
            rs = results[cal][arm]
            for key in ("cal_U", "macro_U_oracle", "transfer_U"):
                vals = np.array([r[key] for r in rs])
                summ[cal].setdefault(arm, {})[key] = dict(mean=float(vals.mean()), sd=float(vals.std(ddof=1)),
                    min=float(vals.min()), max=float(vals.max()), median=float(np.median(vals)))
            summ[cal][arm]["accepted_mean"] = float(np.mean([r["accepted"] for r in rs]))
            summ[cal][arm]["final_a_mode"] = {}
            # per-coordinate value counts
            for k in range(8):
                vc = {}
                for r in rs: vc[str(r["a"][k])] = vc.get(str(r["a"][k]), 0) + 1
                summ[cal][arm]["final_a_mode"][str(k)] = vc
        # paired seed-wise differences
        for key in ("cal_U", "macro_U_oracle", "transfer_U"):
            d = np.array([results[cal]["rsi_coord"][i][key] - results[cal]["uniform_search"][i][key] for i in range(20)])
            summ[cal][f"paired_rsi_minus_uniform_{key}"] = dict(mean=float(d.mean()), sd=float(d.std(ddof=1)),
                frac_positive=float((d > 0).mean()), min=float(d.min()), max=float(d.max()))
    out = dict(trajectory=trajectory_audit(traj), multiseed_oracle=dict(by_cal=results, summary=summ,
             note="DIAGNOSTIC ORACLE: search fitted on a held-out study itself; transfer_U excludes that study. "
                  "No WikiText calibration features exist on disk, so true calibration replay is impossible without the GPU backbone."))
    (BASE_A/"why_peel_a"/"part3_multiseed.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(summ, indent=1)[:4000])
    print(f"part3 done {time.time()-t0:.1f}s")

def trajectory_audit(traj):
    t = dict(traj)
    # true calibration coordinates changed came from walk; keep as computed
    return t

if __name__ == "__main__":
    main()
