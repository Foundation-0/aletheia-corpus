"""CPU-only forensic trajectory & bare-operator decomposition for Blueprint D v1.0.

Strictly read-only on frozen artifacts; writes computed results only to $TMPDIR.
"""
import hashlib
import json
import math
import os
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_d")
EXPORT = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l")
FREEZE = json.loads((EXPORT / "freeze.json").read_bytes())
CFG = json.loads((ROOT / "stage1_d.json").read_bytes())
GRID = CFG["search"]["gain_grid"]
ONE = GRID.index(1.0)
INTERIOR = CFG["model"]["interior_layers"]
SEEDS = CFG["search"]["seeds"]
DET_MASK = [11, 12, 13, 14, 15, 16]
L2_MASK = [12, 13, 14, 15, 16, 17]
TRACE = FREEZE["trace"]
MODELS = FREEZE["models"]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def kept_layers(mask):
    return [i for i in range(28) if i not in mask]


def gains_to_ab(gains, mask):
    layers = kept_layers(mask)
    assert len(gains) == 2 * len(layers)
    return {layer: (GRID[gains[2 * i]], GRID[gains[2 * i + 1]]) for i, layer in enumerate(layers)}


def by_arm_phase(arm, phase):
    return [e for e in TRACE if e["arm"] == arm and e["phase"] == phase]


def hamming_to(a, b):
    # minimum single-drop/insert swaps = 6 - |intersection|
    return len(a) - len(set(a) & set(b))


def stats(vals):
    n = len(vals)
    return dict(n=n, mean=sum(vals) / n if n else None,
                min=min(vals) if n else None, max=max(vals) if n else None)


result = {}
result["artifact_shas"] = {
    str(p): sha(p) for p in [
        ROOT / "ASTRA_LPI420_STAGE1_D_REPORT.md", ROOT / "pilot_d_stage1.py",
        ROOT / "stage1_d.json", ROOT / "partitions_d.json.gz",
        EXPORT / "freeze.json", EXPORT / "evidence.json", EXPORT / "decision.json",
        EXPORT / "calibration_components.json", EXPORT / "model_rsi_det_22l" / "model.safetensors",
    ]
}

print("=== BUDGETS ===")
budgets = dict(
    greedy_22l=dict(mask=141, gain=0, total=141, note="26+25+24+23+22+21 = 141 single-drop evaluations"),
    rsi_det_22l=dict(mask=64, gain=88, total=152, note="64 deterministic neighbour swaps + 88 gain proposals (44 coords x 2)"),
    rsi_full_22l_per_seed=dict(mask=48, gain=48, total=96, note="random single swap + random single gain coordinate edit"),
    uniform_22l_per_seed=dict(mask=48, gain=48, total=96, note="fresh random whole mask + whole 44-coord gain vector"),
    totals=dict(proposals=FREEZE["proposals"], score_calls=FREEZE["total_score_calls"], extra_baselines=7),
)
result["budgets"] = budgets
print(json.dumps(budgets, indent=1))

# ---- Task 1: per-seed trajectories ----
seed_rows = []
for seed in SEEDS:
    name = f"rsi_full_22l_{seed}"
    init_mask, init_gains = FREEZE["initial_states"][str(seed)]
    init_loss = next(e["loss"] for e in TRACE if e["arm"] == f"paired_{seed}" and e["phase"] == "paired_start")
    mask_trace = by_arm_phase(name, "mask")
    gain_trace = by_arm_phase(name, "gain")
    assert len(mask_trace) == 48 and len(gain_trace) == 48
    acc_mask = [(i + 1, e) for i, e in enumerate(mask_trace) if e["accepted"]]
    acc_gain = [(i + 1, e) for i, e in enumerate(gain_trace) if e["accepted"]]
    # Reconstruct final mask from accepted mask proposals (last proposal may be rejected)
    cur_mask = list(init_mask)
    for entry in mask_trace:
        if entry["accepted"]:
            cur_mask = list(entry["mask"])
    final_mask = MODELS[name][0]
    assert final_mask == cur_mask, "reconstructed final mask != stored final mask"
    # Reconstruct per-step incumbent gain vector to determine proposal direction
    incumbent = list(mask_trace[-1]["gains"])
    probe_up, probe_down, accepted_up, accepted_down = set(), set(), set(), set()
    distinct_probed = set()
    for step, entry in enumerate(gain_trace, 1):
        coord = next(c for c in range(44) if entry["gains"][c] != incumbent[c])
        old_idx, new_idx = incumbent[coord], entry["gains"][coord]
        direction = "up" if GRID[new_idx] > GRID[old_idx] else "down"
        distinct_probed.add(coord)
        (probe_up if direction == "up" else probe_down).add(coord)
        if entry["accepted"]:
            (accepted_up if direction == "up" else accepted_down).add(coord)
            incumbent = list(entry["gains"])
    assert MODELS[name][1] == incumbent, "reconstructed incumbent != final model gains"
    unprobed = sorted(set(range(44)) - distinct_probed)
    both_dirs = sorted(probe_up & probe_down)
    both_accepted = sorted(accepted_up & accepted_down)
    incumbent_mask_loss = init_loss
    for entry in mask_trace:
        if entry["accepted"]:
            incumbent_mask_loss = entry["loss"]
    assert abs(incumbent_mask_loss - FREEZE["calibration_losses"][f"rsi_mask_22l_{seed}"]) < 1e-12
    row = dict(
        seed=seed,
        initial_mask=init_mask, initial_L_cal=init_loss,
        final_mask=final_mask, final_L_cal=FREEZE["calibration_losses"][name],
        mask_phase_final_L_cal=incumbent_mask_loss,
        accepted_mask=len(acc_mask), last_accepted_mask_step=acc_mask[-1][0] if acc_mask else None,
        accepted_gain=len(acc_gain), last_accepted_gain_step=acc_gain[-1][0] if acc_gain else None,
        final_gain_loss_improvement=FREEZE["calibration_losses"][name] - incumbent_mask_loss,
        last10_mask_proposal_delta=(mask_trace[-1]["loss"] - mask_trace[-10]["loss"]),
        last10_gain_gain=(gain_trace[-1]["loss"] - gain_trace[-10]["loss"]),
        hamming_to_det=hamming_to(final_mask, DET_MASK),
        hamming_to_l2=hamming_to(final_mask, L2_MASK),
        distinct_gain_coords_probed=len(distinct_probed),
        unprobed_gain_coords_count=len(unprobed), unprobed_gain_coords=unprobed,
        probed_both_directions_count=len(both_dirs), probed_both_directions=both_dirs,
        accepted_both_directions_count=len(both_accepted),
        accepted_up_count=len(accepted_up), accepted_down_count=len(accepted_down),
        accepted_up_coords=sorted(accepted_up), accepted_down_coords=sorted(accepted_down),
    )
    seed_rows.append(row)
    print(f"\nseed {seed}: init {init_mask} L={init_loss:.6f} -> final {final_mask} L={row['final_L_cal']:.6f}")
    print(f"  mask: {row['accepted_mask']}/48 accepted, last accepted step {row['last_accepted_mask_step']}/48, "
          f"last10 proposal delta {row['last10_mask_proposal_delta']:+.6f}")
    print(f"  gain: {row['accepted_gain']}/48 accepted, last accepted step {row['last_accepted_gain_step']}/48, "
          f"last10 delta {row['last10_gain_gain']:+.6f}")
    print(f"  Hamming to det[11..16]={row['hamming_to_det']}, to L2[12..17]={row['hamming_to_l2']}")
    print(f"  gain probes: {row['distinct_gain_coords_probed']}/44 distinct, "
          f"{row['unprobed_gain_coords_count']} never probed, {row['probed_both_directions_count']} both directions, "
          f"{row['accepted_both_directions_count']} accepted both directions")
    print(f"  accepted up={row['accepted_up_count']} {row['accepted_up_coords']}, "
          f"down={row['accepted_down_count']} {row['accepted_down_coords']}")
result["seed_trajectories"] = seed_rows

# ---- Task 1: deterministic det trajectory ----
det_mask_trace = by_arm_phase("rsi_mask_det_22l", "mask")
det_gain_trace = by_arm_phase("rsi_det_22l", "gain")
assert len(det_mask_trace) == 64 and len(det_gain_trace) == 88
acc_det_mask = [(i + 1, e) for i, e in enumerate(det_mask_trace) if e["accepted"]]
acc_det_gain = [(i + 1, e) for i, e in enumerate(det_gain_trace) if e["accepted"]]
det_gain_proposals = []
incumbent = list(det_gain_trace[0]["gains"])
# det gain starts from det_mask final gains (identity)
incumbent = list(det_mask_trace[-1]["gains"])
for step, entry in enumerate(det_gain_trace, 1):
    coord = next(c for c in range(44) if entry["gains"][c] != incumbent[c])
    old_idx, new_idx = incumbent[coord], entry["gains"][coord]
    det_gain_proposals.append(dict(step=step, coord=coord, from_idx=old_idx, to_idx=new_idx,
                                   from_val=GRID[old_idx], to_val=GRID[new_idx],
                                   direction="up" if new_idx > old_idx else "down",
                                   accepted=entry["accepted"], loss=entry["loss"]))
    if entry["accepted"]:
        incumbent = list(entry["gains"])
proposal_pairs = [(p["coord"], p["from_val"], p["to_val"]) for p in det_gain_proposals]
# Exact spec: for coord in 0..43, anchor = incumbent[coord] at entry (1.0),
# propose (anchor-1 = 0.9) then (anchor+1 = 1.1); if first was accepted, the
# second proposal edits the 0.9 incumbent to 1.1.
expected_pairs = []
for c in range(44):
    first = (c, 1.0, 0.9)
    expected_pairs.append(first)
    accepted_first = any(p["coord"] == c and p["from_val"] == 1.0 and p["to_val"] == 0.9 and p["accepted"]
                         for p in det_gain_proposals)
    expected_pairs.append((c, 0.9 if accepted_first else 1.0, 1.1))
exact_sweep = Counter(proposal_pairs) == Counter(expected_pairs)
det_summary = dict(
    accepted_mask=len(acc_det_mask), mask_total=64,
    last_accepted_mask_step=acc_det_mask[-1][0],
    mask_steps_1_to_10=[(i+1, round(e["loss"], 6), e["accepted"]) for i, e in enumerate(det_mask_trace[:10])],
    mask_incumbent_loss_at_64=FREEZE["calibration_losses"]["rsi_mask_det_22l"],
    mask_last10_delta=det_mask_trace[-1]["loss"] - det_mask_trace[-10]["loss"],
    accepted_gain=len(acc_det_gain), gain_total=88,
    last_accepted_gain_step=acc_det_gain[-1][0],
    gain_values_proposed=sorted({p["to_val"] for p in det_gain_proposals}),
    gain_values_from=sorted({p["from_val"] for p in det_gain_proposals}),
    proposals_from_0_9=sum(1 for p in det_gain_proposals if p["from_val"] == 0.9),
    exact_single_pm01_sweep_from_entry_anchor=exact_sweep,
    coords_tested_0_8=sum(1 for p in det_gain_proposals if p["to_val"] == 0.8),
    coords_tested_1_2=sum(1 for p in det_gain_proposals if p["to_val"] == 1.2),
    coords_tested_both_directions=len({p["coord"] for p in det_gain_proposals if p["accepted"]}),
    gain_accepted_up=sum(1 for p in det_gain_proposals if p["accepted"] and p["direction"] == "up"),
    gain_accepted_down=sum(1 for p in det_gain_proposals if p["accepted"] and p["direction"] == "down"),
    final_gains=MODELS["rsi_det_22l"][1],
)
result["det_trajectory"] = det_summary
print("\n=== rsi_det_22l ===")
print(json.dumps(det_summary, indent=1))

# greedy eval counts per depth
greedy_trace = by_arm_phase("greedy_22l", "greedy")
greedy_depths = Counter(len(e["mask"]) for e in greedy_trace)
result["greedy_depth_eval_counts"] = dict(sorted(greedy_depths.items()))
print("greedy depth eval counts:", dict(sorted(greedy_depths.items())))

# ---- Task 2: bare-operator decomposition ----
def displace_stats(ab, mask):
    lo, hi = min(mask), max(mask)
    buckets = defaultdict(list)
    for layer, (a, b) in ab.items():
        if layer < lo - 2:
            bucket = "early_before_cut"
        elif lo - 2 <= layer <= lo - 1:
            bucket = "preseam_minS-2_to_minS-1"
        elif lo < layer < hi:
            bucket = "interior_between_drops"
        elif hi + 1 <= layer <= hi + 2:
            bucket = "postseam_maxS+1_to_maxS+2"
        elif layer > hi + 2:
            bucket = "late_after_seam"
        else:
            bucket = "other"
        buckets[bucket].append((a, b))
    return {k: dict(n=len(v), mean_alpha=sum(x for x, _ in v) / len(v),
                    mean_beta=sum(y for _, y in v) / len(v),
                    alpha_gt1=sum(1 for x, _ in v if x > 1), alpha_lt1=sum(1 for x, _ in v if x < 1),
                    beta_gt1=sum(1 for _, y in v if y > 1), beta_lt1=sum(1 for _, y in v if y < 1),
                    layers=sorted(next(l for l, (a, b) in ab.items() if (a, b) == (x, y)) for x, y in v))
            for k, v in sorted(buckets.items())}

op_rows = []
for name in ["rsi_det_22l"] + [f"rsi_full_22l_{s}" for s in SEEDS]:
    mask = MODELS[name][0]
    ab = gains_to_ab(MODELS[name][1], mask)
    alphas = [a for a, _ in ab.values()]
    betas = [b for _, b in ab.values()]
    row = dict(
        arm=name, mask=mask,
        mean_alpha=sum(alphas) / len(alphas), mean_beta=sum(betas) / len(betas),
        alpha_gt1=sum(1 for a in alphas if a > 1), alpha_lt1=sum(1 for a in alphas if a < 1),
        alpha_eq1=sum(1 for a in alphas if a == 1),
        beta_gt1=sum(1 for b in betas if b > 1), beta_lt1=sum(1 for b in betas if b < 1),
        beta_eq1=sum(1 for b in betas if b == 1),
        asymmetry_alpha_boost=(sum(1 for a in alphas if a > 1) > sum(1 for a in alphas if a < 1)),
        asymmetry_beta_damp=(sum(1 for b in betas if b < 1) > sum(1 for b in betas if b > 1)),
        spatial=displace_stats(ab, mask),
        ab={str(l): v for l, v in sorted(ab.items())},
    )
    op_rows.append(row)
    print(f"\n=== OPERATOR {name} mask={mask} ===")
    print(f"  mean alpha={row['mean_alpha']:.6f} (gt1 {row['alpha_gt1']}, lt1 {row['alpha_lt1']}, eq1 {row['alpha_eq1']})")
    print(f"  mean beta ={row['mean_beta']:.6f} (gt1 {row['beta_gt1']}, lt1 {row['beta_lt1']}, eq1 {row['beta_eq1']})")
    print(f"  alpha-boost={row['asymmetry_alpha_boost']} beta-damp={row['asymmetry_beta_damp']}")
    for k, v in row["spatial"].items():
        print(f"    {k}: n={v['n']} mean_a={v['mean_alpha']:.4f} mean_b={v['mean_beta']:.4f} "
              f"a>1:{v['alpha_gt1']} a<1:{v['alpha_lt1']} b>1:{v['beta_gt1']} b<1:{v['beta_lt1']}")
    print("    nonzero:", {l: v for l, v in sorted(ab.items()) if v != (1.0, 1.0)})
result["operator_decomposition"] = op_rows

# Aggregate asymmetry across 5 seeds
seed_alpha_gt = sum(r["alpha_gt1"] for r in op_rows[1:])
seed_alpha_lt = sum(r["alpha_lt1"] for r in op_rows[1:])
seed_beta_gt = sum(r["beta_gt1"] for r in op_rows[1:])
seed_beta_lt = sum(r["beta_lt1"] for r in op_rows[1:])
result["seed_aggregate"] = dict(alphas_gt1=seed_alpha_gt, alphas_lt1=seed_alpha_lt,
                                betas_gt1=seed_beta_gt, betas_lt1=seed_beta_lt,
                                seed_asymmetry_reproduced=sum(1 for r in op_rows[1:]
                                                              if r["asymmetry_alpha_boost"] and r["asymmetry_beta_damp"]))
print("\nSEED AGGREGATE:", result["seed_aggregate"])

out = Path(os.environ.get("TMPDIR", "/tmp")) / "why_peel_cpu_results.json"
out.write_text(json.dumps(result, indent=1))
print("\nWROTE", out)
