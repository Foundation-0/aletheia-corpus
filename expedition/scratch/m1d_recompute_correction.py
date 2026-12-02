#!/usr/bin/env python3
"""M1d Law-3 correction: recompute promoted test metrics from the FROZEN eval
fixture (standardized torch FP32 scores, SHA-pinned) without retraining.

Root causes being corrected (evidence in scratch/M1D_VERIFY_WIRE_qwen.log):
  RC-1: train_homing_cx.horizon_table fed RAW arr["test"]["X"] to neural
        models that expect train-standardized input -> verdict B2_gru /
        CX_homing test_table rows + per_seed neural tables + kg2 INVALID.
  RC-2: parity_reference int8 columns were exported with the pre-CLIP_Z
        stdlib path (bit-exact repro of no-clip forward on 5/50 t20 rows);
        fp32 columns remain valid ground truth.

Frozen artifacts are NOT modified. Output: STAGE_M1_CORRECTION.json (track).
Pure stdlib; run: python3 -I -S -B scratch/m1d_recompute_correction.py
"""
from __future__ import annotations

import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.join(os.path.dirname(HERE), "track-s254-aletheia-micromodels", "m1_homing_cx")
sys.path.insert(0, TRACK)

import homing_core as hc  # noqa: E402
import homing_infer as hi  # noqa: E402


def sha256_file(path: str) -> str:
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def eval_scores(p: list, y: list, thr: float) -> dict:
    pred = [1 if s >= thr else 0 for s in p]
    tp = sum(1 for a, b in zip(pred, y) if a == 1 and b == 1)
    fp = sum(1 for a, b in zip(pred, y) if a == 1 and b == 0)
    fn = sum(1 for a, b in zip(pred, y) if a == 0 and b == 1)
    prec = tp / (tp + fp) if (tp + fp) else 0.0
    rec = tp / (tp + fn) if (tp + fn) else 0.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) else 0.0
    return {"auroc": hc.auroc(p, y), "pr_auc": hc.average_precision(p, y),
            "f1": f1, "brier": hc.brier(p, y), "thr": thr,
            "precision": prec, "recall": rec}


def main() -> None:
    mdir = hi.model_dir()
    fixture_path = os.path.join(mdir, "eval_fixture.json")
    verdict_path = os.path.join(TRACK, "STAGE_M1_VERDICT.json")
    parity_path = os.path.join(mdir, "parity_reference.json")
    with open(fixture_path, encoding="utf-8") as fh:
        f = json.load(fh)
    with open(verdict_path, encoding="utf-8") as fh:
        v = json.load(fh)
    with open(parity_path, encoding="utf-8") as fh:
        par = json.load(fh)

    y, ys = f["y"], f["y_stall"]
    corrected_table = {}
    for k in hc.HORIZONS:
        thr = f["val_thr"][str(k)]
        corrected_table[f"t{k}"] = eval_scores(f["scores"][str(k)]["p"], y, thr)

    # Cross-check 1: fixture val_thr == verdict B2_gru thresholds (valid path)
    thr_match = all(abs(f["val_thr"][str(k)] - v["test_table"]["B2_gru"][f"t{k}"]["thr"]) < 1e-12
                    for k in hc.HORIZONS)

    # Cross-check 2: stall slice recomputed from fixture == verdict (valid path)
    p8, p20 = f["scores"]["8"]["p"], f["scores"]["20"]["p"]
    idx = [i for i, s in enumerate(ys) if s == 1]
    thr8, thr20 = f["val_thr"]["8"], f["val_thr"]["20"]
    stall = {
        "n": len(idx),
        "recall_t8": sum(1 for i in idx if p8[i] >= thr8) / len(idx),
        "recall_t20": sum(1 for i in idx if p20[i] >= thr20) / len(idx),
        "mean_p_t8": sum(p8[i] for i in idx) / len(idx),
        "mean_p_t20": sum(p20[i] for i in idx) / len(idx),
        "stall_vs_rest_auroc_t20": hc.auroc(p20, ys),
    }
    vs = v["test_table"]["B2_gru"]["stall_slice"]
    stall_match = all(abs(stall[k] - vs[k]) < 1e-9 for k in stall)

    # Cross-check 3: state distribution from fixture == verdict (valid path)
    cal = v["calibration"]
    s20 = f["scores"]["20"]["score"]
    states = []
    for p, s in zip(p20, s20):
        if cal["p_lo"] <= p <= cal["p_hi"]:
            states.append("UNCERTAIN")
        elif s >= cal["s_hi"]:
            states.append("CONVERGING")
        elif s <= cal["s_lo"]:
            states.append("DRIFTING")
        else:
            states.append("ORBITING")
    dist = {}
    for st, oc in zip(states, f["outcome"]):
        d = dist.setdefault(st, {"n": 0, "ok": 0})
        d["n"] += 1
        d["ok"] += 1 if oc == "OK" else 0
    state_match = True
    for st, d in dist.items():
        ref = v["test_state_distribution"][st]
        if d["n"] != ref["n"] or abs(d["ok"] / d["n"] - ref["ok_rate"]) > 5e-5:
            state_match = False

    # Corrected KG-2 (nulls in verdict kg2 are valid: raw-feature threshold
    # null + shuffled-label null on standardized Xs; both reproduce exactly)
    null4 = v["kg2"]["null_auroc_t4"]
    null8 = v["kg2"]["null_auroc_t8"]
    lift4 = corrected_table["t4"]["auroc"] - null4
    lift8 = corrected_table["t8"]["auroc"] - null8
    kg2_corrected = {"PASS": bool(lift4 >= 0.05 and lift8 >= 0.05),
                     "early_lift_t4": lift4, "early_lift_t8": lift8,
                     "null_auroc_t4": null4, "null_auroc_t8": null8,
                     "promoted_auroc_t4": corrected_table["t4"]["auroc"],
                     "promoted_auroc_t8": corrected_table["t8"]["auroc"]}

    # Live deployed-path parity vs FROZEN fp32 torch ground truth
    model, sha = hi.load_model(mdir)
    ep = es = 0.0
    noclip_match = 0
    for row in par["rows"]:
        lp8, ls8 = hi.forward(model, row["features"], 8)
        lp20, ls20 = hi.forward(model, row["features"], 20)
        ep = max(ep, abs(lp8 - row["fp32_p8"]), abs(lp20 - row["fp32_p20"]))
        es = max(es, abs(ls8 - row["fp32_score8"]), abs(ls20 - row["fp32_score20"]))
    parity_live = {"max_abs_err_p": ep, "max_abs_err_score": es,
                   "p_gate_0.02_met": bool(ep <= 0.02),
                   "score_gate_0.02_met": bool(es <= 0.02),
                   "note": "score = 1 - 2*p exactly in both paths; score err = 2x p err"}

    correction = {
        "schema_version": "m1-homing-cx-stage-m1d-correction-v1",
        "stage": "M1d",
        "experiment": "EXP-Q122",
        "track": "S254",
        "model": "aletheia-homing-cx",
        "method": "pure-stdlib metric recomputation from frozen SHA-pinned eval_fixture.json; NO retraining; frozen verdict/parity/fixture preserved byte-exact",
        "root_causes": {
            "RC-1": "horizon_table fed raw (unstandardized) test features to neural predict() -> verdict test_table.B2_gru, test_table.CX_homing, per_seed[*].test_table (neural), kg2 INVALID (~chance AUROC)",
            "RC-2": "parity_reference.json int8 columns exported with pre-CLIP_Z _standardize (bit-exact no-clip reproduction on 5/50 t20 rows); fp32 columns valid; deployed clipped path is authoritative",
        },
        "invalid_verdict_fields": ["test_table.B2_gru.t*", "test_table.CX_homing.t*",
                                    "per_seed[*].test_table (gru/cx)", "kg2"],
        "valid_verdict_fields": ["kg1", "kg3 (latency measurement of deployed path)", "kg4",
                                  "test_table.B0_heur", "test_table.B1_logreg",
                                  "stall_slice (all models)", "calibration",
                                  "test_state_distribution", "val_state_distribution",
                                  "shuffled_null", "promoted (val-based)", "model_manifest"],
        "cross_checks": {"val_thr_match": thr_match, "stall_slice_reproduced": stall_match,
                          "state_distribution_reproduced": state_match},
        "corrected_test_table_B2_gru_seed2026": corrected_table,
        "corrected_stall_slice": stall,
        "kg2_corrected": kg2_corrected,
        "kg3_unchanged": {"PASS": v["kg3"]["PASS"], "p50_ms": v["kg3"]["p50_ms"],
                           "p95_ms": v["kg3"]["p95_ms"], "p99_ms": v["kg3"]["p99_ms"],
                           "gate": "p95 < 2.0 ms and p99 <= 2.0 ms stdlib",
                           "note": "genuine FAIL: promoted GRU ~4.3x over latency cap; size+parity sub-gates met"},
        "cx_homing_corrected_table": "UNRECOMPUTABLE without torch re-export (no CX scores in frozen fixture); original rows INVALID per RC-1",
        "parity_live_deployed_vs_frozen_fp32": parity_live,
        "sha256": {
            "STAGE_M1_VERDICT.json": sha256_file(verdict_path),
            "eval_fixture.json": sha256_file(fixture_path),
            "parity_reference.json": sha256_file(parity_path),
            "homing_cx_int8.json": sha256_file(os.path.join(mdir, "homing_cx_int8.json")),
            "homing_infer.py": sha256_file(os.path.join(TRACK, "homing_infer.py")),
            "homing_core.py": sha256_file(os.path.join(TRACK, "homing_core.py")),
        },
        "advisory_only": True,
        "tier0_veto": "Tier-0 timeout/turn guards remain authoritative",
    }
    out = os.path.join(TRACK, "STAGE_M1_CORRECTION.json")
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(correction, fh, sort_keys=True, indent=1)
        fh.write("\n")
    print(json.dumps({"cross_checks": correction["cross_checks"],
                      "corrected_t8_auroc": corrected_table["t8"]["auroc"],
                      "corrected_t20_auroc": corrected_table["t20"]["auroc"],
                      "corrected_t4_auroc": corrected_table["t4"]["auroc"],
                      "kg2_corrected_PASS": kg2_corrected["PASS"],
                      "lift_t4": lift4, "lift_t8": lift8,
                      "parity_live": parity_live,
                      "written": out}, indent=1))


if __name__ == "__main__":
    main()
