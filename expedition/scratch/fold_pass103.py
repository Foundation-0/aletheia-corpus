import json
from pathlib import Path

vcl_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/VALUE_CAPTURE_LEDGER.json")
with vcl_path.open("r", encoding="utf-8") as f:
    d = json.load(f)

ts = "2026-11-30T22:45:00Z"

new_tracks = {
    "track-s237-f0-ramsey-psd": {
        "audit_status": "VERIFIED (`AUDIT-S237-F0-RAMSEY-PSD-R2.md` 4fbb76cf, R2 PASS 0C/0H/0M/4L, 11/11 R1 CLOSED, 30 pure-Init Lean 4.36.0 theorems [propext, Quot.sound], 67/67 100% mutate, 3x -I PASS)",
        "notes": "Wave-29 Ramsey R(5,6)<=81 & R(6,6)<=144 RAMSEY_DUAL_V1 exact-Q verifier + CensusBoundary.lean Thm 4 (Law-4 McKay census boundary); Foundation-0/aletheia#141 (15/15 GREEN), Foundation-0/continuum#28 (23/23 GREEN), Foundation-0/quotient-lp-bounds#14 (7/7 GREEN).",
        "sop14_standalone_url": "https://github.com/Foundation-0/aletheia/pull/141",
        "status": "SHIPPED_OPEN_PR",
        "url_or_ref": "https://github.com/Foundation-0/aletheia/pull/141"
    },
    "track-s238-tbe-bf16x": {
        "audit_status": "VERIFIED (`AUDIT-S238-TBE-BF16X-R2.md` 641a84c8, R2 PASS 0C/0H/0M/5L HONEST_FALSIFICATION, 3H+8M R1 CLOSED, ASan+UBSan/SASS/3x -I PASS, KG-TB-1..4=T/F/F/T)",
        "notes": "Wave-29 GeoRefine TBE vs bf16x lossless BF16 parity (0 bit diffs across 530 real BF16 tensors; TBE 2.2833x Gemma-4 / 1.5037x Qwen vs bf16x 1.3041x Inkling/Qwen; honest sm_86 0.675x bandwidth-wall falsification); Moissanite-Labs/siliquant#136 (6/6 GREEN).",
        "sop14_standalone_url": "https://github.com/Moissanite-Labs/siliquant/pull/136",
        "status": "SHIPPED_OPEN_PR",
        "url_or_ref": "https://github.com/Moissanite-Labs/siliquant/pull/136"
    },
    "track-s239-f0-atlas-sa": {
        "audit_status": "VERIFIED (`AUDIT-S239-F0-ATLAS-SA-R3.md` 2b6eb9b6, R3 PASS 0C/0H/0M/4L, 49 pure-Init Lean 4.36.0 theorems [propext, Quot.sound], 44/44 100% mutate, 3x -I PASS)",
        "notes": "Wave-30 0thernes biconnected problem-atlas + Erdos #142 4N/7 Sherali-Adams level-1 LP exactness (sa_tree_soundness & sa1_bound_N11/N12/N14, iterative Tarjan + retraction monotonicity); Foundation-0/aletheia#142 (15/15 GREEN), Foundation-0/cave-expedition#37 (16/16 GREEN), Foundation-0/quotient-lp-bounds#15 (9/9 GREEN).",
        "sop14_standalone_url": "https://github.com/Foundation-0/aletheia/pull/142",
        "status": "SHIPPED_OPEN_PR",
        "url_or_ref": "https://github.com/Foundation-0/aletheia/pull/142"
    },
    "track-s240-silqing-lamq": {
        "audit_status": "VERIFIED (`AUDIT-S240-SILQING-LAMQ-R2.md` 9b333d5a, R2 PASS WITH FINDINGS 0C/0H/1M/9L HONEST_PARTIAL_KILL_GATE_DISCLOSURE, 3H+6M+6L R1 CLOSED, 41 R5, 7/7 pytest 3x -I PASS, KG-SL21-1..4=T/F/F/F_in_script)",
        "notes": "Wave-30 LAMQ layer-sensitivity transfer on Silqing-2.0: 30.76% smaller footprint (8.318 GB vs 12.013 GB) + Passkey 40/40 (imported S232 ref), causal +0.0648 GSM8K win over matched-byte inverted null (1.5339 vs 1.5987), while 2-bit L0..L5 hurts WT2 (+0.2104 vs Silqing-2.0); transparently logs protocol_deviations & R2-M1 (--finalize-from-cache provenance).",
        "status": "FALSIFIED_CLOSED",
        "url_or_ref": "verification/reports/AUDIT-S240-SILQING-LAMQ-R2.md"
    }
}

for k, v in new_tracks.items():
    d["tracks"][k] = v

d["pass103_fold_registry"] = {
    "archival_pr1_prior_head_sha": "8e16bd26bdbe55bf87914592e3e34dae37301a03",
    "execution_mode": "cpu_only_fold_p103",
    "new_tracks_registered": [
        "track-s237-f0-ramsey-psd",
        "track-s238-tbe-bf16x",
        "track-s239-f0-atlas-sa",
        "track-s240-silqing-lamq"
    ],
    "pass": 103,
    "registered_utc": ts,
    "wave29_portals_and_prs": [
        "MiaAI-Lab/Inkling-2-Mini-DGX-Spark-TensorFold (bf16x, ck_lane, DFlash2)",
        "pCwOrM/fractal-neural-synthesis (bench_01..06)",
        "tsotchke.net + eshkol.ai + tsotchke/eshkol (395 Lean 4.12.0 thms, GeoRefine TBE, secmesh-pqsi/*.esk)",
        "Foundation-0/math0 PR #1 (78410ae0, 153 Lean results, 12 open study PRs mergeable:true)",
        "Ergodex-Labs/Ramsey-6-6-result (R(5,6)<=81, R(6,6)<=144, RAMSEY_DUAL_V1)",
        "Foundation-0/aletheia#141 (15/15 GREEN)",
        "Foundation-0/continuum#28 (23/23 GREEN)",
        "Foundation-0/quotient-lp-bounds#14 (7/7 GREEN)",
        "Moissanite-Labs/siliquant#136 (6/6 GREEN)"
    ],
    "wave30_portals_and_prs": [
        "0thernes/unsolved-problems-mega-atlas (Apache-2.0+CC-BY-4.0, 2k probs, ADR-0002)",
        "0thernes/erdos-142-atlas (MIT, 4N/7 Sherali-Adams)",
        "0thernes/unsolved-mathematics",
        "0thernes/unsolved-black-hole-problems (PROPRIETARY blocked)",
        "shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB (inkling2-split-v2, 3.88GB RAM + 5.60GB flash)",
        "Foundation-0/aletheia#142 (15/15 GREEN)",
        "Foundation-0/cave-expedition#37 (16/16 GREEN)",
        "Foundation-0/quotient-lp-bounds#15 (9/9 GREEN)"
    ]
}

d["last_updated"] = ts
d["updated_utc"] = ts
d["version"] = "1.2.97"

tmp_path = vcl_path.with_suffix(".json.tmp")
with tmp_path.open("w", encoding="utf-8", newline="\n") as f:
    json.dump(d, f, indent=2, sort_keys=True)
    f.write("\n")
tmp_path.replace(vcl_path)
print("Updated VCL:", d["version"], "tracks=", len(d["tracks"]))
