# M5 (`aletheia-lean-triage`) R2 Blinded Audit Summary

- **Source Log:** `$HOME/Projects/expedition/scratch/M5_R2_AUDIT_vibe.log` (`sha256:647a58625435ecad`, `100416 B`, fmt=`json_array`)
- **Extracted Verdict Line:** `fail`
- **Tag Mentions:** `P0=0 P1=1 P2=3`

## Full Extracted Auditor Report

All five sealed files read. Cross-checking each R2 item against code and verdict:

1. **P1 config SHA** — `train_lean_triage.py` `load_model` reads `config.json` bytes, then `check(sha(cfg_raw) == sums["config.json"], "config.json SHA-256 mismatch...")` *before* `json.loads`; `test_23` tampers vocab/idf/num_std and asserts loader + live-CLI fail-closed with no `theorems` and no `/home/`. CLOSED.
2. **P2 file disjointness** — `load_corpus` checks track, `(track_group, file)`, and bare-relpath pairwise disjointness; `test_24` independently re-derives all three pairs (0 overlap) plus single-owner over all rows with `len(owner) == n_files` (1,261). CLOSED.
3. **P2 INT8 parity** — `test_09` bounds both heads (tier 0.006319 / family 0.007218, ≤0.05); verdict's legacy `max_abs_err` = tier-only 0.006319016218185425, explicitly scope-labeled in report KG-2. CLOSED (disclosed scope note).
4. **P2 R5 oracle** — `test_25` never touches `r5_leak`/`FORBID`: `:=` absent in all 16,537 goals, token-marker flag set ⊆ 25 quarantined ids, `goal_features` replay 0 mismatches. Verdict: 25 ids (16/0/9), retained 10,524/2,882/3,106 = 16,512 + 25 = 16,537. CLOSED.
5. **Consistency** — verdict: promoted `B2_dense_mlp` seed 137 (val 0.43976366 vs M5 0.43874482), int8 0.3477497 MiB, p50/p99 0.39386/0.82570 ms, KG-1/2/3 all `pass:true`, `weights_loaded:0`; report matches all numbers; 0 bare asserts (only `check`/`require`/`self.assert*`); 0 raw `/home/` (redaction + tests assert absence). Doc rigor: honest MoE-loss, dead-abstention, and oracle-caveat disclosures present.

R2_AUDIT_VERDICT: PASS
p1_config_sha: PASS
p2_file_disjoint: PASS
p2_joint_parity: PASS (verdict field tier-only, disclosed)
p2_r5_oracle: PASS
consistency: PASS
doc_rigor: PASS
DEFECTS: NONE
