# Blinded Independent Verification Audit — LPI402 v11 Floquet ML Transfer

## VERDICT: PASS

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | Pre-audit checksums & cleanliness | PASS | `sha256sum -c SHA256SUMS`: 27/27 lines OK, exit 0, in snapshot; zero `.lake/`/`__pycache__`/`.pyc`/`.html` in source and snapshot pre-build; `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json` (`765366a7…f58d`) |
| 2 | Static hygiene & leak scan | PASS | AST scan of all 4 `.py` files: total `ast.Assert` = 0; full-tree scan: 0 hits for `/home/`, usernames, em-dash U+2014, `LPI-`/`SOP-`/`EXP-Q`/`Track S`/`CS-`/`AUDIT-`/`WHY_PEEL`/`WhyPeel`/`why_peel`/`V1`–`V20`, model/vendor/CLI names, emails, URLs |
| 3 | 3-mode Python parity & exact replay | PASS | `verify_exact_oracle.py`, `check_modes.py`, `replay.py` each exit 0 with 0 bytes stderr in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`); identical stdout SHA across modes; `replay.py` regenerated all 9 CSVs byte-identically in temp dirs; `mode_checks.json` and `oracle_replay.txt` reproduced byte-identical; oracle: 18,836 checks, status pass. `study.py` inspected: validation seeds {211,223,227,229} disjoint from 16 test seeds, tuning on validation only, 12 candidates per method per cell, no test-set leakage, no budget asymmetry beyond the preregistered and disclosed calls-vs-steps convention |
| 4 | Formal verification (Lean 4) | PASS | `Transfer.lean` imports `Init` only (1 import line); zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`; zero external packages in `lake-manifest.json`; `bash lean/check.sh` exit 0, 0 bytes stderr, zero warnings, fresh-kernel `leanchecker --fresh` replay pass, output byte-identical to `lean_replay.txt`. Independent axiom audit (own generated `AuditIndependent.lean`, not `Check.lean`): 55/55 theorems parsed and printed, 0 missing, 0 extra, 0 `sorryAx`, axiom union exactly {`propext`, `Classical.choice`, `Quot.sound`} |
| 5 | Independent zero-shared-code spot-audit | PASS | Standalone stdlib script (imports nothing from `pkg/`): 146/146 checks pass. All 16 exact two-sided paired sign tests recomputed from raw CSVs by full sign-vector enumeration (cross-checked vs binomial tail): signs, exact p, Holm step-down adjusted p, medians, verdicts all match `primary.csv` exactly as fractions; tally 10 wins / 5 losses / 1 unresolved at α=0.05; zero exact ties. All headline metrics reproduced (below) |
| 6 | External prose gate | PASS | `verify_apros_gate.py --dupes --strict` on `FINDINGS.md`, `README.md`, `FLOQUET_ML_TRANSFER_REPORT.md`: each `0 failure(s), 0 warning(s)`, rc=0 |
| 7 | Cleanup & post-audit integrity | PASS | Snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi402_floquet_ml` deleted (`rm -rf`, confirmed gone); source deliverable re-verified: `sha256sum -c SHA256SUMS` all 27 lines OK, exit 0; zero leftover build artifacts; source file count unchanged at 28 |

## Spot-audit numbers (independently recomputed from raw CSVs)

- Primary family: 16/16 contrasts match exactly — e.g. tracking Pair-GD 15/1/0, p=17/32768, Holm=85/32768 (win); tracking Pair-Polyak 11/5/0, p=6885/32768, Holm=6885/32768 (unresolved); noisy Turn-HGD 3/13/0, p=697/32768, Holm=697/16384 (loss). Tally: **10 wins, 5 losses, 1 unresolved**, 0 exact ties.
- Alternating tuned (tracking Pair) error **0.02871716… → 0.02872** vs diagonal **0.00934492… → 0.009345** and Nesterov **0.02213832… → 0.02214**.
- Expansive (fixed s=1) stationary Pair **0.01330121… → 0.01330** vs Chebyshev **0.00532133… → 0.005321**; fixed s=1 mean peak 1.9537 (report claim 1.954); repeated maps A/B mean final errors 2.03e180 / 2.21e180 (>1e180 claim holds).
- Cyclic LR vs Polyak (stationary): Cycle loses on **15/16** seeds (verdict loss, Holm 85/32768); report's metric-dependence disclosure (Cycle risk 0.000218 vs Polyak 0.000538) also reproduced exactly.
- Velocity friction (damping 0.1): mean squared-state ratio at step 247 = **101.19205… → 101.19**. Rotating damper (damping 0.5, rate −1.5): **0.00750280… → 0.007503** at 20 steps; rate −0.25 fails (mean at20 = 2.631, energy grows) — negative result present in data and reported.
- Allocation: raw uniform utility **1/2** → raw pulse **1/4**; threshold reward **0 → 40**; charged pulse uses **80/120** queries at level 3 with mean output exactly **2**. Training: unequal rates (0,1) and (1/4,3/4) beat (1/2,1/2) on all 16 seeds (terminal ordering 0 < 1/4-rate < 1/2-rate holds per seed).
- Faithful reporting: FINDINGS.md and the report state the losses (diagonal filter on both tasks, Nesterov on tracking, unresolved Polyak, 15/16 Cycle loss, rate −0.25 failure, HGD noisy win), disclose the post-hoc nature of `fixed_controls`/`mixed_controls`, the calls-vs-steps budget convention, and the synthetic-scope limits. No spin or hiding detected.

## Pre-ship fixes

None.
