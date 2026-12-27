# AUDIT FLASH VERDICT — Graph-Conditioned Inference Pilot (Issue 61)

**Top-line verdict: PASS**

- Audited: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/deliverable`
- Audit date: 2026-12-27 (UTC)
- Audit mode: independent, blinded, zero-shared-code where required; all builds/scripts run in an isolated SSD copy at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61` (removed after audit); the deliverable was never modified (post-audit checksums 40/40 OK).
- Environment caps applied throughout: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`. No `pkill`/`killall`; `leanchecker --help` never invoked; `leanchecker --fresh` run exactly once.

## 7-Row Check Table

| # | Check | Result | Exact counts / exit codes |
|---|---|---|---|
| 1 | Pre-audit checksums + clean copy | PASS | `sha256sum -c SHA256SUMS` in `deliverable/`: **40/40 OK**, exit 0. Clean copy to snapshot `pkg/` re-verified **40/40 OK** (41 files on disk = 40 manifest entries + `SHA256SUMS` itself). |
| 2 | Static hygiene scan | PASS | AST parse of all **10** `*.py` files: **0** bare `assert` statements. Forbidden-string scan across all **41** files (incl. 5.6 MB `results.json`): **0** hits for `/home/`, usernames, `LPI-`/`SOP-`/`Track S`/`CS-`/`EXP-Q`/`AUDIT-`/`WHY_PEEL`/`WhyPeel`, em-dash U+2014, and model/vendor/CLI names (cross-checked with raw case-insensitive grep). Stray `.lake/`/`__pycache__`/`.pyc`/archives in deliverable: **0**. |
| 3 | 3-mode Python parity & oracle integrity | PASS | `verify_exact_oracle.py` in modes `-I -B`, `-I -O -B`, `-I -B -W error`: all **exit 0**, stderr **0 bytes** each, stdout **byte-identical** across all 3 modes (7 PASS lines, results sha256 `da41ddf6…409256f`). Source review: `require()` raises `ValueError` on failure (not a no-op); every PASS print is gated behind real recomputation; `gold()` is an independent shunting-yard stack evaluator; `independent_proof()` rebuilds symbolic dependencies from port names; timing tables regenerated from `experiments/latency.json` and byte-compared; freeze-order (`freeze.time` < `pilot_start.txt`) enforced. No hardcoded pass outputs, no skipped assertions. |
| 4 | Lean 4 formal verification | PASS | Forbidden constructs in `GraphCapacityObstructions.lean`: `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float` all **0**; imports: **`Init` only** (no Mathlib). `lake build`: **exit 0**, 0 errors, 0 warnings ("Build completed successfully", 5 jobs). `lake env leanchecker --fresh GraphCapacityObstructions` (run once): **exit 0**. Independent `#print axioms` audit (auditor-written script, theorem names extracted independently from source): **38 declared theorems (0 lemmas) vs 38 checked = 38/38**; every theorem reports **"does not depend on any axioms"** — axiom breakdown: `sorryAx` **0**, custom axioms **0**, standard axioms (`propext`/`Classical.choice`/`Quot.sound`) **0** (stronger than the required allowance). |
| 5 | Independent zero-shared-code spot-audit | PASS | Auditor-written standalone script (imports nothing from `pkg/`): **113 checks, 0 failures**. Details below. |
| 6 | External prose gate (`--dupes --strict`) | PASS | `verify_apros_gate.py` on `pkg/README.md`, `pkg/FINDINGS.md`, `pkg/DESIGN_NOTE.md`, `pkg/GRAPH_CONDITIONED_INFERENCE_REPORT.md`, `pkg/notes/index.md`: **5/5 PASS, 0 failures, 0 warnings**, exit 0. (First invocation from inside `pkg/` with `pkg/…` paths failed with 5 missing-file IO errors — auditor path error, corrected by running from the snapshot root; not a deliverable defect.) |
| 7 | Cleanup & post-audit checksums | PASS | `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61` **removed** (confirmed absent). Post-audit `sha256sum -c SHA256SUMS` in `deliverable/`: **40/40 OK**, no failures — deliverable byte-identical to pre-audit state. |

## Independent Zero-Shared-Code Spot-Audit Summary

Auditor script `spot_audit.py` (preserved at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_issue61_keep/`) parsed `experiments/seed_*.jsonl` and `results.json` directly with only `json`/`fractions`/`itertools` — no imports from `pkg/`.

- **Seeds/split:** 8 paired seeds `[61, 137, 211, 293, 367, 449, 523, 601]`; 232 cases per seed; first 64 cases per seed are the held-out split (16 each mixed/chain/branch/decoy) → **512 held-out expressions total**; idx ranges align with groups (64 ood / 32 cut / 96 joint / 40 stream). **33,344** total trace lines recomputed.
- **Cell recomputation:** all **416** recomputed (seed × arm × suite) cells for suites ood/cut/joint/retention match recorded `caps["6"]` exactly (0 mismatches).
- **Headline solve counts (recomputed from raw traces):**
  - learned controller (`learned_rewire_frozen`): **512/512**
  - fixed tape (`fixed_extra_budget`): **512/512**
  - retrieval (`retrieval_matched`): **512/512**
  - left fold (`fixed_frozen`): **241/512**
  - random reductions (`random_frozen`): **164/512**
  - cache (`persisted`) / recompile (`transient`) retention: **96/96** each
  - rewiring + skill adapter (`topology_plus_adapt`) retention: **73/96**
  - Full report tables also reproduced: all 9 "Outcomes at six calls" rows (expressions/certified/cut/joint/retained) and all 6 skill-retention rows match; contrast table reproduced exactly — Learned over left fold **271/512, [7/16, 19/32], 1/128**; over random **87/128, [5/8, 3/4], 1/128**; over fixed tape **0, [0,0], 1**; over retrieval **0, [0,0], 1**.
- **Sign tests:** all **870** tests recomputed from scratch (per-seed exact `Fraction` rates → paired differences → full sign-assignment enumeration): differences, raw p, positive/negative/ties, mean, median, median interval all match recorded values (0 mismatches). Headline test `ood/accuracy/fixed_frozen/learned_rewire_frozen`: **8/8 signs, two-sided exact p = 2/2⁸ = 1/128** confirmed by direct enumeration.
- **Holm adjustment:** independent step-down computation over all 870 raw p-values matches every recorded `holm` value (0 mismatches); **all 870 adjusted p-values = 1**; all reject flags consistent (adjusted ≤ 1/20); **zero rejections** in the family.
- **Gate table:** `results.json` gates H1=FAILED, H2=FAILED, H3=FEASIBILITY-ONLY, H4=PASSED, H5=FAILED, H5_conditional=PASSED, H6=PASSED, H7=FAILED — parsed `FINDINGS.md` table matches H1–H7 exactly.
- **Witnesses re-verified from scratch in exact rational/integer arithmetic:**
  1. **H5 gain witness:** 8×5 signed frame `h[i][j]=(-1)^popcount(i&j)`; `(hᵀ/8)·h = I₅` exactly; every channel pays gain 5/8; pre-pruning all 8 lanes at gain 1 (8 directions), post-pruning gains `[1,1,1,1,1/8,1/8,1/8,1/8]` → exactly **4 directions at gain ≥ 1**; weighted mass **9/2**; post map rank **8**. Matches recorded witness (`raw_rank=8`, `threshold_capacity=4`, `rank_sufficient=false`).
  2. **H6 joint witness:** the two rectified circuits agree on all 7 proper-subset masks and differ only on the full set; third differences recomputed from recorded outputs = **[1, 0]**; independently re-implemented rectified response circuit gives contrast(positive)=**1**, contrast(negative)=**0** with proper-subset agreement.
  3. **Sensor erasure:** across all 256 cut tasks, the sensor at address `(a+b)%8` is always erased (reads 0) and the neighboring sensor `(addr+1)%8` always carries the sign, with both signs present at every one of the 8 addresses; fixed-lane selectors recover both signs at exactly 7/8 addresses each, the neighboring-sensor selector at 8/8, the erased-sensor selector at 0/8 — matching the recorded cut witness (`static_hits=[7]×8`, `safe_hits=8`, `destructive_hits=0`).

## Oracle Integrity Notes (Check 3 deep-dive)

- `require(test, msg)` raises `ValueError` when false — all checks are live, none skipped.
- The verifier re-runs the entire pilot in memory (`experiment(ROOT, replay=True)`) and requires byte-equality of every execution record against the shipped `seed_*.jsonl` files, plus `results.json` byte-equality with a fresh in-memory regeneration.
- Answer checking uses two independent evaluators: `exact_checker.py` (recursive parse + step-by-step certificate checking incl. parent values) and `verify_exact_oracle.py::gold` (shunting-yard stack evaluator), plus `independent_proof` reconstructing derivation trees from port names alone; 14 expected-exception fixtures confirm the checker rejects type/shape/cycle/arity/stall/growth/fuel/bank/closure violations.
- Timing honesty: `experiments/latency.json` digest, shape (2 positive ints per record) and seed/arm sets are checked; derived `timing.csv`/`pareto.csv` are regenerated from it and byte-compared; the verifier explicitly does not claim to regenerate clock readings.

## Pre-Ship Fixes

**None.** No issue was found in the deliverable. The only failures observed during the audit were auditor-side errors (wrong relative path for the prose gate on first invocation; wrong arm-name mapping and interval indices in the auditor's own spot-audit script on first draft) — each was diagnosed, corrected, and re-run to a clean pass; none indicate a defect in the deliverable.

## Verdict

**PASS** — all 7 mandatory checks pass with exact expected counts; the deliverable is byte-stable (40/40 checksums before and after), hygienic, formally verified (38/38 theorems axiom-free under `Init`-only imports, `lake build` and `leanchecker --fresh` exit 0), statistically honest (870/870 tests and Holm adjustment independently reproduced; all adjusted p = 1; gates consistent across `results.json` and `FINDINGS.md`), and its headline claims reproduce exactly from raw traces under a zero-shared-code audit.
