# Blinded Pre-PR Verification Audit — Stage-2 Control-to-ML Formal Transfer

- **Auditor:** independent adversarial verifier (blinded protocol)
- **Source under audit:** `$HOME/Projects/expedition/scratch/sprint_dec24/lpi411_v20_control_ml_transfer/deliverable/` (never mutated; all work done on a copy)
- **Temp copy:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi411_control_ml/` (removed after audit)
- **Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`), Lean 4.37.1 (`leanprover/lean4:v4.37.1`, commit 6be762c)
- **Date:** 2025-12-27

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **69/69 OK** in the source directory and **69/69 OK** in the temp copy (RC=0 both).
- Forbidden artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`): **0** found.
- `/home/` host paths in file contents: **0**.
- Secrets scan (api keys, tokens, passwords, private keys): **0** hits.
- Internal tracking tags: **0**. The only regex hits for "internal" were mathematical prose ("internal stability", "internal state") in `Hidden.lean`, `Examples.lean`, and the report — not tracking identifiers. No `lpi411`/`sprint`/`aletheia`/`TODO`/`FIXME` tags in any deliverable file.
- File inventory exact: 70 files on disk = 69 listed in SHA256SUMS + SHA256SUMS itself; no strays, none missing, no symlinks, no hidden files.

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- Fresh `lake build --wfail` in the temp copy (no `.lake` present beforehand): **RC=0, 87 jobs, zero warnings** (`--wfail` makes any warning fatal).
- `sorry`/`admit`/`axiom` in sources: **0**. Extended forbidden-word scan (`native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `extern`, `Float`, `Mathlib`, `skipKernelTC`, `partial`, `opaque`): **0** hits across all 41 module sources. Imports: internal (`ControlWaterbed`/`Transfer`) only.
- Named theorems: **840 total = 796 reused + 44 new** (reused = 516 theory + 280 certificate-suite; per-file Transfer counts 6/6/8/7/10/7 = 44), confirmed by source grep and by an independent environment metaprogram.
- `#print axioms` equivalent (independent metaprogram over the full import closure): all **2,965** theorem constants in the closure depend only on `propext`, `Classical.choice`, `Quot.sound`; **0** custom axioms, **0** unsafe/partial. Of the 840 named theorems, **18 depend on no axiom at all** (all 18 reused, 0 new) — matching the report's claim exactly. Constants audited: **4,601**; compiler copies outside the logic: **34** — both matching the report.
- `$HOME/.local/bin/leanchecker --fresh Transfer`: **RC=0** after 51s of real CPU work. Sensitivity validated adversarially: corrupting one olean in a scratch copy made leanchecker crash (RC=139), proving it genuinely kernel-re-checks olean contents rather than exiting trivially. (Note: `~/.local/bin/leanchecker` is an elan proxy to the toolchain's real `leanchecker` binary.)
- Module coverage: **41 modules** — the olean inventory in `.lake/build` matches the 41 module sources exactly (Transfer.lean + 6 Transfer/* + ControlWaterbed.lean + 33 ControlWaterbed/*).

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

- All 4 scripts (`study.py`, `verify_exact_oracle.py`, `check_modes.py`, `replay.py`) run under `-I -B`, `-I -O -B`, and `-I -B -W error`: **RC=0, empty stderr, byte-identical outputs across all three modes** for every script.
- `study.py` regenerated CSVs are byte-identical to the archived `data/*.csv` in all 3 modes; `verify_exact_oracle.py` stdout byte-identical to `oracle_replay.txt`; `check_modes.py` stdout byte-identical to `mode_checks.json`; `study.py` stdout sha256 `65add733…f25f` matches the recorded digest.
- `replay.py`: verified 69 digests, matched `mode_checks.json`, **rejected 11/11 altered tables** (its built-in negative tests), final seal OK — identical output in all 3 modes.
- Independent AST audit of all 4 scripts: **0 bare `assert`s**, **stdlib-only imports**, **0 float/complex constants**.

## Check 4 — Independent Spot-Check of Paired Benchmark & Holm Adjustment: PASS

 Recomputed from raw CSVs with an independent script (158/158 assertions passed):

- `pairs.csv`: **400 rows = 25 contrasts × 16 seeds**, every (seed, id) unique, seeds 1..16; `effect == right − left` exactly (rational arithmetic) for all 400 rows.
- Sign totals: **205 W / 130 L / 65 T** (exact match to claim).
- Per-contrast wins/losses/ties and exact rational `mean_effect`: all 25 match `contrasts.csv`.
- Exact two-sided sign test (twice the smaller inclusive binomial tail, p=1/2, capped at 1; ties → p=1): all 25 p-values match exactly (e.g., H1: 1/32768; H4: 9949/16384).
- Holm adjustment (sort by (p, id), multiply by 26 − rank, running maximum, cap at 1): all 25 adjusted values match exactly.
- Rejections at α = 1/20: **18/25** (11 favoring left: H1, H3, R1, R2, W1, D1, D3, P2, P3, P4, Q4; 7 favoring right: R3, W2, W3, W4, D2, D4, Q1) — matching FINDINGS.md.
- Tamper detection: modified one `effect` value in a copy of `pairs.csv` → deliverable's `verify_exact_oracle.py` exited **RC=1** naming the exact row; my independent audit also detected it (effect ≠ right−left, mean mismatch).

## Check 5 — Claim-to-Theorem & Scope Honesty Audit: PASS

- All **29 theorem names cited** in CONTROL_ML_TRANSFER_REPORT.md exist in the Lean sources (e.g., `State.norm_and_loss`, `Routing.exact_minimum`, `Waterbed.crossover`, `Updates.irrational_boundary`, `Quantized.two_measurements`).
- Every quantitative claim in README/FINDINGS/REPORT verified against data and sources: 840 = 796 + 44 theorems; 516 theory + 280 suite; per-file Transfer counts; 12,945 total data rows across the 11 CSVs; 18 axiom-free reused proofs; 4,601 constants; 34 compiler copies; 41 modules; seed-1 trajectory (start 15/8; step 13 readout 15/65536 with first coordinate 15360; leak −1/4096; perturbed loss 0 at step 6 with coordinate 120; 245745/65536 at step 13); product-900 feedback run with energy ratio exactly 1/4 per step; clipped/ternary quantizer runs holding squared norm exactly 20 across four distinct states for 48 steps while linear runs decay.
- Scope honesty: all three documents state "synthetic CPU-only" scope and explicitly disclaim claims about pretrained LLM weights and GPU wall-clock speedups. Every GPU/pretrained mention in the docs is a disclaimer, not a claim. No overclaiming found. FINDINGS.md additionally states the sign-test probabilities "cannot estimate how often these effects occur in trained networks."

## Check 6 — External Prose Gate (apros): PASS

- `verify_apros_gate.py <file> --dupes --strict` on README.md, FINDINGS.md, CONTROL_ML_TRANSFER_REPORT.md: **0 failures, 0 warnings, RC=0** for all three.
- Deviation note: the task-stated path `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py` does not exist; the canonical gate location per the loaded `apros` skill is `$HOME/Projects/expedition/scripts/verify_apros_gate.py`, which was used.

## Check 7 — Target PR Repo Readiness (Moissanite-Labs/weft-loom, `studies/control-ml-transfer/`): PASS

- Target repo confirmed: local checkout at `~/Projects/expedition/symbiosis/repos/weft-loom` has `origin = https://github.com/Moissanite-Labs/weft-loom.git` and a **clean `git status`** (no modifications). The `studies/` directory does not exist yet — consistent with pre-PR staging pending; the deliverable is ready to be staged as `studies/control-ml-transfer/`.
- Companion checksums intact: `lean/companion.sha256` verifies **34/34 OK** against the ControlWaterbed modules, and its own sha256 (`1e751559b2936f0b93f1fee77350801948031ba1271f2475b15d630598dc93a2`) matches the digest pinned inside `lean/check.sh`. `PREREGISTRATION.sha256` verifies OK.
- Permissions clean: 0 setuid/setgid, 0 world-writable, 0 group-writable, 0 symlinks, 0 hidden files; only `lean/check.sh` and `replay.py` carry the executable bit (both legitimate scripts).
- No stray files: on-disk inventory exactly equals the SHA256SUMS manifest plus SHA256SUMS itself (70 files).

## Defects / Observations (non-blocking)

1. The audit task's apros gate path (`~/.agents/skills/apros/scripts/verify_apros_gate.py`) is stale; the working gate is at `~/Projects/expedition/scripts/verify_apros_gate.py`. Check 6 was run with the canonical path.
2. `~/.local/bin/leanchecker` is an elan proxy; invoking it outside `lake env` (e.g., `--help`) hangs on toolchain resolution. Inside `lake env` it runs the real toolchain `leanchecker` correctly.
3. The temp audit copy accumulated a `.lake/` build directory during Check 2 (expected; the source deliverable was never touched and re-verified clean beforehand).

## Final Verdict

**VERDICT: PASS (7/7)**

All seven mandatory checks passed independently. The deliverable's checksums, Lean 4.37.1 fresh build (zero warnings, zero sorry/axioms, standard axioms only across all 840 named theorems), fresh kernel re-check of all 41 modules, three-mode Python determinism, exact rational statistics (400 pairs, 205/130/65, 18/25 Holm rejections at 1/20, working tamper detection), claim-to-theorem fidelity, synthetic CPU-only scope honesty, prose gate, and PR staging readiness are all verified. No blocking defects found.
