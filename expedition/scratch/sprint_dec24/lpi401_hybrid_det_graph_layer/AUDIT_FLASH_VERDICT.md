# Blinded Independent Verification Audit — Hybrid Deterministic Graph Layer

## VERDICT: PASS

All 7 mandatory checks passed. The sealed deliverable was verified in an isolated SSD snapshot; the source directory was never modified and re-verified byte-identical after the audit. All execution ran inside the snapshot with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`.

**Interpreter used:** system `python3` 3.14.8. The scripts import only the Python standard library (no NumPy), so the GPU venv interpreter was not needed; this matches the version pinned in the deliverable's own records.

## Check table

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | Pre-audit checksums + isolated copy | PASS | `sha256sum -c SHA256SUMS`: **24/24 OK**, exit 0. Zero `.lake/` / `__pycache__/` / `.pyc` artifacts (count 0). Copied to isolated SSD snapshot (25 files = 24 + `SHA256SUMS`). |
| 2 | Static hygiene scan | PASS | AST scan of all 7 `.py` files: **0** `ast.Assert` nodes. Leak scan of all 25 files: **0** forbidden patterns (`/home/`, usernames, internal shorthand, em-dash U+2014, AI model/vendor/CLI names). One expected Lean-tool reference in `lean/check.sh` (allowlisted per audit rules). |
| 3 | 3-mode Python parity & oracle integrity | PASS | `verify_exact_oracle.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, stderr 0 bytes, stdout byte-identical (SHA-256 `18fe91bd…d9348f`), matching `oracle_replay.txt` byte-for-byte and all 6 entries in `mode_checks.json`. `check_modes.py` exit 0, empty stderr, output JSON equal to `mode_checks.json`. `PREREGISTRATION.sha256` verifies against `PREREGISTRATION.json`. Parameter parity: `PARAMS = 480` in code == preregistered count 480, enforced by a hard requirement; replay prints "16 paired seeds, 480 parameters". Frozen-upgrade immutability: exact SHA-256 digests identical before fit / after fit / after inference in **all 16 seeds** (enforced in code and recorded in `results.json`). |
| 4 | Lean 4 formal verification | PASS | `Highway.lean` imports `Init` only; `Audit.lean` imports only `Highway`; lake manifest lists **0** packages (zero Mathlib). Zero occurrences of `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`. `check.sh` exit 0, zero warnings, build + fresh-kernel recheck (`--fresh`) passed. **Independent axiom audit** (auditor-written script, own declaration extractor and output parser): 45 declared theorems/lemmas == 45 checked; axiom histogram: 26 × `[propext, Classical.choice, Quot.sound]`, 10 × `[propext, Quot.sound]`, 1 × `[propext]`, 8 × none. Zero `sorryAx`, zero custom axioms, every set a subset of the three standard axioms. Live replay matches saved `lean_replay.txt` (45/45 lines). |
| 5 | Independent zero-shared-code statistical spot-audit | PASS | Auditor-written standalone script (imports nothing from the package; stdlib `json`/`re`/`fractions`/`math` only). **32/32** headline cells parsed from `FINDINGS.md` match `results.json` exactly (A /1024, B /1024, C /1152, D /1024), and per-seed hit sums reproduce all 32 totals. All **8 primary** two-sided exact binomial sign tests recomputed from the 16 paired-seed difference arrays: W/L/T, deltas, raw p-values match exactly (G1: B split vs dense 16 ties → p = 1, Holm 1; split vs addition 14W/1L/1T, Δ = 58, raw 1/1024, Holm 1/512; G2: five C controls each 16/16 → raw 1/32768, Holm 1/4096; G3: D vs blind 16/16 → Holm 1/4096). Holm-Bonferroni step-down independently recomputed across all 8 primary **and all 216 secondary** tests — every stored adjusted p-value matches exactly, including both secondary split-version comparisons at adjusted p = 1. G3 fallback: 768 contradictions + 256 incomplete = 1024/1024 rejected, 0/1024 decoy false fires, D split == D dense (854). Stress: `linear_product` = 958, `consistent_fires` = 1024/1024, `consistent_split` = 523; all 18 stress totals equal independently summed per-trial counts across 16 trials. |
| 6 | External prose gate (`--dupes --strict`) | PASS | Exit 0: `README.md`, `FINDINGS.md`, `HYBRID_DETERMINISTIC_GRAPH_LAYER_REPORT.md` all PASS — **0 failures, 0 warnings**. |
| 7 | Cleanup & post-audit checksums | PASS | Snapshot directory removed completely (`ls` confirms gone). Post-audit `sha256sum -c SHA256SUMS` in the source deliverable: **24/24 OK**; zero cache artifacts; source untouched. |

## Spot-audit summary

The independent recomputation used exact rational arithmetic (`Fraction`) and combinatorial exact binomial tails — no code, constants, or helpers shared with the deliverable. Every statistical claim in `FINDINGS.md` was reproduced from raw per-seed data: 32/32 headline cells, 8/8 primary sign tests, 216/216 secondary sign tests, 224/224 Holm step-down adjustments, all G1/G2/G3 gate arithmetic, and all exploratory stress totals. One auditor-side script defect (a reversed comparison-key ordering and a raw-vs-adjusted p confusion on the secondary split comparisons) was diagnosed and corrected during the audit; the deliverable's stored values were correct in both cases.

## Pre-ship fixes

None.
