# Blinded Independent Audit — Meridian E2E Learnable Graph-Bridge Deliverable

Auditor: independent adversarial review. Source tree untouched (read-only); all builds/runs in an isolated temp copy, since removed. Zero GPU, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2` throughout.

## 1. Manifest & File Integrity — PASS
- `sha256sum -c SHA256SUMS`: 150/150 OK, zero failures. Only unlisted file is `SHA256SUMS` itself (expected). Zero `__pycache__`, `.pyc`, `.o`, or binaries.
- Leak grep (`/home/`, `sprint_dec`, `local46`/`LOCAL46` case-insensitive, `LPI-`, `EXP-Q`, `SOP-`, `CS-`, `Track S`, `.html`, `Co-Authored-By`) across all 151 files incl. binaries: **0 matches**.

## 2. Clean Rebuild & Benchmark Reproduction — PASS
- `reproduce.sh` from scratch in temp copy: exit 0, "Reproduction passed". Strict C++17 `-Wall -Wextra -Werror` build clean; ASan+UBSan run clean.
- Rebuilt CSVs byte-identical (`cmp`) to shipped results. At L=2,048: Full 8,000/8,000; Guarded 3-bit 8,000/8,000; Guarded 4-bit 8,000/8,000; Attention 344/8,000; Uniform RTN 3-bit 691, 4-bit 1,747 — all match claims.
- Pooled storage recomputed independently: 2.600033 bpw (3-bit) and 3.633970 bpw (4-bit) — exact match to spec.
- Max finite-difference gradient error 2.5578e-09 (≤ 3e-9). Fresh C++17 throughput table printed; timing-parity checks passed.

## 3. Adversarial Tamper & Negative Tests — PASS
- Byte flips at offsets 0/4/8/20/100/500 and truncation of a `.mrd` model: all rejected rc=1 with explicit messages ("model header"/"model checksum").
- Tampered `scores_q40` in scores.csv → `ValueError: score mismatch`; tampered Lean table → `ValueError: stale proof table`; malformed tokens/rate/mode → rejected.
- No bare `assert`s: checks use `verify()` raising `ValueError`; confirmed it still raises under `python3 -I -O -B` (no vacuous passes).

## 4. Lean 4.37.1 Fresh Replay & Axiom Audit — PASS
- `lake build --wfail`: success. `leanchecker --fresh -v Meridian`: rc=0 (run both inside reproduce.sh and independently).
- 0 `sorry`, 0 `axiom`, 0 Mathlib references; sole import is `Init`. Exactly 143 theorems/lemmas (23 general + 120 concrete). Build log: 143× "does not depend on any axioms", 0 `sorryAx`.

## 5. Mathematical & Claims Honesty — PASS
- Every headline number reproduced exactly from `summary.json`/CSVs: min pre-compression margin 6.6220; max |Δscore| 2.2301 (3-bit) / 0.8811 (4-bit); min post-compression gaps 5.889950 / 6.290868; 40/40 margin checks both rates; 360 probes, 0 score errors, 0 output mismatches.
- Scope honesty confirmed: README/SPEC explicitly bound claims to a synthetic finite benchmark (4 graph/algorithmic tasks, ≤5 vertices, aligned-digit addition); proof excludes optimizer, byte decoder, floating point, and compiled executable; controls shown non-unique. No production-LLM pretraining claims made.

## 6. Prose & Privacy Gate — PASS
- `verify_apros_gate.py --dupes --strict` on README.md and SPECIFICATION.md (only .md files): both `PASS`, summary `0 failure(s), 0 warning(s)`.

## 7. Ship-Readiness & Target Repo — PASS
- Canonical target: `Moissanite-Labs/weft-loom` under `experiments/meridian-e2e-graph-bridge/` (consistent with sibling audit prompts; no local checkout exists — clone fresh before PR).
- Hygiene scrub required: **none** — zero internal-path/identifier leaks found in point 1. Tree is self-contained (src, tests, lean, results, reproduce.sh, SHA256SUMS).

OVERALL VERDICT: PASS (7/7)
