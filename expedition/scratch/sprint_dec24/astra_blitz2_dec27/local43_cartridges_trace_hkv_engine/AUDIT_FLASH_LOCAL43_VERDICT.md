# Blinded Independent Audit — LOCAL43 Cartridges/Trace/HKV Deliverable

Auditor: independent adversarial review. Source tree untouched; all builds ran in an isolated
temp workspace (since removed). Zero GPU, PYTHONDONTWRITEBYTECODE=1, OMP_NUM_THREADS=2.

## 1. Manifest & File Integrity — PASS
`sha256sum -c SHA256SUMS`: 20/20 OK. 21 total files (incl. SHA256SUMS), zero extra/unverified,
zero `__pycache__`/`.pyc`, zero literal `/home/` paths, zero secrets/credentials.

## 2. Clean C++17 (ASan/UBSan) + Python Rebuild + Determinism — PASS
Full `check.sh` with `SANITIZE=1` in isolated workspace: C++17 `-Wall -Wextra -Werror` builds
clean at `-O2` and `-O1 -fsanitize=address,undefined`. 21/21 tests pass under both. Cartridge
dense reconstruction error: max 5.73e-16 across 5 seeds (< 6e-16 claim). Packed: max 6.35e-16
(< 7e-16 claim). Exact rational KV: 51,186 rows across 13 layouts (depths 4–16), matching
recorded `results/exact.json` byte-for-byte. `experiment.json` and `exact.json` are
deterministic across independent runs and match recorded results.

## 3. Adversarial Tamper & Negative Tests — PASS
10 independent tamper tests: corrupted KV row rejected by `certify` (passes=True→False);
NaN activations rejected; negative gates rejected; unknown routes rejected; C++ driver exits
rc=2 on truncated/unknown-command/trailing-data/NaN input; router dispatch is fail-closed
(raises ArithmeticError after exactly 2 calls); invalid budgets/layers/queries/memory-params
all rejected. No bare `assert` in any production file (only unittest/np.testing methods in
test file, which are not disabled under `-O`).

## 4. Lean 4.37.1 Fresh Replay & Axiom Audit — PASS
`lean-toolchain` = `leanprover/lean4:v4.37.1`. `lake build --wfail` OK.
`lake env leanchecker --fresh -v Local43` OK. Sole import: `import Init`. Zero `sorry`,
`axiom`, `native_decide`, `opaque`, `unsafe`. Zero Mathlib (empty lake-manifest packages).
18 theorems (matches README claim). Axiom dependencies limited to propext/Classical.choice/
Quot.sound (standard Lean kernel axioms, explicitly allowlisted by check.sh filter).

## 5. Mathematical & Claims Honesty — PASS
Every headline number in README.md traced to `results/experiment.json`/`results/exact.json`:
core-alone error 52.0–71.5% (actual 51.98–71.52%), cartridge <6e-16 (max 5.73e-16), random
basis ≥83% (min 83.01%), rotated-owners = core-alone, replay ≤6.08e-11 (max 6.07e-11),
readout bytes 18432/1688/2960/5504, cache ablation table, 2,256 demo KV rows — all match.
Scope honesty: README states "No checkpoint was downloaded, loaded or evaluated." MATHEMATICS.md
explicitly disclaims overclaiming ("No corpus can prove…", "No calibration-free sensor can
certify factual truth…", "Softmax analysis… remain outside Lean"). Synthetic vs production
boundary is clearly stated.

## 6. Prose & Privacy Gate (apros) — PASS
`verify_apros_gate.py --dupes --strict` on all 3 markdown files (README.md, MATHEMATICS.md,
POST_PAUSE_*_RECIPE.md): 0 failures, 0 warnings each. Zero em dashes, zero `.html` links,
zero literal `/home/` paths in markdown.

## 7. Ship-Readiness & Target Repo — PASS
No blockers found. Deliverable is self-contained (Python + C++17 header + Lean, zero external
package dependencies). Canonical target: **Moissanite-Labs/weft-loom** (the README's own
research-inputs table references `weft_loom_pr61/SUMMARY.md` as the design source for the
operator-bank freezing pattern this deliverable implements). Blockers: **NONE — READY TO SHIP**.

---

OVERALL VERDICT: PASS (7/7)
