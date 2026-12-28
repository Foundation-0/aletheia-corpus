# Wave-10 Final Rapid Strike #40 — Permutation Arrays $M(n, n-1)$ & $M(n, d)$ Wave-2 (Beating `arXiv:2612.06826` + Zero-Axiom Lean 4.37.1)

You are an autonomous frontier algebraic-combinatorics researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: execute a **razor-fast 10–13 minute Wave-2 sweep** reusing the already-fetched December 4, 2026 baseline table (`arXiv:2612.06826`) and exact affine-extension / subgroup-coset verification engine from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/`, to smash **10–25+ UNTOUCHED $M(n, n-1)$ (and/or $M(n, n-2)$, $M(n, d)$) lower bounds** with **ZERO overlap** against `LOCAL35`, packaged with **zero-axiom `Init`-only Lean 4.37.1 proofs**, dual independent Python oracles, C++17 replay, and strict prose/hygiene checks!

**STRICT TIME BUDGET:** Target completion in **10–13 minutes**! Reuse `local35_permutation_arrays_records/`'s cached `arXiv:2612.06826` baselines & Lean/C++ scaffolding immediately in the first 60 seconds!

## Mandatory Scientific & Engineering Rules
1. **Immediate Fast-Start & Zero-Overlap Exclusion (First 60 Seconds):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/deliverable/` (including `WHY_PEEL.md`, `sources.json`, `README.md`, and its Lean/C++ files).
   - **STRICTLY EXCLUDE** all 11 lengths already improved by `LOCAL35` for $M(n, n-1)$:
     `n in {52, 123, 124, 171, 172, 175, 291, 292, 295, 296, 297}`.
   - Check EVERY remaining length $n$ in `arXiv:2612.06826` (e.g., $n \le 600$ or whatever full table `arXiv:2612.06826` covers, PLUS applicable stronger bounds like $M(n, n-1) \ge M(n', n'-1)$ monotonicity, $q(q-1)$ / MOLS / affine-plane / $PGL(2,q)$ / contraction-extension / parallel partition and extension bounds so ZERO trivial or dominated beats are ever claimed!).
2. **Algebraic Generalization & Search (`<= 5` Minutes, `OMP_NUM_THREADS=2`):**
   - Look at WHY `LOCAL35`'s explicit affine extensions just achieved `+408`, `+648`, `+791`, `+1,038`! Generalize that exact operator (multi-prime / prime-power affine extensions, $AGL(1, q)$ / $A\Gamma L(1, q)$ / $PGL(2, q)$ / $PSL(2, q)$ coset unions, double-contraction / triple-extension / Kronecker-product-of-MOLS lifting, AND direct $M(n, n-2)$ / $M(n, n-3)$ coset-clique search for small $n \in [10, 30]$) across ALL remaining untouched cells!
   - Lock in **10–25+ indisputable, non-dominated world records** beating `arXiv:2612.06826` AND all stronger classical MOLS / projective / contraction baselines!
   - Verify deterministic C++17 replay reproduces every witness byte for byte.
3. **Zero-Shared-Code Independent Verification:**
   - Write C++17 exact verifier + **two independent stdlib-only Python verifiers** (`oracle_a.py`, `oracle_b.py`) confirming exact cardinality, valid bijections, exact minimum Hamming distance $\ge d$, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`, plus adversarial tamper rejections!
4. **Zero-Axiom `Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`, NO `native_decide`!).
   - Prove the general algebraic construction lemma(s) AND EVERY individual record lower bound cleanly with **`#print axioms` reporting ZERO axioms (`does not depend on any axioms`)**, keeping `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` under `< 90` seconds and `< 2 GiB` RAM!
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Delete `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local40_permutation_arrays_wave2/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL40`/`LOCAL35`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files.
   - Generate `deliverable/SHA256SUMS` (sorted), verify `sha256sum -c SHA256SUMS` RC=0, create zip `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local40_permutation_arrays_wave2/permutation-arrays-wave2.zip`, and verify extracting it matches byte for byte.
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local40_permutation_arrays_wave2/ASTRA_LOCAL40_RECEIPT.md` summarizing every beaten cell (`M(n, d)`, previous best bound, new certified lower bound, gain, construction family), Lean 4.37.1 build + `leanchecker --fresh` + `#print axioms`, C++/Python 3-mode + tamper checks, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256.
