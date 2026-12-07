# Surgical Hardening Pass: Mission W1 (`AUDIT_W1.md` P1-1, P1-2, P2-2 Closure)

You are operating inside `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.
ONLY edit W1 files (`w1_ws_compiler.py`, `test_w1_ws_compiler.py`, `WSCompilerCert.lean`, `VerifyAxioms.lean`, `w1_results.json`). DO NOT touch any `w2_*`, `w3_*`, or `HALO_*` files!

## Exact Findings to Close (`AUDIT_W1.md`)
1. **P1-1 (`WSCompilerCert.lean` vs `w1_ws_compiler.py` parity correspondence):**
   - Currently `WSCompilerCert.lean:932-994` defines `flip (t : Int)` as odd-integer parity, whereas Python's `w1_ws_compiler.py` maps tokens `t in {-1, 0, 1}` via `spec.toggle[t + 1]` (default `toggle = (0, 1, 1)` where raw token `[0]` flips parity to `1`, not `0`).
   - **Fix:** Parameterize `affineTrans`, `pyExpert`, `compiledExpert`, `compiledParityRun`, `specParityRun`, `python_compiled_expert_bit_exact`, `compiled_parity_step`, and `compiled_parity_universal` over an arbitrary token-toggle table `toggleFn : Int → Bool` (keeping `flip` or defining `defaultToggle : Int → Bool` matching `Spec.toggle = (0, 1, 1)` on `t = -1 -> false`, `t = 0 -> true`, `t = 1 -> true`), AND add concrete correspondence theorems checking `compiledParityRun defaultToggle [0] 0 = 1` and `compiledParityRun defaultToggle [-1, 0, 1] 0 = 0` matching `w1_ws_compiler.py`!
2. **P1-2 (`WSCompilerCert.lean` exact code-correspondence witnesses):**
   - Keep existing theorems AND strengthen/replace the three loose witnesses so they directly model the real Python W1 operators:
     (a) **CSR index-pointer copy-on-write lookup/update:** Define an actual CSR structure (`rowPtr : List Nat`, `colIdx : List Nat` or `CSRRow` slice / pointer-indexed table matching `CSR.from_rules` / `CSR.update` in `w1_ws_compiler.py`), and prove universally that updating target entity `e` preserves `csrLookup` for EVERY `j ≠ e` (using the actual CSR row-pointer/slice representation, not just a bare `Mat` function)!
     (b) **Real INT4 lane single-bit flip:** Prove using the actual `dec 4` and `enc 4` definitions that flipping bit 0 (`xorOne (enc 4 1)`) changes the decoded 4-bit weight (`dec 4 (xorOne (enc 4 1)) ≠ dec 4 (enc 4 1)`) and shifts the compiled affine output (`1 -> 0`, matching `test_resealed_bit_flip_really_changes_inference` where depth `2` drops to `1`!).
     (c) **Exact dyadic ties-to-even rounding drift on rotated weight:** Define exact integer ties-to-even rounding to nearest multiple of $2^{-k}$ (matching Python's dyadic PTQ) and prove constructively that applying it to a rational rotated weight (e.g., `3/5` quantized to 2-bit/4-bit dyadic grid `k/4`) incurs nonzero drift (`≠ 3/5`)!
3. **P2-2 (`w1_ws_compiler.py:51-52`):**
   - Replace `sum(map(mul, row, x), 0)` in `mv(a, x)` with `sum(a_ij * x_j for a_ij, x_j in zip(row, x, strict=True))` (or explicit length check raising `Rejected("W1_SHAPE")`) so unequal dimensions NEVER silently truncate! Add a unit test in `test_w1_ws_compiler.py` asserting unequal-dimension `mv` raises `ValueError`/`Rejected`.

## Strict Verification Requirements
- Pure-`Init` Lean `4.36.0` ONLY (`0` Mathlib, `0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `set_option`, `0` `partial`, `0` `import Lean`).
- EVERY theorem in `WSCompilerCert.lean` MUST have a 1-to-1 `#print axioms` entry in `VerifyAxioms.lean` outputting literal `does not depend on any axioms` (ZERO axioms!).
- Verify in a temp dir (`/tmp/w1_harden_verify_$$`, then remove temp dir!):
  - `PATH="$HOME/.elan/bin:$PATH" lake build` (`RC=0`, `0` warnings)
  - `PATH="$HOME/.elan/bin:$PATH" lake env lean VerifyAxioms.lean` (100% literal `[]`)
  - `PATH="$HOME/.elan/bin:$PATH" lake env leanchecker --fresh WSCompilerCert` (`RC=0`)
  - `PATH="$HOME/.elan/bin:$PATH" lake env leanchecker --fresh VerifyAxioms` (`RC=0`)
- Re-run `w1_ws_compiler.py --write-json w1_results.json` and verify `w1_ws_compiler.py --check` + `test_w1_ws_compiler.py` across ALL 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `0 B` stderr and identical SHA-256!
- Zero `.lake/`, zero `__pycache__/`, zero bare `assert`s, zero `/home/` strings, LF-only UTF-8.
