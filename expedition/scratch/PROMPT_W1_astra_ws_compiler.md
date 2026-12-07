# Mission W1: Exact Weight-Space Compiler Compatible with `SiliQuant v5` / `EKA-1` / `HBRI`

You are operating as `GPT-6.2 Astra` + `SWE-2.1` (`fusion`) inside `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.

## Strict Constraints (Fail-Closed)
- **EXCLUSIVE FILE OWNERSHIP (create/edit ONLY these files in CWD):**
  - `w1_ws_compiler.py`
  - `test_w1_ws_compiler.py`
  - `WSCompilerCert.lean`
  - `VerifyAxioms.lean`
  - `lakefile.toml`
  - `lean-toolchain`
  - `lake-manifest.json`
  - `w1_results.json`
  - DO NOT touch any `w2_*`, `w3_*`, or `HALO_*` files!
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`), `<500 MiB` RAM, `$0.00` spend.**
- **Zero bare `assert` statements** anywhere in Python code (use explicit `if not cond: raise ValueError(...)` or `require_ok(...)` in scripts, and `self.assertEqual` / `self.assertTrue` inside `unittest.TestCase`).
- **Zero host-path literals** (NEVER write `[REDACTED_SECRET:unix_home_path]` anywhere in code, comments, JSON, or Lean files; use relative paths or `$HOME` in docs).
- **No `__pycache__`, no `.pyc`, no `.lake` left behind in the study directory** (if you run `lake build` to verify Lean, either run it in an isolated `/tmp/w1_lean_check_$$` temp copy or delete `.lake` right after verifying with `lake env leanchecker --fresh`). Use `$HOME/.elan/bin/lake` and `$HOME/.elan/bin/leanchecker` if not in default `PATH`.
- **LF line endings only** (`\n`, zero `\r`).
- **`3x -I` bit-exact determinism**: running `w1_ws_compiler.py --check` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (using `$HOME/.venvs/aletheia-gpu/bin/python3` or pure stdlib `python3`) MUST produce `0 B` stderr and **bit-identical** canonical JSON output matching `w1_results.json`.
- **`test_w1_ws_compiler.py`** MUST run cleanly standalone under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (load `w1_ws_compiler.py` via `importlib.util.spec_from_file_location` with `sys.modules[name] = mod` BEFORE `exec_module`, so `-I` works with zero `PYTHONPATH`!).

## Scientific & Mathematical Objective
Design, derive exact algebraic invariants for, and implement a **zero-gradient Weight-Space Compiler** (`w1_ws_compiler.py`) that compiles a non-trivial algorithmic circuit directly into **quantized low-bit Transformer / absorbed-MLA + Sparse MoE + HBRI-protected weights** compatible with `SiliQuant v5` / `EKA-1` and `HBRI`:

1. **Compiled Circuit Specification (Non-Trivial & Zero Gradient Descent):**
   Compile a finite-state discrete algorithmic verifier circuit combining ALL four components cleanly in exact integer/dyadic low-bit weights:
   - **Component A (Quantized Low-Bit State Machine & Threshold/Parity Circuit):** Compiles an arbitrary parameterized specification (e.g., exact running parity + bounded balanced-bracket / signed threshold counter + exact token-class transition automaton over variable sequence lengths `L in [1, 64]`, supporting sign flips and boundary lengths) directly into **4-bit signed integer weights** (`w in [-7, 7]`) and **2-bit ternary/signed weights** (`w in {-1, 0, 1}` or `{-2, -1, 0, 1}`) paired with **exact power-of-2 / dyadic block scales** (`SiliQuant v5`-compatible symmetric integer packing with explicit block scales, exact bit-packing/unpacking roundtrip verification!).
   - **Component B (Absorbed-MLA Bilinear Equivalence — `EKA-1` `.slqw v5` Invariant):** Implement a compiled low-rank Multi-Head Latent Attention (`MLA`) projection ($d_{\text{model}} \to d_c \to d_h$, with `d_c < d_model`) where the compressed KV latent cache stores $c_t = W_{KV}^{\text{down}} x_t$ and the **absorbed query-key bilinear kernel** $(W_Q^\top W_K^{\text{up}})$ executes in exact low-bit integer/rational arithmetic with **identically `0` discrepancy** vs the unabsorbed full-rank attention matrix!
   - **Component C (Exact Sparse MoE Expert Dispatch — `EKA-1` FP32/Exact Router Promotion):** Compile a deterministic Top-1/Top-2 MoE router whose weights preserve exact routing decisions (matching `EKA-1`'s lossless router invariant) and route tokens to specialized 2-bit/4-bit quantized FFN experts computing exact gated threshold/ReLU/SwiGLU-piecewise-linear updates without quantization drift.
   - **Component D (`HBRI` Read-Observability & Copy-on-Write `CSR` Zero-Spillover Non-Interference):**
     - Partition the residual stream into observable subspace $S_{\text{obs}} = \operatorname{Im}(\Omega_{\text{read}})$ and orthogonal read-null nuisance subspace $S_{\text{null}} = \ker(\Omega_{\text{read}})$ (`Omega_read @ n = 0`).
     - Compile all readout/attention/MoE weights so that adding arbitrary adversarial nuisance vectors $n \in \ker(\Omega_{\text{read}})$ (scaled up to `10,000x`!) leaves compiled circuit outputs **identically unchanged (`0` error)**.
     - Couple an externalized copy-on-write `CSR` mutable rule/entity lookup bus so mutating 1 entity's rule produces **`0/M` collateral spillover** on all unedited entities, contrasted directly against a dense rank-1/ridge weight patch null which suffers dense spillover (`> 0/M` flips)!

2. **Independent 0-Shared-Code Reference Oracle & Falsifiable Stage-1 Kill Gates:**
   - Implement a **completely independent** reference oracle (`exact_reference_oracle`) using pure `fractions.Fraction` / `int` algorithmic execution (ZERO shared weight tensors, ZERO shared matrix routines with the compiled quantized transformer!).
   - **`KG-W1-1` (OOD Exact Match):** `100.0%` exact match (`0` mismatches) across **`>= 1,200` held-out OOD inputs** (covering lengths `1..64`, boundary empty/max-depth/overflow-edge sequences, sign flips, adversarial alternating patterns, and `10,000x` read-null nuisance injections) between the compiled quantized low-bit transformer (after full `.slqw`-style bit-packing -> unpacking!) and the independent exact oracle, plus `0` absorbed-vs-unabsorbed MLA error and `0/M` CSR spillover!
   - **`KG-W1-2` (Separation vs Nulls):** Demonstrate decisive quantitative separation against:
     1. **Matched Random-Weight Null** (same shapes, bit-width distribution, and block scales, drawn from deterministic PRNG across held-out seeds),
     2. **Naive Post-Hoc PTQ Null** (take a mathematically equivalent continuously rotated float circuit — e.g., an orthogonal rotation of the exact circuit — and apply naive post-hoc symmetric 2-bit/4-bit quantization; show it suffers severe quantization drift and collapses accuracy far below `100%`!),
     3. **Dense Rank-1 Patch Spillover Null** (updating one entity via dense weight patch causes nonzero spillover vs `0` for CSR-coupled compiled weights).
   - **`KG-W1-3` (R5 Negative Controls — Fail-Closed):** Run at least `6` domain-valid R5 negative controls where deliberate corruption MUST fail the verifier with distinct named error codes:
     1. Single-bit flip in packed 4-bit/2-bit weights,
     2. Corrupted block scale (e.g., off-by-1 exponent / scale zeroing),
     3. Corrupted MLA absorption factor breaking absorbed-vs-unabsorbed equivalence,
     4. Broken HBRI read-null orthogonality (injecting nonzero coupling into `ker(Omega_read)`),
     5. Broken CSR non-interference (mutating an unedited entity's CSR slot),
     6. Tampered/truncated `.slqw`-style weight packet checksum / invalid nibble range.
   - **`KG-W1-4` (Pure-`Init` Lean `4.36.0` Certificate):**
     - Create `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml` (`name = "WSCompilerCert"`, `defaultTargets = ["WSCompilerCert", "VerifyAxioms"]`, zero external packages), `lake-manifest.json` (`"packages": []`), `WSCompilerCert.lean`, and `VerifyAxioms.lean`.
     - **CRITICAL LEAN HYGIENE:** Pure-`Init` ONLY (`0` Mathlib, `0` external deps, `0` `import Lean*`, `0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `set_option`, `0` `partial`, `0` `Grind.BVDecide`). Every single theorem in `WSCompilerCert.lean` MUST appear in `VerifyAxioms.lean` with `#print axioms ...`, and EVERY `#print axioms` output MUST literally say `does not depend on any axioms` (literal `[]` — not even `propext`, `Classical.choice`, or `Quot.sound`!).
     - Prove genuinely substantive, universally quantified algebraic theorems (NOT just trivial `rfl` constants — use parametric integer/list/vector proofs over `Int`/`Nat` + concrete witnesses):
       1. Exact 2-bit/4-bit signed integer quantization & dyadic scale roundtrip invariance (`dequant (quant w) = w` for all bounded integer weights `w` in `[-7, 7]` / `[-1, 1]`).
       2. Exact absorbed-MLA bilinear identity: for arbitrary vectors/matrices over `Int`, `(W_Q * q) · (W_K_up * (W_KV_down * k)) = ((W_K_up^T * W_Q) * q) · (W_KV_down * k)` (exact bilinear associativity / transposition soundness over arbitrary integer inputs!).
       3. Exact HBRI read-null invariance: if a compiled weight operator factors through the observable subspace projector (annihilating every `n` with `Pi_obs n = 0`), then adding ANY `n` in `ker(Pi_obs)` leaves the readout strictly unchanged (`W (x + n) = W x`).
       4. Exact compiled discrete parity / threshold state-machine transition soundness: universally quantified inductive theorem proving the compiled integer affine+ReLU/threshold step computes exact parity/counter transitions over arbitrary input token lists `List Int` (inductive proof over `List`, not just finite enumeration!).
       5. Exact CSR copy-on-write zero-spillover theorem: updating CSR entry `target` leaves EVERY unedited entry `j != target` identically unchanged (`lookup (update csr target v) j = lookup csr j` for all `j != target`).
       6. Non-vacuous negative separation witness: prove constructively that naive integer rounding/truncation of a rotated weight breaks exactness (nonzero quantization drift `!= 0`) and that a single-bit flip changes the compiled output!

## Verification Before Finishing
Before finishing your turn, run ALL of these checks and make sure EVERY ONE passes with `RC=0`:
1. Run `w1_ws_compiler.py --write-json w1_results.json` and then `w1_ws_compiler.py --check` under ALL THREE isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) using `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, verifying `0 B` stderr and identical SHA-256 across all 3 runs.
2. Run `test_w1_ws_compiler.py -v` under ALL THREE isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. Verify `WSCompilerCert.lean` and `VerifyAxioms.lean` in an isolated temp dir copy (e.g., `/tmp/w1_lean_verify_$$`):
   - `PATH="$HOME/.elan/bin:$PATH" lake build` (`RC=0`, `0` warnings)
   - `PATH="$HOME/.elan/bin:$PATH" lake env lean VerifyAxioms.lean` (EVERY theorem prints `does not depend on any axioms`)
   - `PATH="$HOME/.elan/bin:$PATH" lake env leanchecker --fresh WSCompilerCert` (`RC=0`)
   - `PATH="$HOME/.elan/bin:$PATH" lake env leanchecker --fresh VerifyAxioms` (`RC=0`)
   - Remove the temp dir afterwards and ensure ZERO `.lake/` or `__pycache__/` exists in `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.
4. Confirm zero bare `assert`s and zero `/home/` strings in all W1 files.
5. Output a concise factual summary of theorems proved, kill-gate metrics vs nulls, R5 controls, and file SHA-256s.
