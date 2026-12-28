# LOCAL43 — Permutation Arrays M(n, d) General-Distance & Infinite-Family Breakthrough

You are a frontier combinatorial design / coding-theory mathematician and C++17 / Lean 4.37.1 engineer.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_permutation_arrays_general_d/`
with final clean release inside `deliverable/`. Do NOT touch any file outside your workspace.
**Environment rules:** `CUDA_VISIBLE_DEVICES=""` (GPU is paused), `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.

## Mission: Generalize Our +5,111 Affine-Plane Shift Breakthrough to General Distance `d = n-2, n-3, n-4` & Infinite Families
In two earlier verified studies (zero overlap with your targets!), we certified 32 records for `M(n, n-1)` (`n = 51..540`, gains up to `+5,111` at `M(534,533) >= 11,621`) and the affine-plane insertion theorem `M(q^2+r, q^2+r-1) >= (q-1)(q^2-1) + r`.

Now break open the **MUCH WIDER, MASSIVE-GAP GENERAL-DISTANCE FRONTIER**:
1. **General Distance `M(n, d)` for `d = n - 2, n - 3, n - 4` (and smaller `n = 10..80`!):**
   - Published tables (Chu–Colbourn–Dukes 2004, Smith–Montemanni 2012, Bereg–Levy–Sudborough 2018–2025, `M(n, d)` benchmark tables) have HUGE gaps for `d = n - 2`, `d = n - 3`, `d = n - 4` (e.g., `M(n, n-2)` for `n = 12..100`, `M(n, n-3)` for `n = 12..80`, `M(q^k + r, q^k + r - s)` via sharply 2-transitive / 3-transitive groups `PGL(2, q)`, `PSL(2, q)`, `AGL(1, q)`, `AGL(2, q)`, Mathieu groups, partition-and-extension, parallel contraction, coset-union + C++17 exact orbit search!).
   - Beat published lower bounds on **20+ strictly untouched `(n, d)` cells** (ZERO overlap with our earlier `M(n, n-1)` cells in `n = 51..540`!).
2. **Prove an Explicit Infinite-Family General-Distance Theorem in `Init`-Only Lean 4.37.1:**
   - Formally prove a **genuine parametric infinite-family lower bound** for `M(n, d)` (for example, exact general contraction/extension/partition-and-extension theorems over finite affine/projective groups `PGL(2, q)` / `AGL(1, q)` for `d = n-2` or `d = n-3`, giving exact closed-form bounds valid for ALL prime powers `q` and offsets `r`, NOT just finite instances!) in `Init`-only Lean 4.37.1 with ZERO custom axioms!

## Exact Verification & Deliverable Requirements (Zero Shortcuts)
1. **Exact All-Pairs Hamming Distance Verification:** Every finite array witness must be verified exhaustively (all `M` rows are genuine permutations of `{0, ..., n-1}`, and all `M(M-1)/2` unordered pairs satisfy exact Hamming distance `>= d`) via BOTH a compiled C++17 verifier (`-Wall -Wextra -Werror`) AND an independent 3-mode Python oracle (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) plus negative tamper-rejection tests!
2. **Lean 4.37.1 Zero-Axiom Certification:** `lean-toolchain` = `leanprover/lean4:v4.37.1`, `import Init` ONLY (no Mathlib, zero `sorry`, zero custom axioms). Prove BOTH the infinite-family theorem(s) AND finite certified records; check with `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (NEVER run bare `leanchecker` or `--help`/`--version`!).
3. **Honest Baseline Table:** Cite exact published prior bounds (Chu–Colbourn–Dukes, Smith–Montemanni, Bereg–Sudborough, or Bereg's online PA table) with honest dates and exact `+delta` gains; never overclaim!
4. **Hygiene & Receipt:**
   - Remove `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` from `deliverable/` BEFORE generating `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
   - Clean `deliverable/README.md` passing `verify_apros_gate.py deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names, zero em dashes).
   - Write concise receipt (<=40 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_permutation_arrays_general_d/ASTRA_LOCAL43_RECEIPT.md`.
