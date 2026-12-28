You are a pure-mathematics and formal-verification researcher working strictly on 100% pure combinatorics, coding theory over GF(2)[t]/(t^P - 1), and Lean 4.37.1 (`Init`-only) verification.

Working directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance
Create this directory and keep ALL outputs, code, proofs, data, and `deliverable/` inside it.

### Single Focused Pure-Math Frontier Goal
Our previous pure-math study (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math`, inspect its `OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md`, `qc_core.py`, `b2_escape_search.py`, and `results/`) proved in Lean that the two-block weight-8 cofactor wall `d <= 24` is a false bedrock of the `J_{3x8}` support, and discovered the UNIQUE optimal `4x10` row-weight-8 support (pair-deleted `4x10`, where row `i` is zero on column pair `(2i, 2i+1)`), which raises the permanent cofactor ceiling from `24` to **`40`** (`ceiling_4x10`, family ceiling `kd^2/n <= 2*40^2/10 = 320` for `k = 2P`), together with an explicit 19-parameter homogeneous integer linear family isotropic for every circulant size `P`, including a `P = 127` (`[[1270, 254]]`) witness with least nonzero cofactor weight `36 / 36`.

**HOWEVER**, the previous study stopped at cofactor ceilings and left the decisive mathematical falsifier completely open:
> What is the **TRUE minimum distance** `d = min(d_X, d_Z)` of the pair-deleted `4x10` `w=8` CSS family? Does this family ACTUALLY escape `d <= 24` (producing a genuinely certified `w=8` CSS code with `d >= 25` — ideally `d >= 26..36` at `n = 10P <= 1000`, i.e., `P <= 100` where `kd^2/n = 0.2 * d^2 >= 125..259`, OR at `P = 127`!), **OR** does there exist a hidden **non-cofactor algebraic low-weight logical obstruction** (e.g., 2-row/3-row syzygy, sub-block cancellation, or binomial-identity kernel element of weight `<= 24`) that forces a tighter true-distance ceiling?!

### Execution Plan (Single Track — Finish Cleanly in One Shot!)
1. **Inspect `opus56_v23_pure_math` witnesses first (`P=61` and `P=127`):**
   - Load the exact `A` and `h` matrices from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/results/` and verify their GF(2) CSS orthogonality `H_X H_Z^T = 0`, exact dimension `k`, and row/column weights (`w_X = 8, w_Z = 8`).
   - Run an algebraic AND computational low-weight logical hunt on `P=61` (`n=610, k=122`) and `P=127` (`n=1270, k=254`):
     - Build a fast, clean **C++17** (`-O3`, zero `cpp/int-overflow` hazards — cast indices to `size_t`/`uint64_t`!) exact-syndrome & low-weight-logical finder using:
       (a) **Algebraic syzygy taxonomy:** systematically test ALL minimal support subsets `J` of size `2, 3, 4, 5` (especially 2-row, 3-row, and 4-row submatrices, pair-column cancellations, and polynomial `gcd`/binomial-kernel relations in `GF(2)[t]/(t^P - 1)`!),
       (b) **Multi-method randomized Information-Set Decoding (ISD / Stern / Leon / Dumer-style + random GF(2) RREF column-pivoting over hundreds of random permutations)** in C++ (fast bitset `uint64_t` rows, `OMP_NUM_THREADS=2` or single-threaded fast SIMD-friendly loops) to establish tight empirical upper bounds `d_ub` on BOTH `d_X` and `d_Z`,
       (c) **Exact minimum-distance certification** where feasible (or exact lower-bound proofs on small `P` / algebraic syzygy lower bounds + ILP/SAT/branch-and-bound if exact solver is available or fast C++ branch-and-bound on small `P`, AND exact check of all weight `<= w_0` patterns in structured subfamilies).
2. **Branch on the Mathematical Truth (Law 2 + Law 3 + Law 4):**
   - **Case 1 (Hidden Non-Cofactor Obstruction Discovered!):** If `P=61` or `P=127` (or the entire 19-parameter matching family!) has a systematic non-cofactor logical of weight `<= 24` (say weight 12, 16, 18, 20, or 24 from a `3x4` or `4x5` polynomial relation or matching-induced degeneracy!):
     - Isolate the EXACT algebraic identity producing that non-cofactor logical!
     - Test whether it is an artifact of the **particular 19-parameter matching ansatz** (Law 2 Steelman!) vs an invariant of **ALL** pair-deleted `4x10` abelian lifts!
     - If it is an artifact of the matching ansatz, **REPAIR THE ANSATZ** (e.g., break the forced `2x2` matching cancellations via alternative pairings, non-pair-swapped `pi`, or non-monomial / 2-term entries if needed — staying strictly `w=8` CSS!) and test whether the repaired family escapes `d <= 24`!
     - Prove the exact algebraic obstruction (and/or repaired escape) in `Init`-only Lean 4.37.1!
   - **Case 2 (Genuine `d >= 25` Escape Achieved!):** If the 19-parameter family (or a repaired `4x10` `w=8` family) genuinely escapes `d <= 24`:
     - Search across primes / odd integers `P in [37, 100]` (`n = 10P <= 1000`, plus `P = 127`) to find the highest-`kd^2/n` `w=8` CSS witnesses with NO logical below `d >= 26` (or higher!) under aggressive multi-seed C++ ISD + algebraic syzygy sweeps (`>= 10,000` random RREF/Stern trials per candidate + exact algebraic syzygy enumeration + exact lower-bound / distance proof where possible!).
     - Clearly distinguish **PROVEN EXACT distance** (with certificate!) vs **UPPER BOUND from `M` trials of ISD/Stern** (Law 4 HONESTY — NEVER claim exact distance without an exact certificate!).
     - Save full machine-readable witness JSON(s) (`H_X`, `H_Z`, `P`, `A`, `h`, exact ranks, verified logical witnesses of weight `d_ub`, and complete algebra) in `results/`.
3. **Formalize Core Exact Theorems in Lean 4.37.1 (`Init`-only, ZERO `sorry`, ZERO custom `axiom`, ZERO Mathlib):**
   - Put Lean project in `lean/` (using the exact `lakefile.toml` / `lean-toolchain` pattern from `opus56_v23_pure_math` — `leanprover/lean4:v4.37.1`, `Init`-only!).
   - Formalize the exact new theorems discovered in Steps 1-2 (e.g., exact non-cofactor syzygy theorem / matching-cancellation identity / repaired-family orthogonality & ceiling theorem / finite-ring polynomial orthogonality & distance/weight certificates).
   - Verify EVERY compiled module with `lake build` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (`RC=0`, `0` sorry, `0` custom axioms, check `#print axioms`).
4. **Deliverable Hygiene & Receipts:**
   - Python R4 hygiene: ZERO bare `assert` statements in any `.py` file; verify every Python script passes under `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - C++ CodeQL hygiene: cast every index multiplication to `size_t`/`uint64_t` (ZERO `cpp/int-overflow` hazards); compile with `-O3 -Wall -Wextra -Werror`.
   - Create `deliverable/` with clean self-contained `README.md`, code, `lean/`, `results/`, `reproduce.sh`, and `SHA256SUMS` (with ZERO `/home/` paths, ZERO secrets, ZERO model/vendor/CLI names, ZERO internal IDs like `V22`/`V23`/`V25`/`OPUS56`/`LPI-*`/`SOP-*`/`Track S*`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0 failures, 0 warnings`)!
   - Write comprehensive final report at:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/OPUS56_V25_4X10_EXACT_DIST_REPORT.md`
     including exact tables, honest Law-4 scope & novelty tags (`N0`/`N1`/`N2`), T1-T4 false-bedrock peel, Lean module & axiom audit, and `SHA256SUMS` verification receipt!

Resource constraints:
- `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.
- Cap individual heavy search subprocesses cleanly (`<= 120s` per run) so you finish well inside the 1800s budget with full Lean verification and `SHA256SUMS` complete!
