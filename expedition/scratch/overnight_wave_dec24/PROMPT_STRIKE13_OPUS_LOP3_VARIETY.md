ALETHEIA-SCOPE: pure-lean

# Pure Discrete Mathematics & Zero-Mathlib Lean 4 Discovery: Exact Algebraic Variety, Covering Radius, and Multi-Output Complexity of Depth-2 Three-Input Boolean Gate Circuits

You are working on a pure discrete mathematics and Boolean function complexity problem: characterizing the exact variety of 4-variable and 5-variable Boolean functions computable by circuits of arbitrary 3-input Boolean gates (`B_3`, all 256 functions `{0,1}^3 -> {0,1}`), discovering sharp combinatorial and Walsh-Hadamard obstructions, and proving the entire theory cleanly in zero-Mathlib Lean 4 (Lean 4.37.1, std-3 axioms only: `propext`, `Classical.choice`, `Quot.sound`, zero `sorry`, zero `native_decide`).

## Part 1: Exact Mathematical Investigation (Python Exhaustive Verification First)
Before writing any Lean files, write a fast, exact integer/bitmask Python discovery script (`discover_b3_variety.py`, exact integer arithmetic only, zero floating point) inside your working directory to exhaustively explore and verify every theorem candidate over all `65,536` four-variable Boolean functions (`{0,1}^4 -> {0,1}`) and targeted five-variable families:

1. **Exact Non-Disjoint Ashenhurst-Curtis Characterization of Depth-2 `B_3` Circuits on 4 Variables (`L_2(4)`):**
   - A 4-variable function `f : {0,1}^4 -> {0,1}` is in `L_2(4)` iff it can be expressed as `h(g(x_a, x_b, x_c), x_c, x_d)` for some 3-input Boolean functions `g, h : {0,1}^3 -> {0,1}` and some bijection `{a,b,c,d} = {0,1,2,3}` (equivalently, some ordered pair of distinct variables `(c, d)`). Note that any 1-gate (`L_1(4)`, depending on <= 3 variables) or constant function is a special case of `L_2(4)`.
   - **Characterization to prove and exhaustively cross-check across all 65,536 functions:**
     `f in L_2(4)` iff there exists an ordered pair `(c, d)` with `c != d` such that for BOTH `b in {0, 1}`, the 4-element fiber image `{(f|_{x_c=b, x_d=0}(x_a, x_b), f|_{x_c=b, x_d=1}(x_a, x_b)) : x_a, x_b in {0,1}} subset {0,1}^2` has cardinality `<= 2`.
   - Cross-check this algebraic criterion against brute-force enumeration of explicit `(g, h, c, d)` circuits on ALL `65,536` truth tables (must achieve 0 false positives and 0 false negatives).
   - Compute the **exact cardinality** `|L_0(4)|`, `|L_1(4)|`, `|L_2(4)|`, and `|L_3(4) \ L_2(4)|` (recall every 4-variable function is in `L_3(4)` by Shannon expansion around any variable `x_d`: `MUX(x_d, f|_{x_d=0}, f|_{x_d=1})`).
   - Compute the **exact breakdown** across:
     - all `222` NPN-equivalence classes of 4-variable Boolean functions,
     - all `16` symmetric 4-variable Boolean functions (`TH_k^4`, `EXACT_k^4`, `PARITY_4`, etc. — which ones lie in `L_2(4)` and which require exactly 3 gates?),
     - all `896` four-variable bent functions (exact count in `L_2(4)` vs requiring 3 gates, and WHY!).

2. **Exact Hamming Covering Radius `rho_2(4)` of `L_2(4)` in `{0,1}^{16}`:**
   - Compute `rho_2(4) = max_{f in {0,1}^{16}} min_{g in L_2(4)} d_H(f, g)` exhaustively over all `65,536` functions!
   - Also compute the exact distribution of distances `d(f, L_2(4)) = 0, 1, 2, ...` across all `65,536` functions.
   - Find the exact extremal witnesses `f*` attaining `rho_2(4)`, analyze their Algebraic Normal Form (ANF), Walsh-Hadamard spectrum, symmetry group, and minimum-cut fiber multiplicities, and prove WHY no function in `L_2(4)` can be closer than `rho_2(4)` (AND why every 4-variable function lies within `rho_2(4)` of `L_2(4)`!).

3. **Walsh-Hadamard Spectral / ANF Invariants & Honest Kill of Overclaims:**
   - Test whether `L_2(4)` admits clean Walsh-Hadamard spectral or ANF degree / autocorrelation invariants (e.g., spectral energy bounds, zero-count walls, parity/cubic constraints), and honestly report both sharp invariants that hold universally and naive spectral criteria that fail (with minimal counterexamples).

4. **Five-Variable Extension (`L_2(5)`) & Exact Multi-Output `B_3` Circuit Complexity of 4-Bit Arithmetic (`popcount_4` & `4:2` / `3-bit` carry-save):**
   - For `n = 5` variables, characterize disjoint 2-gate circuits `h(g(x_1,x_2,x_3), x_4, x_5)` via the exact `8 x 4` cofactor matrix row-diversity `<= 2` theorem, and find exact obstructions + covering-radius lower bounds!
   - For **multi-output** 4-variable `B_3` DAGs (where intermediate gate outputs may be shared across multiple output bits!), compute the **EXACT minimum number of `B_3` gates** for:
     - 4-bit popcount `(b_2, b_1, b_0)` (where `b_0 = parity`, `b_1 = s_2`, `b_2 = AND_4`),
     - 4-bit majority + parity pair `(TH_2^4, PARITY_4)` and `(TH_3^4, PARITY_4)`,
     - 3-input full-adder `(carry, sum)` vs 4-input `(c_out, sum)` pairs.
   - Prove BOTH the explicit optimal shared-gate `B_3` circuit (upper bound) AND the matching combinatorial lower bound (proving no strictly smaller `B_3` DAG can compute all outputs simultaneously!).

5. **Surprise-to-Operator Check:**
   - Whenever an exact number, bent-function split, covering radius, or shared-gate count surprises you, isolate the exact algebraic mechanism behind it and formalize that general theorem rather than settling for case checks.

## Part 2: Zero-Mathlib Lean 4 Formalization & PR to `Foundation-0/ramanujan`
Create a clean temporary git worktree off `origin/main` of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/ramanujan` at `/tmp/wt_strike13_lop3_variety` on a fresh branch `feat/b3-depth2-variety-lean`.

Build a self-contained zero-Mathlib Lean 4 library in `certificates/b3_depth2_variety/` (Lean `4.37.1`, matching the repo's Lean version; check existing `certificates/` layout first to match conventions cleanly without touching other folders):
- `lean-toolchain` (`leanprover/lean4:v4.37.1`)
- `lakefile.toml`
- `B3Variety.lean` (root module importing all submodules)
- Modular submodules covering:
  1. `B3Variety/Basic.lean`: 3-input Boolean gates (`B3`), 4-variable and 5-variable truth tables, exact Hamming distance, depth-1 / depth-2 / depth-3 `B_3` circuit evaluators, variable permutations / ordered cuts `(c, d)`.
  2. `B3Variety/AshenhurstCurtis.lean`: **GENERAL algebraic iff theorem** `mem_L2_4_iff_exists_cut_fiber_card_le_two` proving that `f in L_2(4)` iff some ordered cut `(c, d)` has fiber image cardinality `<= 2` for both `x_c = 0` and `x_c = 1`, PLUS universal 3-gate completeness `every_4var_in_L3_4` via Shannon expansion, PLUS general 5-variable disjoint characterization `mem_L2_5_disjoint_iff`.
  3. `B3Variety/SymmetricAndBent.lean`: Exact classification of all 16 four-variable symmetric functions (`TH_2^4`, `TH_3^4`, `EXACT_2^4`, etc. proved NOT in `L_2(4)` via fiber-cardinality obstruction; `PARITY_4`, `OR_4`, `AND_4`, etc. proved in `L_2(4)` with explicit circuits), PLUS the exact classification of 4-variable bent functions (including exact count in `L_2(4)` vs requiring 3 gates and structural proof!).
  4. `B3Variety/CoveringRadius.lean`: **EXACT covering radius theorem** for `L_2(4)` in `{0,1}^{16}`: proving BOTH the tight universal upper bound (every 4-variable function has distance `<= rho_2(4)` to `L_2(4)`) AND the matching sharp lower bound (explicit extremal witness `f*` proved to have Hamming distance `>= rho_2(4)` from EVERY function in `L_2(4)`!), PLUS the exact cardinalities `|L_1(4)|`, `|L_2(4)|`, and distance histogram verified cleanly without `native_decide`!
  5. `B3Variety/MultiOutputPopcount.lean`: Multi-output `B_3` DAG semantics, explicit optimal shared-gate `B_3` circuit for 4-bit popcount `(b_2, b_1, b_0)` (and/or threshold-parity pairs), AND rigorous formal lower-bound proof that no strictly smaller `B_3` DAG computes `(b_2, b_1, b_0)`!
  6. `B3Variety/SpectralObstruction.lean`: Exact Walsh-Hadamard transform over `Int`, Parseval identity on `{0,1}^4`, exact spectral invariants / obstructions of `L_2(4)`, and minimal counterexamples to naive spectral criteria.
  7. `Audit.lean`: Environment-level axiom audit verifying EVERY theorem in `B3Variety` uses ONLY `{propext, Classical.choice, Quot.sound}` (ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms) and reporting exact theorem & declaration counts.
  8. `README.md`: Plain-English, first-principles explanation first (accessible to a human mathematician or circuit designer without jargon), followed by exact theorem tables, verification commands, and scope/honest-boundary notes.
  9. `SHA256SUMS`: SHA-256 checksums for every file in `certificates/b3_depth2_variety/`.

## Strict Build, Verification, Hygiene, & PR Rules
1. **Lean Serialization Lock:** Wrap EVERY `lake build` and `leanchecker` command in `flock /tmp/aletheia_lean_build.lock ...`!
2. **Zero-Mathlib, Zero Warnings, Zero Cheating:**
   - `lake build` MUST pass with exit code 0 and **ZERO compiler warnings** (no unused variables, no deprecated tactics, no `sorry`).
   - Run `flock /tmp/aletheia_lean_build.lock "$HOME/.local/bin/leanchecker" --fresh B3Variety` — MUST exit `0`.
   - Run `Audit.lean` — MUST confirm ONLY standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`), 0 `sorry`, 0 `native_decide`.
   - **Planted Fault Tests (in temporary copy only, never committed):** Confirm that introducing a `sorry`, a custom `axiom`, `native_decide`, or a deliberately wrong constant (e.g., wrong `|L_2(4)|` or `rho_2(4) - 1`) causes either `lake build` or `Audit.lean` to FAIL cleanly.
   - Re-verify `sha256sum -c SHA256SUMS` from a **fresh clone** of your pushed commit!
3. **External Writing & Hygiene Gate (STRICT):**
   - Plain, direct, evidence-led British/neutral mathematical prose.
   - **ZERO** em dashes (`—`) anywhere in `README.md`, code comments, or PR body. Use commas, parentheses, colons, or periods instead.
   - **ZERO** internal project labels (`Strike`, `Round`, `Wave`, `LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Track S*`, `CS-*`).
   - **ZERO** local filesystem paths (`[REDACTED_SECRET:unix_home_path]`) or secrets anywhere in committed files or PR body.
   - **ZERO** model/vendor names in committed files or PR body.
4. **Push & Open PR + Clean Up Worktree:**
   - Push `feat/b3-depth2-variety-lean` to `origin` (`Foundation-0/ramanujan`) and open a PR using `gh pr create` with a clear plain-English title and body.
   - Delete `/tmp/wt_strike13_lop3_variety` cleanly (`git worktree remove --force /tmp/wt_strike13_lop3_variety`) after confirming the PR is `OPEN` and `MERGEABLE`.
5. **Deliverable Summary File (REQUIRED):**
   Write a concise summary (<= 35 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike13_b3_variety/SUMMARY_STRIKE13_LEAN.md`
   containing: PR URL, branch, commit SHA, exact `|L_1(4)|`, `|L_2(4)|`, NPN class counts, symmetric & bent breakdown, exact covering radius `rho_2(4)` and witness ANF, exact 4-bit popcount minimum `B_3` gate count, Lean theorem/declaration count, `leanchecker --fresh` RC, axiom audit result, planted fault test results, and key surprises discovered.
