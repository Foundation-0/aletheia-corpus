# Task: Strike 1 — Pure-Init Lean 4.36.0 World-Record Disproof of Find et al. Q1 (`|P|+|Q| = 148 < 154 < 157`, Minimal Prime `q = 149 < 157`) (`SumOrGap154Tighten.lean`)

## Working Directory & File Ownership
Work ONLY inside: `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike1_sum_or_gap/`
You may read `$HOME/Projects/expedition/studies/dec05-sum-or-gap-lean/SumOrGap.lean` strictly READ-ONLY for design inspiration, but remember we require **100% LITERAL `[]` AXIOMS** on EVERY public theorem (NO `propext`, NO `Quot.sound`, NO `Classical.choice`, NO `sorryAx`!), and do NOT modify anything outside `strike1_sum_or_gap/`.

Create these exact files inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike1_sum_or_gap/`:
1. `lean-toolchain` containing exactly `leanprover/lean4:v4.36.0` (LF-only)
2. `lake-manifest.json` containing exactly:
   ```json
   {"version": "1.1.0",
    "packagesDir": ".lake/packages",
    "packages": [],
    "lakeDir": ".lake"}
   ```
3. `lakefile.toml` containing:
   ```toml
   name = "f0_sum_or_gap_148"
   defaultTargets = ["SumOrGap154Tighten", "VerifyAxioms"]

   [[lean_lib]]
   name = "SumOrGap154Tighten"

   [[lean_lib]]
   name = "VerifyAxioms"
   ```
4. `SumOrGap154Tighten.lean` — Pure-`Init` Lean `4.36.0`, **ZERO `import`s**, **ZERO Mathlib**.
5. `VerifyAxioms.lean` — `import SumOrGap154Tighten` and `#print axioms <name>` for EVERY public theorem in `SumOrGap154Tighten.lean`!
6. `verify_sum_or_gap_tighten.py` — Pure Python 3 stdlib (`int` and `fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert`s, deterministic `--check` mode printing canonical sorted JSON to stdout with `0 B` stderr across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, plus >= 8 domain-valid R5 adversarial planted-fault controls raising named error codes).
7. `test_sum_or_gap_tighten.py` — Pure stdlib `unittest` suite (ZERO bare `assert`s, runs cleanly under isolated discovery across all 3 modes with `0 B` stderr).

## STRICT Pure-Init Lean 4.36.0 & Audit-Check Rules (MANDATORY — FAIL-CLOSED)
- **LITERAL `[]` AXIOMS ON EVERY PUBLIC THEOREM!** Every single `#print axioms` line in `VerifyAxioms.lean` MUST print `does not depend on any axioms` (NOT even `propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`!).
  - Avoid `Quot`, `funext`, `simp`, `dsimp`, and `omega` if `omega` pulls in `propext` (verify live with `lake env lean VerifyAxioms.lean`!). Use constructive `Nat`/`Int`/`Bool`/`List` recursors, `rw`, `calc`, `cases`, `induction`, `rfl`, `congrArg`, `Nat.*`, `Int.*`, and `decide` on decidable concrete propositions ONLY when `#print axioms` confirms `does not depend on any axioms`!
- **BANNED TOKENS (fail audit-check):** ZERO `simp`, ZERO `dsimp`, ZERO `set_option`, ZERO `variable`, ZERO `include`, ZERO `attribute`, ZERO `instance`, ZERO `export`, ZERO `opaque`, ZERO `elab`, ZERO `syntax`, ZERO `unsafe`, ZERO `native_decide`, ZERO `sorry`, ZERO `admit`, ZERO `let`/`have`/`suffices`/`open` inside theorem signatures!
- ZERO `/home/` literal paths anywhere in any file. LF-only line endings.
- Leave ZERO `.lake/` directories and ZERO `__pycache__/` directories when done!

## Exact New World-Record 24-Rectangle Disjoint Partition of `WATSON_B ⊗ WATSON_B` (`|P| = 63, |Q| = 85, |P| + |Q| = 148 < 154 < 157`)
Watson `5 x 5` matrix `watsonB` (`15` ones, top `4 x 5` is `K_4 \ {(2,3)}` incidence, row `4` is all ones):
- Row 0: `[1, 0, 1, 1, 0]`
- Row 1: `[1, 1, 0, 0, 1]`
- Row 2: `[0, 1, 1, 0, 0]`
- Row 3: `[0, 0, 0, 1, 1]`
- Row 4: `[1, 1, 1, 1, 1]`

New world-record `24`-rectangle disjoint partition of `watsonB ⊗ watsonB` (`25 x 25`, `225` ones, `400` zeros, `0` overlaps, `|P| = 63`, `|Q| = 85`, `|P| + |Q| = 148`!):
```
1.  rows = [0, 4, 5, 20],          cols = [0, 2, 3]
2.  rows = [0, 4, 10, 14, 20],     cols = [10, 12, 13]
3.  rows = [0, 4, 15, 20],         cols = [15, 17, 18]
4.  rows = [1, 4, 21],             cols = [1, 4, 11, 14, 16, 19]
5.  rows = [1, 24],                cols = [0, 10, 15]
6.  rows = [2, 9],                 cols = [1, 2]
7.  rows = [2, 22, 24],            cols = [11, 12, 16, 17]
8.  rows = [3, 9],                 cols = [3, 4]
9.  rows = [3, 23, 24],            cols = [13, 14, 18, 19]
10. rows = [5, 9, 10, 14, 20],     cols = [5, 7, 8]
11. rows = [5, 9, 15, 20],         cols = [20, 22, 23]
12. rows = [6],                    cols = [1, 4]
13. rows = [6, 9, 21],             cols = [0, 6, 9, 21, 24]
14. rows = [6, 24],                cols = [5, 20]
15. rows = [7, 22, 24],            cols = [1, 2, 6, 7, 21, 22]
16. rows = [8, 23, 24],            cols = [3, 4, 8, 9, 23, 24]
17. rows = [11, 14],               cols = [6, 9, 11, 14]
18. rows = [11, 21],               cols = [5, 10]
19. rows = [12],                   cols = [6, 7, 11, 12]
20. rows = [13],                   cols = [8, 9, 13, 14]
21. rows = [16],                   cols = [16, 19, 21, 24]
22. rows = [16, 19, 21],           cols = [15, 20]
23. rows = [17, 19],               cols = [16, 17, 21, 22]
24. rows = [18, 19],               cols = [18, 19, 23, 24]
```
Check: sum of row lengths `= 4+5+4+3+2+2+3+2+3+5+4+1+3+2+3+3+2+2+1+1+1+3+2+2 = 63 = |P|`; sum of col lengths `= 3+3+3+6+3+2+4+2+4+3+3+2+5+2+6+6+4+2+4+4+4+2+4+4 = 85 = |Q|`; `|P| + |Q| = 148`! Sum of areas `= 12+15+12+18+6+4+12+4+12+15+12+2+15+4+18+18+8+4+4+4+4+6+8+8 = 225`!

## Mathematical Scope to Formalize in `SumOrGap154Tighten.lean` (aim for 65–100+ clean theorems, ALL literal `[]` axioms!)
Prove END-TO-END in Pure-`Init` Lean `4.36.0` (`literal []` axioms!):
1. **Matrix, Kronecker, `K_{2,2}`-Free & Disjoint Rectangle Partition Foundations:**
   - Explicit `Bool`/`Nat` matrix definitions (`watsonB`, `watsonT`, `kron`, `matWeight`, `IsK22Free`, `Rect`, `IsDisjointRectPartition`, `rectPWeight`, `rectQWeight`).
   - Exact `watsonB` properties: `watsonB_weight = 15`, `watsonBB_weight = 225`, `watsonT_k22_free`, `watsonT_left4_det = 2`, `watsonB_row_sum_eq_two_row4`.
   - Exact **`rank_SUM(watsonB) = 5`** proof (`watsonB_rank_sum_le_5` via 5-column partition AND `watsonB_no_4_partition` proving NO 4-rectangle disjoint partition of `watsonB` exists — via constructive rank/kernel obstruction OR exhaustive finite check over all `81` nonempty all-1 rectangles of `watsonB`, whichever stays 100% literal `[]` axioms and compiles in < 5s!).
2. **Kernel Certification of the New World-Record `|P| + |Q| = 148` 24-Rectangle Disjoint Partition:**
   - `watsonBB_rects24_len : watsonBB_rects24.length = 24`
   - `watsonBB_rects24_P_weight : rectPWeight watsonBB_rects24 = 63`
   - `watsonBB_rects24_Q_weight : rectQWeight watsonBB_rects24 = 85`
   - `watsonBB_rects24_PQ_sum : rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24 = 148`
   - `watsonBB_rects24_strictly_below_154 : 148 < 154` and `148 < 157` (saving 6 wires/N vs `154`, 9 wires/N vs `157`!)
   - `watsonBB_rects24_valid_partition`: exact kernel proof that for EVERY `(i, j) ∈ Fin 25 × Fin 25`, the exact sum of indicator functions over the `24` rectangles equals `watsonBB i j` (`0` missed ones, `0` covered zeros, `0` overlaps — exact integer matrix equality `P * Q^T = watsonB ⊗ watsonB`)!
   - `watsonBB_rects24_area_sum : areaSum watsonBB_rects24 = 225`.
3. **Constructive Projective Plane `PG(2, p)` & Primality of `q = 149` (SHATTERING the `q = 157` Prime Barrier!):**
   - Constructive primality `NatPrime p`, certifying `prime_149 : NatPrime 149`, `prime_151 : NatPrime 151`, `prime_157 : NatPrime 157`, and `not_prime_power_148` (`148 = 4 * 37`, not a prime power, so `q = 149` is the EXACT minimal prime-power crossover for `|P| + |Q| = 148`!).
   - Constructive `PG(2, p)` incidence matrix `pg2Mat p` on `pg2Size p = p^2 + p + 1` points/lines with exact universal theorems (for all primes `p`): `pg2Mat_symm`, `pg2Mat_k22_free` (via Bézout/extended GCD mod `p`), `pg2Mat_row_weight = p + 1`, `pg2Mat_col_weight = p + 1`, `pg2Mat_weight = (p + 1) * pg2Size p`!
   - Certified `q = 149` parameters: `pg2Size 149 = 22351`, `5 * pg2Size 149 = 111755`, `pg2Weight 149 = 3352650`.
4. **Constructive `SUM`-Circuit Model, Cylinder-Cut Lower Bound, 3-Layer DAG Upper Bound & Universal `q >= 148` / `q = 149` Disproofs of Find et al. Q1:**
   - Acyclic `SumCircuit` model with exact path count `pathCount`, `ComputesSum`, constructive cylinder-cut lower bound (`r * matWeight H ≤ C.wires` when `H` is `K_{2,2}`-free and `rank_SUM(B) ≥ r`), and constructive 3-layer DAG `threeLayerDAG` realizing `(P ⊗ I_N)(I_24 ⊗ H)(Q^T ⊗ I_N)` with `wires = 24 * matWeight H + 148 * N`!
   - **Universal disproof for ALL primes `q >= 148`:**
     - `find_q1_148_unequal_disproof`: `C_BA.wires + (q - 147) * N ≤ 5 * C_A.wires` (strictly `<` for every `q ≥ 148`!)
     - `find_q1_148_equal_disproof`: `C_eq.wires + (q - 147) * N^2 ≤ 5 * N * C_A.wires` (strictly `<` for every `q ≥ 148`!)
     - `crossover_sharp_148`: exact tie at `q = 147` (`24 * 148 + 148 = 3700 = 25 * 148`) and strict separation at `q = 148` (`24 * 149 + 148 = 3724 < 3725 = 25 * 149`)!
   - **Certified World-Record `q = 149` Integer Separation (`N = 22,351`, `|H_149| = 3,352,650`, `111,755 x 111,755`):**
     - Unequal: `83,771,548 < 83,816,250`, strict gap **`44,702 = 2 * N_149`**, exact ratio `1874 / 1875`!
     - Equal: `1,872,377,769,348 < 1,873,376,903,750`, strict gap **`999,134,402 = 2 * N_149^2`**, exact ratio `1874 / 1875`!
   - **Certified Improved `q = 157` Integer Separation (`N = 24,807`, `|H_157| = 3,919,506`):**
     - Unequal: `97,739,580 < 97,987,650`, strict gap **`248,070 = 10 * N_157`** (`10x` larger than reference `157` gap `24,807`, `2.5x` larger than `154` gap `99,228`!), exact ratio `394 / 395`!
     - Equal: `2,424,625,761,060 < 2,430,779,633,550`, strict gap **`6,153,872,490 = 10 * N_157^2`**!
   - **Asymptotic `24/25` Squeeze Theorem** for all primes `q >= 149`!

## Verification Checklist Before Finishing
1. Run `lake build` in `strike1_sum_or_gap/` -> MUST be `RC=0` with `0` warnings.
2. Run `lake env lean VerifyAxioms.lean` -> confirm EVERY public theorem prints `does not depend on any axioms` (100% literal `[]`, 0 `propext`, 0 `Quot.sound`, 0 `Classical.choice`, 0 `sorryAx`). Save output to `axioms.log`.
3. Run `$HOME/.local/bin/leanchecker --fresh SumOrGap154Tighten` and `$HOME/.local/bin/leanchecker --fresh VerifyAxioms` (inside `lake env`) -> BOTH MUST be `RC=0`!
4. Run `verify_sum_or_gap_tighten.py --check` in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> verify bit-exact SHA-256 parity and `0 B` stderr (independently verify `P * Q^T = B ⊗ B`, `|P|=63, |Q|=85, |P|+|Q|=148`, `rank_SUM(B) = 5` exact-cover DFS, `PG(2, q)` for `q in {2,3,5,7,149,157}`, explicit 3-layer DAG DP for `q in {2,3}`, `q=149` & `q=157` exact integer bounds, and `>= 8` R5 controls!).
5. Run `test_sum_or_gap_tighten.py` via isolated unittest discovery across all 3 modes -> verify `100%` PASS and `0 B` stderr.
6. Remove `.lake/` and any `__pycache__/` before exiting!
7. Write a concise summary receipt to `$HOME/Projects/expedition/scratch/STRIKE1_SUMORGAP_DEVIN_RECEIPT.md`.
