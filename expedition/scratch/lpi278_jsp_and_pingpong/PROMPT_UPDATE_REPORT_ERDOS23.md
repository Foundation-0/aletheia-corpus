# Apply Referee P1/P2 Tightening & Document `Erdos23EndToEnd.lean` in `REPORT_ERDOS23.md` + Write `SOP27_WHY_PEEL_ERDOS23.md`

Context: In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/`, `Erdos23EndToEnd.lean` (`310,890 B`, `sha256:3a87461138b7`) now compiles cleanly with ZERO imports, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` ONLY on BOTH Lean 4.36.0 and Lean 4.37.1, proving end-to-end on arbitrary finite simple graphs `(N : Nat) (adj : Fin N -> Fin N -> Bool)`:
- `Erdos23E2E.erdos_odd_girth_7_bipartization`: `Simple N adj -> TriangleFree N adj -> C5Free N adj -> ∃ S : Fin N -> Bool, 49 * monoEdges N adj S <= N * N`
- `Erdos23E2E.c7_blowup_sharp`: balanced `C_7` blow-up on `7 * m` vertices is simple, `{K_3, C_5}`-free, every 2-colouring leaves `>= m^2` monochromatic edges, and some 2-colouring leaves exactly `m^2`.
- `Erdos23E2E.erdos23_low_c5_bipartization` (and `erdos23_low_c5_bipartization_ordered` + `orderedC5_eq` + `orderedMonoPairs_eq`): `Simple N adj -> TriangleFree N adj -> 60000 * countC5 N adj <= N ^ 5 -> ∃ S : Fin N -> Bool, 25 * monoEdges N adj S <= N * N`.

## Tasks (<= 120s)
1. **Update `REPORT_ERDOS23.md`** (inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_ERDOS23_ASTRA.md` for exact P1/P2 points):
   - **P1 (Section 6 — Obstruction scope):** Add crisp standalone self-contained definitions of the admissible recolouring rows, flip-budget constraints, and half-integrality justification, explicitly stating that the verification script validates the implemented family.
   - **P2 (Section 5 — Theorem 3 `w = 0` qualification):** Qualify Theorem 3's certificate-independence claim for `w = 0` (noting that `w = 0` invokes Theorem A) or add a short direct note.
   - **P2 (Section 8 — Exact Formal Scope):** Update Section 8 to report BOTH `Erdos23EndToEnd.lean` (end-to-end finite-graph proofs of Theorem A, `C_7` sharpness, and Theorem B with zero external imports and zero `native_decide`!) AND `Erdos23Bounds.lean` (auxiliary Gram/Bernstein/curve arithmetic), while explicitly keeping outside-Lean items crystal clear (correspondence between supplied Bernstein coefficients and the original curve expressions, and the order-6 obstruction).
   - **Historical Context Note:** Accurately cite Erdos (1986, "Two problems in extremal graph theory", Graphs Combin. 2:189-190; Conjecture 14.12 in Furedi-Simonovits 2013 `arXiv:1306.5167`; also posed on `erdosproblems.com/23`) for the general odd-girth `>= 2k+1` bipartization conjecture (`D_2(G) <= N^2 / (2k+1)^2`), noting that Theorem A resolves the `k = 3` (`N^2/49`) case!
   - **Strict Hygiene:** ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO model/vendor/CLI/internal names!
2. **Write `SOP27_WHY_PEEL_ERDOS23.md`** (compact, <= 90 lines):
   - Apply the SOP-27 Why-Peel + T1-T4 false-bedrock sieve to TWO core structural questions:
     - (a) Why does order-6 flag SDP hit a 38-weight positive-integer pseudo-distribution wall at `93/2000 > 1/25` on triangle-free graphs (T1-T4)?
     - (b) Why does the 3-colouring `K_5` lift (`1 = edge`, `2 = common neighbour`, `0 = dist >= 3`) completely shatter the `[1/49, 1/44]` gap on odd-girth `>= 7` AND boost the `C_5`-density threshold >60x to `1/60000` — and what does it predict for `k = 4` (odd girth `>= 9 -> N^2/81`, requiring a 4-colouring distance-`<=3` lift)?
3. Verify `REPORT_ERDOS23.md` has 0 em/en dashes and 0 model/vendor strings, and re-run `verify_erdos23.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
