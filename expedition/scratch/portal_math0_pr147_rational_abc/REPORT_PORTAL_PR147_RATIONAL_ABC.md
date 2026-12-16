# LPI-118 · Portal excavation · `Foundation-0/math0#147` (RationalAbc reading commentary)

**Verdict: `N1` (explicit-constant tightening, exact-arithmetic verified, not kernel-checked) + `N0` cartography.**
Companion shipped: [`Foundation-0/math0#151`](https://github.com/Foundation-0/math0/pull/151) (`feat/portal-rational-abc-operator-analysis`, `87e73128` → `474a8bd`).
`THIRD_PARTY_PRS=0` · `LAKE_BUILDS=0` · `#147` untouched (head `00c2c529`, still OPEN/draft).

## 1. Primary text ingested (SOP-1 / SOP-9 / SOP-10 / SOP-18)

| Source | Pin | What was read |
|---|---|---|
| `math0#147` (abu-aska / shah 'dib) | head `00c2c529c70f`, commits `d79a9346` → `096d0786` → `00c2c529` | all 4 files, now **332 lines** (the prompt names 2; the PR grew): `README.md` (43), `COMMENTARY.md` (91), `CONVERGENCES.md` (113), `PROPOSAL_SNF.md` (85); raw copies in `src/` |
| Reading edition `1337isnot1337/alpoge-lean-deobfuscated` | `047631f8f9d7` (2026-12-16) | `RationalAbc/` (**828 `.lean`** confirmed), `RationalAbc.lean`, `RATIONAL_ABC*.md`, `Size`, `Cutoff`, `Height`, `Growth`, `LogGap`, `Reduction`, `Membership/BinaryForms`, `Auxiliary/Calculus`, `Elimination/WittRepresentationPrimeShift`, `data/*.tsv` |
| Upstream draft `#991` (abu-aska) | `commentary-rational-abc@819e060f` | same `COMMENTARY.md` + `CONVERGENCES.md` (+204), ahead 2 / behind 19 |
| Fork `review/mccarthy-readings` | `b622ad4c` | ahead 0 / behind 537 — fully absorbed upstream, nothing new |
| Fork `review/remaining-identifiers` | `62512822` | ahead 41: identifier-naming + "Cartan-model shift calculus" docs merged from other contributors; no new mathematics |
| `Foundation-0/quantum#1`, `hawking#1` (abu-aska) | `d4c30a69`, `3012c135` | exact-ℚ suites (Sorkin/GKSL/modular; Bruhat–Tits BTZ Schur/DtN, padic-ml defects). Sibling portal: `hawking`'s Bruhat–Tits tree is CAT(0), same class as RationalAbc's Hadamard filtration cone (§4) |

**Outbound links (cycle-safe, public only).** Depth 1: verification site index (41/41 statements pass; 15 projects; 100,327 modules) and the reading-edition repo. Depth 2: `project-11/` (3,434 modules; `AbcInequalityRationalsProved` "every check passes"; Lean v4.34.1, Mathlib `d13f23b7`) and `bridges/` (abc → Formal Conjectures `abc`, `lt_constant_mul`, `quality`; `google-deepmind/formal-conjectures@dafc97c4`). 75 project anchors on the index not followed (out of scope).

**Count audit of the commentary.** 2,511 / 44,128 / 297 / 56 entries / 41 statements match the TSVs at `047631f8` (`wc -l` minus header). **4,032 name-evidence comparisons does not**: HEAD has 4,052 rows; 4,032 is the row count between `c77ff464` and `0a0998b7` (≤ 2026-12-14), while `entry-targets.tsv` did not yet exist there. The note mixes snapshots; the maintainer comment on #147 (pin the commit) is exactly the fix.

**`PROPOSAL_SNF.md` slip.** "For `Λ = ℤ/N`, `(s_1, s_2) = (N, 1)` for a `1 × 1` matrix" — a 1×1 matrix has one invariant factor `s_1 = N`, and `(N, 1)` breaks `s_1 ∣ s_2` for `N > 1`. Clauses 1–3 themselves hold (2,461 matrices, `q ∈ {2,3,5,7}`, section E). Not raised publicly (guardrail: #147 untouched).

## 2. Bare operators (Law 5, Stage A → B)

| Label in the source | Bare operator |
|---|---|
| cutoff family `B_j ≤ T₂(12j+65)`, abc + `LogGap 12 78` | one integer threshold `B_j` with `log c ≥ B_j ⇒ (1−1/j)log c < log R`; read at fixed `j` (one extra exponential absorbs `c < e^B ≤ 4^B`) and at `j = ⌊(x−C−1)/A⌋` (floor inversion, shift `A+C+1`) |
| `12j+64` "one unit of slack" | `log₂E − 12j` for `E = 2^28·j²(j+300)·n²·K`, `n = 2^h+1`, `h = 4j−⌊j/11⌋−2`; every power-of-two rounding of a multiplicative constant costs ≤ 1 integer unit |
| Frobenius shift `D^p_(l,i) = D_(l,i+1)` | coefficient-extraction operators of `Q(x +_W η)` for Witt addition: `p`-th composition power at level `i` ≡ level `i+1` mod `p`; level weights `p^{i+1}/p^m` (×`p` per level) |
| weighted dimension / auxiliary polynomial | `#{α : Σ wᵢαᵢ < T}` sandwiched by `T^N/(N!∏w)` and `(T+Σw)^N/(N!∏w)`; available monomials > vanishing constraints ⇒ nonzero kernel |
| membership stage two | `(Y(X+Y))^{G'} ∈ (h, Y^G)` for homogeneous `h`, `deg h = δ`; involution `(X,Y) ↦ (−X, X+Y)` swaps `Y`, `X+Y` |
| CAT(0) lifts | Hadamard space: CN midpoint inequality `d(z,m)² ≤ ½d(z,x)²+½d(z,y)²−¼d(x,y)²`; cone inner product by polarization |
| proved vs named | implication graph whose leaves are either closed proofs or `structure` fields (named `Prop`s) |

## 3. Exact-ℤ/ℚ results (`verify_portal_pr147_rational_abc.py`, 75/75, 8/8 internal + 5/5 source mutants)

**A — the cutoff constant (`N1`).** With `height_bound` and `instanceSize_bound` untouched:

- recorded bookkeeping `54+15+3q+1+3h = 12j+64` (A1, j ≤ 400 and symbolically);
- **`12j+63` with the library's own `K = 2^26(m+1)`**: fold `(m+1)³ ≤ (65/64)³m³` into the block bound, `65³·j²(j+300) ≤ 2^{33+3q}` (j=10: 8,513,375,000 ≤ 8,589,934,592; block ratio `8f(q)−f(q+1)` = `[106439, 401247, 275517, 9317]` ≥ 0). `12j+62` fails at j=10 with that K (A4);
- **`12j+62` with growth exponent 759**: `(100m³)^200·3^{100n²} ≤ m^759` for `m ≥ 2^{n²}`, `n ≥ 65` (since `100^200·3^{100n²} ≤ 2^{159n²}` at `n²=4225`, monotone as `3^100 < 2^159`); 758 inadmissible at n=65; with `K = 530·759·g(n)`, `E ≤ 2^{12j+62}` for all j ≥ 2 (direct j=2,3; j ≥ 4 via `K ≤ 34,195,258n`, `34,195,258·16385³·31000 ≤ 2^40·16384³`) (A5, A6);
- **`12j+61` unreachable through `HeightBound`**: any admissible K has `n²K ≥ 530g(n)log₂(100^200 2^{600n²} 3^{100n²})`; with `3^100000 > 2^158496`, at j=10 `E > 1.927·2^181` (A7);
- consequences: `LogGap 12 75`, `AbcInequality` at `T₃(12n+87)` (A8), under exactly the named hypotheses the standalone library already carries;
- independent recomputation by bit lengths (j ≤ 1200): library K needs 63, sharp K needs 62 (first at j=8, tied to j=10).

Margins at j=10: library K vs `12j+63` 5.40 %; 759-K vs `12j+62` 3.60 %. SizeBound slack: 2,151 bits (j=2), 57,322 bits (j=3).

**B — Frobenius shift (`N0` independent confirmation).** Own Witt addition polynomials from ghost components (integrality checked), 200 identities `D_(i,s)^p ≡ D_(i+1,s) (mod p)`, p ∈ {2,3,5}, L ≤ 3, s ∈ {1,2}: all hold; over ℤ 134 fail with defect valuation 1 attained (also 2, 3 for some Q); for ordinary addition (Hasse) the p-th power is 0 mod p and there is no shift; no skip-level shift (`D_i^p ≠ D_{i+2}`).

**C — simplex / Stepanov (`N0`, exact operator map).** `T^N/(N!∏w) ≤ #{Σwα<T} ≤ (T+Σw)^N/(N!∏w)` on 320 rows; unweighted count = `C(T+N−1,N)` (al-Karaji table). `studies/stepanov/indices.py` Dyson block: 21 monomials vs `4·#{u+3v<L}` = 20 (L=4, kernel forced) / 28 (L=5, blocked) — the same available-vs-constraint inequality RationalAbc's `Weights/Dimension.lean` runs with weights `p^{i+1}/p^m`. Map: Stepanov index weights `(1,3)/6` ↔ RationalAbc `coordWeight`; lower count bound (RationalAbc monomial side) ↔ upper count bound (Stepanov constraint side). No new theorem; the transfer is the two-sided sandwich.

**D — binary forms (`N1`-minor).** `decompose_with_Y` holds under `δ+G ≤ 2G'+1` (560 instances, exact rank over ℚ) and is sharp for `h = X^δ` (10-member failure family at `+2`). Stage two could use `ℓ^{3κ+3}`; no downstream constant moves.

**E–G (`N0`).** SNF clauses (E); CN holds on the 2-adic Bruhat–Tits ball (19 points, min gap 0) and fails on C₄ (gap −4) (F); Artin–Hasse `E_p` p-integral to degree 64/81/50 while `exp` is not, log-dips `v_p(1/p^i) = −i` one per Witt level (G).

## 4. SOP-19 interposition (turn 0) and the five requested pillars

`interpose_hits.json` (sha256 `19beae75…`): **3/7 pillars** — architecture/silicon (`hadamard, kernel` → FWHT/Monarch nodes), optimization (`lattice`), pure-math (`simplex`); RAG top-8 all `EXACT_OPERATOR_VERIFIED` but generic (S104, S259, S20d, S152, S260, S126, S191, S263). Honest read: the hits are lexical (`Hadamard` = CAT(0) *Hadamard space*, not the Hadamard transform). **No silicon transfer.**

| Pillar asked | Exact-operator test | Verdict |
|---|---|---|
| `studies/stepanov` | same count-vs-dimension inequality, verified (C3) | `N0` map, shared inequality confirmed |
| p-adic: Track 1A / Q21 / Faulhaber `K=p−1` / E6 | Witt level `i` ↔ ghost exponent `p^i` ↔ log-dip degree `p^i` (G3, B7); Faulhaber wall is about **coefficient valuations of series**, the shift is an **operator identity mod p** — different object types | `N0`; obstruction recorded: no slope transfer. The one shared invariant is the defect valuation 1 of `D_i^p − D_{i+1}` over ℤ (B4) |
| threshold walls (quotient-lp, ISP, all-r) | "one certificate, two readouts" pattern (fixed-j vs floor-inverted j) | `N0`; no exact map to LP/ISP walls |
| CAT(0) vs incentre / point-charges / continuum, `hawking#1` | CN on Bruhat–Tits ball (F1), polarization (F3) | `N0`; strongest sibling link is `hawking#1` (trees are CAT(0)) |
| Bayt al-Ḥikma (SOP-16) | unweighted simplex count = al-Karaji binomial table (C2); auxiliary-polynomial elimination lineage al-Karaji → al-Samawʾal → (Thue–Siegel–Stepanov) | `N0` heritage |

## 5. Proved vs named (structural map)

- **Closed in the library** (commentary §8, re-read): `Elimination.elimination`, `factorial_grid_extension`, `auxiliary_polynomial`, `logGap_of_bounded_cutoffs`, `abc_of_threshold_family`, `cutoff_of_height`, `height_bound`, `instanceSize_bound`, `parameters_admissible`, `local_estimate`, lift geometry, `witt_derivative_prime_shift`, `decompose_with_Y/X_add_Y`.
- **Named leaves of the ladder** (`RationalAbc.lean` L362–500): `PrimeArithmetic`, `UnitSpaces`/`UnitModel`, `GaussianLaws`, `SizeConstruction (CertifiedSizes …)`, `Selection.GridSupply` / `MovingGrid`, `Levels.LocalModel` — the deep analytic inputs (sampling laws, Gaussian data, uniform transfer).
- **Arithmetic layer, tighten-able with our toolkit (done here):** the constant chain `Size → Height → Cutoff → LogGap/Reduction` is pure ℕ-exponent bookkeeping; all three slack units live there. The binary-form layer is elementary and has one unit of hypothesis slack. Nothing in the named leaves is touched.

## 6. Kill gates / next strikes (see `FUTURE_BACK_UNLOCKS.md`)

1. Slope `129/11`: exponent fits `47j/4 + 71` (j < 2500, binding j ≈ 109) — prove for all j and generalize `LogGapReduction` to rational `A`; kill if the `j<2` branch of `logGap_of_bounded_cutoffs` breaks for non-integer A.
2. `LogGap 12 (74+ε)`: the `+1` in `A+C+1` is base conversion; kill if `tower_le_log_of_triple_log` cannot take `x ≥ n+δ`.
3. Same-family transfer: `EffectiveRoth/ExplicitCutoff.lean` (`2^(2^49·W·n)`, `n ≥ 26`), `EffectiveSubspace/BranchA1Helpers.lean`.
4. Lean realization of #151 once `LAKE_BUILDS` is allowed (touches `Cutoff.lean` only).

## 7. Files

`src/` (PR raw) · `interpose_hits.json` · `verify_portal_pr147_rational_abc.py` (`9ccfebd0…` before the `n_sq` rename; see `SHA256SUMS`) · `PORTAL_PR147_CERT.json` (`63afdd71…`) · `SOP27_WHY_PEEL_PORTAL_PR147.md` · `FUTURE_BACK_UNLOCKS.md` · `link_dag.json`.
