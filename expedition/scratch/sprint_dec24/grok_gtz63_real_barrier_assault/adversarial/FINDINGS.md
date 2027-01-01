# GtzWeighted 6 3 — adversarial floor

No real counterexample. Every real search bottomed on the tie
`Phi = 1`, `G = 0`. Both complex witnesses sit in `(-4/27, 0)`.

## Normalization (Lean)

- `Phi = max_{|C|=3} λ_min(S_C)`, `S_C = Σ_{i∈C} g_i g_iᵀ`, threshold **1**. No factor `1/6`.
- `G = max_{|C|=3} λ_min((P − diag t)[C])`, `P_cd = √(t_c t_d) ⟨g_c, g_d⟩`, threshold **0**.
- Uniform weight `1/6` gives `G = (Phi − 1)/6`.
- Positive-diagonal congruence: `G < 0` iff `Phi < 1`.

## Complex witnesses

| design | Phi | chart G | where |
|---|---|---|---|
| padded SIC | `20/9 − 20√3/27` | `11/40 − √3/6 ≈ −0.013675134594813` | Four-digit match to the README decimal. 12 triples (two of the four flat atoms plus one spike). |
| trine | `3 − √5` | `(2 − √5)/6` | 55 digits, abs err `< 10^{-56}`. 18 mixed triples. Coplanar `{0,1,2}`, `{3,4,5}` sit at `Phi = 0`, `G = −1/6`. |

Both lie in `(-4/27, 0)`. Parseval residuals `< 10^{-15}`.

## Real ties (exact `Phi = 1`, `G = 0`)

1. **Split tetrahedron.** Atoms `tetraAtom` on directions `(0,1,2,2,3,3)`, weights `(1/4, 1/4, a, 1/4−a, b, 1/4−b)`, `a,b ∈ (0,1/4)`. Twelve three-direction triples are active. On `{0,1,2}`, SymPy spectrum of `S` is `{1, 4 (mult. 2)}`. Duplicate triple `{2,3,4}` has spectrum `{0, (9−√17)/2, (9+√17)/2}`. At `a=1/8`, `b=1/12` the active chart block has spectrum `{0, 1/2, 3/4}`.
2. **Uniform `ℚ(√5)` tie** (`uniformTieDesign` / `splitTieBAtom`), weight `1/6`. Parallel pair `{0,1}`, leverages `5/3, 5/3, 11/3×4`. Twelve active triples.
3. **Split tie C**, weight `1/6`, field `ℚ(√3, √15)`. Light atoms `3 = 5 = −1` on one line, leverages `13/3` and `5/3`. Ten active triples.
4. **Split tie D**, weight `1/6`. Parallel pairs `{0,3}`, `{1,2}`, leverages `7/3×4` and `13/3×2`. Twelve active triples.

## Real points strictly above the tie

- Icosahedral ETF(6,3): `Phi = (15 − 3√5)/5 ≈ 1.6583592135`, `G = (10 − 3√5)/30 ≈ 0.1097265356`. Ten active triples. Phase defect 0.
- Coordinate diagonals: `Phi = 3/2`, `G = 1/12`. Four active triples.
- Doubled orthonormal basis: `Phi = 3`, `G = 1/3`.
- Real window chart `P = I/2 + (√5/10) B`: idempotent, trace 3, but the true chart objective is `≈ 0.09164117 > 0` (2 active triples). Twelve triples are negative. The stationary value `(2−√5)/6` is not the objective.

## Real-vs-complex separators

- Trine triple `(0,1,3)`: `Re T = 0`, `|T| = √3`, phase defect `(Im T)² = 3`. Coplanar `(0,1,2)`: defect `27`. Every real Gram has defect `0`.
- Gauge-fixed sign lifts of the trine overlap-modulus matrix: **7/1024 PSD**, **0/1024 of rank ≤ 3**, and the PSD lifts have `min max|4×4 minor| = 29.56921938165`.
- Raw vech / Frobenius coordinates of `g g*` give a 7×7 determinant `≈ 7290` / `≈ 1.87×10^5` on the trine. The overlap-square Gram `M_ij = |⟨u_i, u_j⟩|²` is a different matrix: `det M = 128/243` and `det G_7 = 256/729 ≈ 0.351166` on the same probe. See the gate stress test.

## Search (seed 20260101)

| probe | result |
|---|---|
| 8000 Haar `(P,t)` | `G ≥ 0.04667`, `Phi ≥ 1.246`, nothing in `[-4/27, 0)` |
| 400 real 3-plane shadows of the trine's 4-plane | `Phi ≥ 1.178` |
| Powell on that shadow | drains to `Phi = 1 + 6×10^{-9}` |
| 240 parallel-breaking rotations of the split tetrahedron | `Phi ≥ 1` |
| 80 random Morse probes at the split tetrahedron | second derivative `≥ 1956`, none negative |
| 1500 whitened perturbations of the split tetrahedron | `Phi ≥ 1.00012` |
| 45 L-BFGS chart, 45 L-BFGS Phi, 2 differential-evolution runs, 22 degenerate-weight starts, 33 uniform-weight starts | all `Phi ≥ 1`. Best chart `1.9×10^{-9}` is a collapsed 4-atom tetrahedron (two weights at 0). |

Code: `adversarial/gtz63_eval.py`, `adversarial/hunt_real.py`. Numbers: `adversarial/findings.json`.

## Gate stress test (independent of `algebra/verify_gtz63_invariants.py`)

Script: `adversarial/stress_gates.py`. Dump: `adversarial/stress_gates.json`.

The kernel digits `0.0137` are the KKT-mean failure of `UniformShareTwoPairSumLaw` (`Gtz/Reduction/UniformShareOneCross.lean`, the four quantities tie at `0.013691`). The padded chart `11/40 − √3/6` is a different number that rounds to the same README decimal. `icoValue = (17 − 3√41)/60 ≈ −0.036823` is a third level. The trine chart stays `(2 − √5)/6`.

Exact, on an independent SymPy evaluator:

- Trine, probe `v = (1,1,0)/√2`: `det M = 128/243`, every `m_i = 1/3`, `ρ = 2/3`, `det G_7 = 256/729`, `M s = 1` at shares `1/2`.
- Heron on `(3,0,1,2,4)`: relation `0`, lengths `144,144,144`, defect `62208`. On `(0,1,2,3,4)` the defect is `0`. In the 30-tuple family (5-subset × base), 12 are nondegenerate.
- Tie leg on `(0,1,3)`: minor sum `7`, `Re T = 0`, `|T|² = 3`, `det(Gram − I) = −2`, phase defect `3`.
- Fourth moment `17/9` on the trine and `9/5` on the icosahedron.
- Icosahedron: `M = (4/5)I + (1/5)J`, `det M = 2048/3125`, `ρ = 0`, `det G_7 = 0`, Heron defect `0`.

Real sample, seed `20260101`, 10997 frames (8000 Haar, 1500 near the split tetrahedron, 600 near the icosahedron, 498 near the coordinate diagonals, 399 near the window chart), four probes each:

- 9504 frames with `λ_min(M) > 10^{-4}`: max `|ρ| = 1.18×10^{-12}`, max `|det G_7| = 4.0×10^{-16}`, zero failures.
- 1132 marginal frames: max `|ρ| = 6.9×10^{-9}`.
- 361 singular frames, plus the named parallel ties (split tetrahedron, uniform `ℚ(√5)`, ties C and D, doubled basis). There `ρ` is undefined. Heron still vanishes.
- Grassmann–Plücker sum ≤ `5.5×10^{-12}` on every tested 5-tuple. Scale-free Heron defect ≤ `2.2×10^{-15}` (10997 frames, zero relative failures). A raw defect of `0.25` is cancellation against a bracket scale above `10^{13}`.

Padded SIC: `M` has rank 5. The board probe has `ρ = 0`. The probes `(1,0,1)/√2` and `(0,1,1)/√2` have `ρ = 1/2`, and `(1,1,1)/√3` has `ρ = 4/9`. Heron is positive on 2 of the 30-tuple family.

`R_3` in `SO(3, ℤ[1/25])`, product of Givens `(3/5,4/5)` in planes 01 and 12, satisfies `R_3ᵀ R_3 = I_3` in exact rationals. Float64 orthogonality residual `5.4×10^{-17}`. On the icosahedron and the coordinate diagonals, `Φ` drifts by at most `2×10^{-16}` and `ρ` stays at roundoff. The split tetrahedron stays singular.

These three gates kill the trine. On every real frame with invertible `M`, `ρ = 0` is the dimension count `dim Sym_3(ℝ) = 6`. It does not force the chart objective to be nonnegative. The cell stays open.

## Plücker weight and Bargmann floor

Script: `adversarial/plucker_bargmann_check.py`. Dump: `adversarial/plucker_bargmann.json`.

Weight of a triple is `det(S_C)`. Slack is the weighted average of `λ_min` minus 1.

Exact SymPy: split tie C has slack `0` (10 triples at `λ_min = 1`, 10 with determinant 0). Split tie D has slack `0` (12 at `λ_min = 1`, 8 with determinant 0). The uniform `ℚ(√5)` tie has slack `0` (12 and 8).

The uniform integer frame with columns `(17,±17,±12)` and `(0,0,16)`, `(0,0,18)`, scaled by `√6/34`, has integer frame sum `1156 I`. Determinants `7776/289` (4), `4374/289` (4), `3456/289` (4), and `0` (8), with `det(S−I)` equal to `350/289`, `−76/289`, `−484/289` on the three nonzero classes. `Phi = 1515/578 − 3√88561/578 > 1` because `937² − 9·88561 = 80920`. The weighted slack equals `(303415 − 7395√577 − 432√88561)/167042 ≈ −0.016634982851294`.

The dyadic frame, at 40 decimals, has `Phi ≈ 1.360703599005347` on triple `(0,2,5)` and weighted average `≈ 0.908158805053563`.

Gauge-fixed sign census of `K_6`: `948` valid classes, histogram `8:240, 10:392, 12:240, 14:60, 16:15, 20:1`. On 10000 Haar frames the positive-Bargmann count is at least 8. Tie D and the split tetrahedron attain 8. The trine has `Re T = 0` on all 20 triples. `9^6 · 256/729 = 186624`.

## Projection residual on singular frames

`stress_gates.py` now keeps `ρ = 1 − mᵀ M⁺ m` when `M` is singular, and evaluates the six probes `v110`, `e1`, `v101`, `v011`, `v111`, `e3`. Exact values are in `probe_residual_exact.json`.

Split tetrahedron, rank 4: `ρ(e_1) = ρ(e_3) = 2/3`, `ρ((1,1,0)/√2) = ρ((1,0,1)/√2) = ρ((0,1,1)/√2) = 1/6`, `ρ((1,1,1)/√3) = 0`, and `det G_7 = 0` on each. Padded SIC, rank 5: `ρ = 1/2` on `(1,0,1)/√2` and `(0,1,1)/√2`, `ρ = 4/9` on `(1,1,1)/√3`, `ρ = 0` on `(1,1,0)/√2`, every `det G_7 = 0`. Trine: `256/729` at `ρ = 2/3`, `16/729` at `ρ = 1/24`, and the real unit `(√(2/3), 0, 1/√3)` gives both quantities `0`.

Same 10997-frame sample, six probes: `|det G_7| ≤ 4.05×10^{-16}`. Stable Haar frames have `|ρ| ≤ 1.46×10^{-12}`. `σ = 3` on the tetrahedron and on ties B, C, and D; trine `4/3` (modulus `5/3`); padded SIC `5/3` (modulus `7/3`).

Ties C and D put every `λ_min = 1` triple on the negative Bargmann side (10 and 12). Positive products are the `det S = 0` triples (10 and 8). Tie C triple `(0,2,4)` has `T = −125/27`. Tie D triples `(0,1,4)` and `(0,4,5)` have `T = −20/27` and `T = −50/27`. Tie B has 8 positive and 4 negative products among its 12 triples at `λ_min = 1`.
