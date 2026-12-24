# SOP-27 Recursive Why-Peel & Four-Test False-Bedrock Sieve — LPI-170 Post-ABC Frontier (S1–S5)

Mandatory SOP-25 × SOP-27 peel across all five completed strikes. Tests: **T1** prototype/capacity/bug split, **T2** basis/metric/representation swap, **T3** dual/quotient/inversion flip, **T4** explicit true-bedrock certificate (without T4: `FALSE_BEDROCK_SUSPECT`).

---

## Wall 1 (S1) — The 3-level tower vs the collapsed exponents

**Surprise:** the short-tangent exponent collapsed from linear to `O(q log(q+1))` and the rational exponent dropped to `91/8` (beating #199 by `t/8 + O(1)`), yet the tower kept all three levels, formalized as `16(l+3) > 59(t+2)`.

- **T1 (prototype/capacity/bug):** Not a bug — three different mechanisms. (a) The `O(q log(q+1))` collapse is a *parameter* fix: `tailBits k = 5(⌊log₂k⌋+1)+11` replaces upstream `b = 5k+10`; with `J = 100kr(rb+5) ≤ 2000k⁴ ≤ 2^b` both tails are paid — pure capacity optimization of the same certificate. (b) The `91/8` drop is *arithmetic tightening* of the same majorant chain: `m ≥ 512 ⇒ 50(2m+7)(m+1) ≤ 101m²`, `factor_le` by finite kernel reduction for `t < 32`, affine floors growing exactly 184/182 per 16 steps. (c) The tower resistance is *structural within this certificate*: `window_cost` (deficit grows ≤ 1/unit) → `twoCentre_obstruction` (`2D < max(4,2l+1)j`) → `three_interval_gain` (`E(L) ≥ 27b` from intervals `8b,12b,7b`) + `pole_charge` (`2P = B = 16b`, window costs `> 43b`) → `shifted_count_obstruction` (`j > 59d`) → `shifted_depth` (`16(l+3) > 59(t+2)` under shared slope `j(t+2) ≤ D = 16d(l+3)`). The third level comes from `raw_threshold_floor`: `(X^(2m+7))^(R(m+1)) ≥ 2^(2^(2l+1))` — exponentiating the raw height threshold into a multiplicative constant costs the level.
- **T2 (basis swap):** Is `91/8` bedrock? The exponent `e = min(⌊23t/2⌋+82, ⌊91t/8⌋+84)` is an artifact of the specific chain `X = 64(r+m+D+j)`, `Y = X^(2m+7)`, width `160r`, threshold `T = Y^(211815584·25·160r(m+1))`. Swapping Witt/jet-order parameters (chart parameter, chain length 2, Witt length `m+1`, the field-degree multiplier that became 1 over ℚ) changes the constants `211815584, 25, 160, 2m+7` and hence the affine slope in `t`. **No T4 certificate exists against basis swaps.**
- **T3 (inversion flip):** Invert the obstruction: instead of lower-bounding the tower from the certificate, keep everything in additive log-height space — `rational_height` already does this (`h(x) ≤ (1+ε)logRad + 2^(2^e)`, double exponential stays additive). The remaining level collapse requires a different count, range, or small-height branch — the report itself states this lies outside the obstruction.
- **T4 verdict:** `16(l+3) > 59(t+2)` and `raw_threshold_floor` are **TRUE_BEDROCK** *for this certificate* (compiled, leanchecker exit 0, axioms = standard three). As a claim about *all* certificates: **FALSE_BEDROCK_SUSPECT**. `91/8` as "this certificate's exponent": **TRUE_BEDROCK** (machine-checked `strict` beats #199). `91/8` as "optimal for the method": **FALSE_BEDROCK_SUSPECT** (T2 swap untested).

## Wall 2 (S2) — Krein rigidity in ℤ² with zero Mathlib vs the statement-shape bridge

**Surprise:** 37 theorems of signed-defect rigidity held with no Mathlib, yet the bridge to DAZE/`continuum`/`HasFullNorm` stopped at statement shape.

- **T1:** The rigidity core (T1–T10) is pure commutative-ring identity + order on ℤ: `midDefect ≡ 0` in every signature (`flat_rigidity`), one-signed + conserved ⇒ zero (`cat0_conserved_flat`), exact flux balance (T4), closed monotone loop (T5). Positivity of `Q` was never used — that is why Krein signature (`σ < 0`) changes nothing. The bridge stopped for a *representation* reason, not a mathematical one: DAZE lives in `normSq` sums over finite `ι` with isometry hypothesis `hW_iso`, summable weights `(1−p^(1−2Re s))·normSq(η i)`, and `Lib/CatZero/Basic.inner_def` polarization — while S2 uses `List ℤ` ledgers, diagonal `Q_σ` on `ℤ×ℤ`, and a stand-in `FullNorm` (`HasFullNorm` not located; `signedDefect` absent from `DazeConservedCurrent.lean`).
- **T2 (the exact upgrade operator):** Port the ledger from `(List ℤ, sum)` to `(Finset ι → ℝ, ∑)` over a `LinearOrderedCommRing` module with an arbitrary signed form; replace `FullNorm σ f` (`Q_σ(f u) = Q_σ(u)`) by DAZE's `hW_iso : Σ normSq (W x i) = Σ normSq (x i)`; replace defect entries `Φ ∈ ℤ` by signed weights `w_i·normSq(η i)` with `sign(w_i) = sign(defect)`. Then `confinement`/`cat0_conserved_flat`/`defect_balanced_by_opposing_flux` become *imports* of `DazeConservedCurrent.conserved_current_confinement` and `summable_current_balance_confinement`, not analogies. The file is Mathlib-free, so it imports unchanged into either repo.
- **T3 (quotient/dual flip):** Quotient by `ker Q_σ` — in Krein signature `Q₋₁(1,1) = 0` with `(1,1) ≠ 0` (T11), so the degenerate direction must be quotiented; rigidity lives on `V/ker Q`. The Pell orbit (T14: `Q₋₂ = 1` forever, `Q₁ ≥ n+1`) is the inversion flip: *boundedness is signature-dependent, conservation is not*. `FullNorm.chain_eq` (T8) is the pullback transport; its dual is pushforward of the ledger along `f`, and `glue_stable` (T10) is the quotient-level gluing.
- **T4 verdict:** The 37 theorems in `(ℤ², Q_σ)`: **TRUE_BEDROCK** (kernel-checked, axiom sets ⊆ standard three, two strictly smaller). Any claim that the DAZE/continuum bridge is *done*: **FALSE_BEDROCK_SUSPECT** — it is N1 statement-shape only, nothing imported.

## Wall 3 (S3) — Why 4 points suffice, and what sits one layer deeper

**Surprise:** a 4-point cycle metric (`1,1,1,1,2,2`) witnesses non-tree curvature behind `Tensor.HasNonTreeFunctional K`.

- **T1:** 4 points are not a prototype limitation — they are the *complete capacity* of the condition. By Buneman's theorem a finite metric is a tree metric iff every 4-point subspace satisfies the four-point condition; every 3-point metric is automatically tree-like, so 4 is minimal. The cycle `C₄` with sides 1 and diagonals 2 gives sums `4,2,2` — max attained once, slack exactly 2, triangle inequality holds on all 64 triples, stable under `L∞ < 1/2` (open ball: robust, not knife-edge).
- **T2 (representation swap):** Distances → Gromov products `(x·y)_z = (d(z,x)+d(z,y)−d(x,y))/2`; the four-point condition becomes a Gromov-product inequality. Note S2's `gramE` entries `d0i + d0j − dij` are exactly `2×` Gromov products — the S2×S3 braid point. The oracle's negative control (p-adic ultrametrics, slack 0) vs the log-volume label pairs (3 violations in 295 combos, mechanism = strict convexity of `E[max(X+β, r)]`) confirms the checker discriminates tree-like from non-tree representations correctly.
- **T3 (dual flip):** Strassen duality (oracle T5): side bounds do not imply the diagonal bound (ratio `2^slack = 4 > 1`), so a functional obeying side bounds but violating the diagonal bound *exists* — that is `HasNonTreeFunctional`, proved non-constructively in `New/Seed/Main.lean`; S3 supplies the constructive metric shadow.
- **T4 verdict:** The `Fin 4` witness + stability radius: **TRUE_BEDROCK** (compiled, leanchecker exit 0). One layer deeper: since 4 points exhaust the *tree* condition, the next layer is not a 5-point tree condition but the **split-decomposition / octahedral 6-point layer** (Bandelt–Dress: the 4-point condition detects isolated splits; full split decomposability needs the 6-point octahedral condition), then the **Gram-PSD / Schoenberg layer** (Hilbert embeddability — connects to S2's `tripod_not_hilbert` and the star-kernel non-PSD witnesses), then **genus/non-crossing** (planar embeddability). **FALSE_BEDROCK_SUSPECT** tag applies to any claim that the 4-point witness settles embeddability questions beyond tree-ness.

## Wall 4 (S4) — Q2 < 100, degree-3 walls, and the S1×S4 braid

**Q2 sub-100 wall (`C ≈ 105.416`):**
- **T1:** Optimization plateau of the Hoeffding/Efron–Stein degree-2 decomposition + marginal-optimization landscape — not a bug, not a certified capacity limit. `unrestricted_sub100_unconditional: "not_proved"` is an honest gap statement.
- **T2:** The degree-2 decomposition is a *basis choice* (Fourier/Walsh on the Boolean cube); a p-biased basis or higher-degree truncation changes the landscape.
- **T3:** Dual flip: the dual of the influence optimization is an LP over the moment polytope; the plateau may be an artifact of the primal parametrization.
- **T4:** No lower-bound certificate against sub-100 exists → **FALSE_BEDROCK_SUSPECT** (confirmed; matches S4's own tag). Scope note: Q2 lives in `d3lefts` main `research/nightfall/`, unrelated to the abc-lean modules audited here.

**Degree-3 pure-cubic shared-core obstruction:**
- **T1:** Technique-level (one proof route — the quadratic fourth-moment shortcut — fails on an explicit family), not statement-level.
- **T2:** The fourth-moment shortcut is a representation choice (`L² → L⁴` swap).
- **T3:** The obstruction family is a primal witness; the dual certificate (a lower bound against exponent-two at degree 3) does not exist.
- **T4:** **FALSE_BEDROCK_SUSPECT** (confirmed).

**TRUE_BEDROCK established by S4:** (1) all 50 abc-lean modules compile clean under pinned Lean 4.36.0 + Mathlib fc4f59e — resolves NIGHTFALL's own "no independent compile" gap; (2) 17/17 audited theorems use only standard axioms; (3) `dotProduct_pow_ne_zero` is a genuine compiled operator.

**The S1×S4 braid — `power_sum_index` × `dotProduct_pow_ne_zero`:**
- S1's `power_sum_index` bounds a zero index `m ≤ (M + h(a⁻¹))/h(b)` — the bound carries **base-height dependence** (`h(b)` in the denominator, so small base height weakens the bound) plus the hypotheses `h(b) > 0` and *no vanishing proper subsum*, with `κ ≥ 2^tangentExponent(n,q)` via the Vojta tangent chain (`LogTangent → WittVanishing`).
- S4's `dotProduct_pow_ne_zero (ha : a ≠ 0) (a_le : τ(t+5)^card ι · (1 + absLogHeight a) ≤ A) : a ⬝ᵥ b^n ≠ 0` proves power-sum **noncancellation** with a threshold depending only on the *coefficient* height `absLogHeight a` and the effective-subspace function `τ` — **base-height-independent** (no `h(b)` anywhere), via `Subspace.logSize`/`τ` machinery.
- **Braid verdict:** if the hypothesis sets match (both are effective-subspace/Vojta instantiations over number fields — S4's own report flags this semantic comparison as the pending next step), then `dotProduct_pow_ne_zero` *discharges the noncancellation hypothesis of `power_sum_index` unconditionally* whenever the `τ`-threshold on the coefficient vector `a` is met, eliminating both the "no vanishing proper subsum" assumption and the `h(b)`-denominator base-height dependence. The combined statement to compile: `power_sum_index_base_height_free` — index bound with the `h(b)` term replaced by the `τ(t+5)` coefficient threshold. **Braid status: FALSE_BEDROCK_SUSPECT pending hypothesis-matching** (the operator candidate is real and compiled on both sides; the identification is not yet machine-checked).

## Wall 5 (S5) — The Rouché ↔ monotone-phase winding seam

**Surprise:** the `C_21c` Rouché certificate and `DazeCounting.lean`'s monotone-phase winding are the same operator at the seam, but divergent in form (disk zero-count vs line-pair registration).

- **T1:** Both are prototypes of one capacity: the **argument principle / winding number**. Rouché boundary dominance (`|f| + M2r²/2 < |f'|r` on the contour) pins the zero count inside the disk; `velocity_negative` + `count_squeeze`/`lattice_hit` pin the registration count on the lattice. Same capacity: a strictly monotone phase along a closed contour forces a unique winding count.
- **T2 (representation swap):** Disk zero-counting = contour integral `(1/2πi)∮ f'/f`; line-pair registration = signed phase crossings of lattice lines. Swap the representation and both compute the **degree of the phase map** `φ : S¹ → S¹` (or `ℝ → ℝ/2πℤ` in the line case).
- **T3 (inversion flip):** Rouché stated as dominance inverts to *homotopy invariance*: `f_t = f' + t(f−f')` never vanishes on the contour ⇒ winding number constant. Boundary dominance is exactly the homotopy that never crosses zero.
- **T4:** The **single bare-form topological invariant unifying both is the winding number (degree) of the phase map on the contour** — `deg(φ) ∈ ℤ`, computed by contour integration (disk) or by counting signed line-pair registrations (lattice); monotone phase velocity forces `|deg| = 1`, pinned by squeeze. Verdicts: `C_98a` exact rational `3613409394883465528513171/2304000000000000000000000` and `C_21c` 60-digit Rouché AST/R4 PASS (7/7 negative controls): **TRUE_BEDROCK**. The seam as a *proved Lean bridge*: **FALSE_BEDROCK_SUSPECT** — operator-level EXACT, but no bridge theorem formalized this run.

---

## T1–T4 summary table

| Wall | T1 split | T2 swap | T3 flip | T4 tag |
|---|---|---|---|---|
| S1 tower `16(l+3)>59(t+2)` | structural in-certificate (window/pole/slope chain), not a bug | Witt/jet-order parameter swap untested | stay additive in log-height; level collapse needs different count/range | TRUE_BEDROCK for this certificate; FALSE_BEDROCK_SUSPECT as universal claim |
| S1 exponent `91/8` | arithmetic tightening of same majorant | constants `211815584·25·160·(2m+7)` are basis artifacts | `strict` already beats #199; optimality untested | TRUE_BEDROCK as compiled improvement; FALSE_BEDROCK_SUSPECT as method-optimal |
| S1 `O(q log(q+1))` | parameter fix `tailBits` | — | — | TRUE_BEDROCK (compiled) |
| S2 Krein rigidity in ℤ² | ring identities + order; positivity never used | ledger `List ℤ`→`Finset` sums, `FullNorm`→`hW_iso`, `Q_σ`→general signed form | quotient by `ker Q_σ`; Pell orbit: conservation signature-free, boundedness not | 37 theorems TRUE_BEDROCK; DAZE bridge FALSE_BEDROCK_SUSPECT (statement-shape only) |
| S3 4-point witness | 4 points = full capacity of tree condition (Buneman); minimal | Gromov-product representation = S2 `gramE` entries | Strassen duality ⇒ `HasNonTreeFunctional` exists | Fin 4 witness TRUE_BEDROCK; deeper layers (6-point octahedral, Gram-PSD, genus) FALSE_BEDROCK_SUSPECT as "settled" |
| S4 `Q2 < 100` | optimization plateau, no certified limit | degree-2 Fourier basis is a choice | dual LP over moment polytope | FALSE_BEDROCK_SUSPECT (confirmed) |
| S4 degree-3 obstruction | technique-level (fourth-moment route fails) | `L²→L⁴` representation choice | no dual lower-bound certificate exists | FALSE_BEDROCK_SUSPECT (confirmed) |
| S4 abc-lean compile | 50/50 modules, verbatim upstream | — | — | TRUE_BEDROCK (resolves NIGHTFALL gap) |
| S1×S4 braid | both effective-subspace instantiations | `τ(t+5)` coefficient threshold vs `h(b)` denominator | noncancellation discharges subsum hypothesis | FALSE_BEDROCK_SUSPECT pending hypothesis-match; both operators individually TRUE_BEDROCK |
| S5 Rouché ↔ winding | same capacity: argument principle | contour integral vs signed line crossings | boundary dominance = zero-avoiding homotopy | both verifiers TRUE_BEDROCK; Lean bridge FALSE_BEDROCK_SUSPECT (not formalized) |

---

## Future-Back Inversion (SOP-27 Step 3) & Puzzle-Artwork Synthesis — the unified operator

Standing in the solved post-`abc` symbolic calculus — classical Euclidean/Hilbert positivity replaced by signed-defect curvature (S2), non-tree metric functionals (S3), direct Vojta jet-tangent engines (S1), base-height-independent power-sum noncancellation (S4), and phase-winding counting (S5) — the exact unified operator at the center of S1×S2×S3×S4×S5 is:

**The Signed Confinement Operator: a conserved integer-valued current, transported by form-preserving readouts, with a one-sided sign or monotonicity condition on its increments, is rigid — every increment is pinned (forced to vanish, or forced to the unique count).**

Bare form: **conserved total + one-signed entries ⇒ each entry pinned.** Its instances:

| Strike | Conserved current | Transport/readout | Sign/monotone condition | Pinned outcome |
|---|---|---|---|---|
| S1 | Gibbs mean deficit `E` across the window | Vojta jet-tangent chain (`LogTangent→WittVanishing`) | deficit grows ≤ 1/unit; `2(E(L)+P) < E(U)` | window geometry forced: `L < U`, `j > 59d`, `16(l+3) > 59(t+2)` |
| S2 | signed defect ledger `ΣΦ = 0` | `FullNorm` readouts (`chain_eq`), boosts (Brahmagupta) | CAT(0): each `Φ ≤ 0` | `cat0_conserved_flat`: every `Φ = 0` |
| S3 | four-point sum equality (tree-ness) | Strassen-dual functional | max attained once (slack 2) | non-tree functional exists; witness metric pinned |
| S4 | power-sum current `a ⬝ᵥ b^n` | effective-subspace threshold `τ(t+5)` on coefficients | `a ≠ 0`, threshold met | `dotProduct_pow_ne_zero`: current pinned nonzero, base-height-free |
| S5 | phase winding number on contour | boundary dominance / monotone phase velocity | `velocity_negative` | `count_squeeze`: count pinned to exactly one |

The two modes of the operator: **vanishing mode** (S2, and dually S4's noncancellation) and **pinning mode** (S5's unique count, S1's forced window geometry, S3's forced functional). The transport is always by maps preserving the governing form — isometries (`hW_iso`/`FullNorm`), homotopies avoiding zero (Rouché), subspace thresholds (S4), tangent atlases (S1). Signature-freedom is the deep common thread: S2 proved rigidity needs no positivity; S5's winding needs no metric; S1's deficit accounting needs no finished abc premise; S4's threshold needs no base height; S3's functional needs no tree.

## Concrete next-strike targets

1. **S1×S4 braid (highest value):** run the semantic hypothesis-match of `dotProduct_pow_ne_zero` against `power_sum_index` (number-field setting, effective-subspace dependence); if matched, state and compile `power_sum_index_base_height_free` in `abc-improved` — eliminates the `h(b)` denominator and the no-vanishing-subsum hypothesis.
2. **S2 upgrade:** port `SignedDefectCalculus` from `(ℤ², List ℤ)` to `(LinearOrderedCommRing` module, `Finset` sums) with `FullNorm → hW_iso`; import into `DazeConservedCurrent` as a real theorem (`confinement_bridge`), converting the N1 statement-shape bridge into N0.
3. **S5 bridge:** formalize the Rouché/winding template in `Foundation-0/continuum`: boundary dominance ⇒ zero-avoiding homotopy ⇒ winding pinned (`count_squeeze` instantiation over a disk contour).
4. **S1 T2 test:** re-run the exponent optimization under swapped Witt/jet-order parameters (chart parameter, chain length, field-degree multiplier) to falsify or confirm `91/8` as method-optimal — the explicit FALSE_BEDROCK_SUSPECT test.
5. **S3 deeper layer:** formalize the 6-point octahedral condition (Bandelt–Dress split decomposition) and/or the Gram-PSD Schoenberg layer, braiding S3 with S2's `tripod_not_hilbert` — the Hilbert-embed layer between tree-ness and planarity.

---

*No git operations performed; nothing pushed to GitHub. All verdicts read from the five strike reports and summaries in this directory; no heavy verifiers re-run.*
