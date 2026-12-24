# Stage S1 — JOIN: Fork Reconciliation & Pure-Init Lean 4.36.0 Prover

**Stage:** `S1_JOIN_MISTRAL_LEAN` (fork-join synthesizer & formalizer)
**Inputs reconciled:** `STAGE_S0_FORK_ASTRA.md` (Fork A: Weil–étale/Arakelov
determinant vs FunctionFieldBSD, exact valuation bridge) and
`STAGE_S0_FORK_MISTRAL.md` (Fork B: p-adic BSD regulator ratio, modular-symbol
integrality, archimedean barrier), plus the two foundation reports
(`DISSECTION_FFBSD_VS_WEAKBSD.md`, `UNNORMALIZED_COVOLUME_BRIDGE.md`).
**Deliverables:** clean-room Pure-`Init` Lean 4.36.0 package in
`scratch/pr_stage/pr_math0_bsd_padic_valuation_bridge/pkg/` on branch
`feat/bsd-padic-valuation-and-weil-etale-bridge` (commit `fe81b16`), and the
independent exact verifier `verify_bsd_valuation_bridge.py`.
**Author:** Ahraz Arifuddin <ahraz.arifuddin@gmail.com>

---

## 1. Reconciliation of the two blinded forks

### 1.1 Convergences (both forks independently arrived at the same wall)

1. **The wall after Theorem D is one missing rational structure, and it is
   archimedean-specific.** Fork A (§3, §8): over `ℚ` the rational lattice line
   is `ΩR·ℚ` and the missing assertion is that the analytic vector `c_r`
   descends to it and is primitive at each prime. Fork B (FB-3, FB-4): the
   p-adic height pairing takes values in `ℚ_p` (so `Reg_p ∈ ℚ_p`
   automatically) and the function-field height takes values in `ℤ·log q`
   (so `Reg/(log q)^r` is an integer determinant); only the **real** height
   lattice lacks a `ℚ`-structure. Both forks identify Theorem D(R) —
   `Q(E) = c_r/(Ω·Reg_∞) ∈ ℚ` — as precisely that missing archimedean
   `ℚ`-structure, and both note the p-adic BSD formula moves the barrier
   rather than removing it (the mixed real/p-adic comparison of leading terms
   is (R) again).
2. **Cassels–Tate square order and its sharp strengthening.** Fork A (§4):
   `X[p^∞] ≅ ⊕ᵢ(ℤ/p^{eᵢ})²`, `x_p = 2Σeᵢ`, with the full Selmer layer readout
   `b_n = 2Σmin(eᵢ,n)`, even nonincreasing widths `d_n`, plateau criterion,
   and the sharp interval. Fork B (FB-6): `|Ш|` a perfect square,
   `v_p(|Ш|) ∈ 2ℤ_{≥0}`, and the p-rank evenness `σ_p = dim Ш[p] ∈ 2ℤ_{≥0}`,
   with the exhaustive enumeration showing "square order" is strictly weaker
   than "doubled" (`ℤ/4`, `ℤ/8⊕ℤ/2`, … admit no perfect alternating pairing).
   **Joined statement (formalized):** paired groups have square order AND
   even p-rank; square order alone does not determine the pairing structure
   (`square_order_not_doubled`: `ℤ/4` vs `(ℤ/2)²`, same order 4, p-ranks 1
   vs 2).
3. **The exact valuation splitting and parity law.** Fork A (§4): target
   exponent `B_p + x_p` with `B_p = v_p(C) − 2v_p(t)`; isogeny jump
   `v_p(Q'/Q) = 2j − rD − w` with parity `w + ΔC_p + rD ≡ 0 (mod 2)`.
   Fork B (FB-5): `v_p(Q) = v_p(|Ш|) + Σv_p(c_ℓ) − 2v_p(tors)` and the parity
   law `v_p(Q) ≡ Σ_ℓ v_p(c_ℓ) (mod 2)`. **These are the same identity**:
   Fork A's `B_p + x_p` is Fork B's splitting with `x_p = v_p(|Ш|)`; both
   forks' parity laws coincide because `x_p` and `2t` are even. Formalized as
   `parity_law`, `selmer_rank_identity`, `denominator_bound`,
   `quotient_ratio_eq_arithmetic`, `isogeny_parity`.
4. **Tamagawa and torsion envelopes.** Fork A (§5) gives the full Kodaira
   table with exact `c_ℓ` per fiber and the compact bounds
   `M₂+a+d ≤ v₂(C) ≤ M₂+a+2c+2d`, `M₃ ≤ v₃(C) ≤ M₃+b`; Fork B (FB-8, FB-9)
   gives the semistable law (`c_p = v_p(Δ)` split; `1`/`2` non-split by
   parity), additive `c_p ∣ 4` (so `v_p ≤ 2`), and Mazur's 15 groups with
   denominator costs bounded by `(8,4,2,2)` at `2,3,5,7` and `t ∣ 5040`.
   **Joined and formalized** in `KodairaTamagawa.lean` / `MazurTorsion.lean`
   (additive `c ∣ 12` unifying `v₂ ≤ 2` and `v₃ ≤ 1`; non-split
   `c = gcd(n,2) ∣ 2`; decided component-action counts).
5. **The five test models.** Both forks use 389a1, 433a1, the conductor-2454
   isogeny pair, 5077a1. Fork A certifies exact ranks `2,2,2,2,3` and
   `X[2^∞] = 0` by 2-descent, giving arithmetic `v₂` exponents
   `0,0,0,−1,0`; Fork B independently verifies the isogeny-pair regulator
   ratio `4` and period ratio `1/2`. **Joined:** the `−1` on 2454 model B is
   exactly Fork A's `B₂ = v₂(C) − 2v₂(t) = 1 − 2` with `x₂ = 0`, and exactly
   Fork B's isogeny jump `2j − rD − w = 0 − 2 + 1 = −1` with `j = 0`,
   `r = 2`, `D = 1`, `w = −1`. Both derivations are formalized
   (`five_models_v2_exponents`, `conductor2454_jump`) and cross-checked in
   the verifier (S1, S4).
6. **Function-field vs `ℚ` determinant comparison.** Fork A (§2) isolates
   the exact missing link: the comparison `N(1/q) = q^(χ+d−b)·|D^γ|` with the
   characteristic-prime correction `v_ℓ N(1/q) = v_ℓ|D^γ| − 1_{ℓ=p₀}·f·h`
   and slope balance `χ + d = b − h`; over `ℚ` no constant-field cyclic
   construction exists. Fork B (FB-3) confirms the structural reason:
   heights in `ℤ·log q` make rationality automatic over function fields; over
   `ℚ` the archimedean Frobenius is missing. **Joined and formalized** in
   `WeilEtale.lean` (`slope_balance_pow`, `test_poly_char_prime`,
   `comparison_exponent_law`, `archimedean_barrier`).

### 1.2 Sharp obstructions (agreed by both forks; none removed by this stage)

1. **Archimedean Regulator Transcendence Barrier (r ≥ 2).** At `r = 0`
   modular-symbol integrality anchors `L(E,1)/Ω ∈ ℚ` (Fork B FB-1); at `r = 1`
   Gross–Zagier anchors `L'(E,1)` to one explicit Heegner point height
   (FB-2); at `r ≥ 2` the ratio couples an `r`-th derivative to an `r×r` Gram
   determinant of real-transcendental heights with no known anchor. Fork A
   §7.1 adds the mechanism-level reason: the log-weighted period integral does
   not satisfy the constant-coefficient path relations that make the
   unweighted integral rational. Fork A §3 also proves real approximation
   alone cannot certify even one valuation (positive rationals with prescribed
   valuations are dense). **Status: open; not proved here.**
2. **No finite Frobenius method over `ℚ`.** Fork A §3: a finite rational
   expression in `a^{-s}` is periodic with imaginary period `2π/log a`;
   uniqueness of Dirichlet series forces `n^{2πi/log a} = 1` on the support,
   so two distinct good primes would have rational log ratio — impossible by
   unique factorization. **Formalized** (number-theoretic core):
   `prime_pow_injective`, `archimedean_barrier`, `barrier_decided`.
3. **The mixed comparison of realizations.** Fork A §8: even with exact
   control of the ordinary p-adic leading term at every prime, the comparison
   `v_p(Q) − B_p − x_p = v_p(Q/U_p) + (v_p(U_p) − B_p − x_p)` splits into an
   arithmetic part and a **mixed real/p-adic realization comparison** that
   remains open; at supersingular primes an actual vector leading-term
   comparison is missing (Fork A §7.4: `det((1−F)²) = (1+1/p)²` has valuation
   `−2` as a property of the two-dimensional Euler operator, not of either
   coordinate — formalized as `supersingular_euler_valuation`).
4. **p-adic fragility.** Fork B FB-4: `Reg_p` can vanish or be indefinite
   (exceptional vanishing, `ℒ`-invariant at split multiplicative `p`), in
   contrast to `Reg_∞ > 0` always. **Formalized**: `sylvester_2x2`,
   `reg_p_can_vanish`, `reg_p_can_be_negative`.
5. **Real-data limitation.** Fork A §3: enclosures cannot certify valuations;
   the finite square-window criterion (`square_comparison_criterion`,
   formalized) identifies `Y` with `|Ш|` only once integrality, one-sided
   divisibility and bounds are supplied from elsewhere.

### 1.3 Exact valuation identities (the joined sharp package)

| # | Identity | Formalized as |
|---|---|---|
| V1 | `v_p(A) = x_p + Σ_ℓ v_p(c_ℓ) − 2v_p(t)`, `x_p = 2Σeᵢ` even | `parity_law`, `shaExponent_even`, `denominator_bound` |
| V2 | Parity law `v_p(Q) ≡ Σ_ℓ v_p(c_ℓ) (mod 2)` | `parity_law` |
| V3 | Selmer readout `b_n = 2Σmin(eᵢ,n)`, `d_{n+1} = 2#{i: n<eᵢ}` even, nonincreasing | `layerCount_succ`, `selmerLayer_succ`, `stepWidth_even`, `stepCount_anti` |
| V4 | Plateau `b_{n+1} = b_n ⟺ ∀eᵢ ≤ n`, then `b_n = x_p` | `plateau_iff`, `plateau_reaches_sha` |
| V5 | Sharp interval `b_n ≤ x_p ≤ b_n + (N−n)·d_n` (both ends realized) | `tail_bound`, `sharp_interval`, `interval_low_realized` |
| V6 | Level count `#{eᵢ = n} = (d_n − d_{n+1})/2` | `stepCountLe_succ`, `exact_count_from_steps` |
| V7 | Isogeny jump `v_p(Q'/Q) = 2j − rD − w = v_p(A'/A)`; `x'_p − x_p = 2j − rD − w − ΔC_p + 2Δt_p` | `quotient_ratio_eq_arithmetic`, `isogeny_parity` |
| V8 | Parity `w + ΔC_p + rD ≡ 0 (mod 2)`; interval `0 ≤ j ≤ rD`, steps of two | `isogeny_parity`, `index_interval` |
| V9 | Kernel formula `x_p − x'_p = v_p|X[φ]| − v_p|X'[φ̂]|`; `p ∤ deg φ ⇒` no jump | `jump_kernel_consistency`, `prime_to_degree_no_jump` |
| V10 | Twist `x_p(E/K) = x_p(E) + x_p(E^d) + 1_{p=2}(h−k)`, `h−k` even | `twist_odd_split`, `twist_two_correction_even` |
| V11 | Additive fibers `c ∣ 12` (`v₂ ≤ 2`, `v₃ ≤ 1`); non-split `c = gcd(n,2) ∣ 2`; split `c = n` | `additive_c_dvd_twelve`, `additive_v2_le_two`, `additive_v3_le_one`, `nonsplit_*`, `split_multiplicative_c` |
| V12 | Mazur: 15 groups, `t ∣ 5040`, costs `= 2v_p(t) ≤ (8,4,2,2)`, denominator `∣ 5040²` | `mazur_*` theorems, `torsion_cost_bound` |
| V13 | FF comparison `N(1/q) = q^(χ+d−b)·|D^γ|`; char-prime `v_{p₀} = v_{p₀}|D^γ| − f·h`; slope balance `χ+d = b−h` | `slope_balance_pow`, `test_poly_char_prime`, `comparison_exponent_law` |
| V14 | Archimedean barrier: distinct primes `ℓ₁ ≠ ℓ₂` cannot satisfy `ℓ₁^M = ℓ₂^N` (`M,N ≥ 1`) | `prime_pow_injective`, `archimedean_barrier`, `barrier_decided` |
| V15 | Rank-2 coupling `4·det G = q(e₁+e₂)q(e₁−e₂) − (q(e₁)−q(e₂))²` | `rank2_four_height` |
| V16 | Supersingular `v_p(det((1−F)²)) = −2` | `supersingular_euler_valuation` |
| V17 | Five-model arithmetic `v₂ = 0,0,0,−1,0`; 2454 jump `v₂(Q'/Q) = −1`, equal Sha | `five_models_v2_exponents`, `conductor2454_jump` |

---

## 2. The Pure-Init Lean 4.36.0 package

**Location:** `scratch/pr_stage/pr_math0_bsd_padic_valuation_bridge/pkg/`
**Branch:** `feat/bsd-padic-valuation-and-weil-etale-bridge`, commit `fe81b16`
(author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`; no push, no
PR created).
**Hygiene of the package:** zero Mathlib (`import Init` only), zero `sorry`,
zero custom `axiom`, zero `native_decide` (grep-verified), standard axioms
only, `-DwarningAsError=true` + `autoImplicit=false`, toolchain pinned to
`leanprover/lean4:v4.36.0`. No absolute paths, no internal IDs, no
model/CLI/vendor names, no co-author trailers in any committed file
(grep-audited).

### 2.1 Zero overlap with math0#284

The three foundation files (`GramCovolume.lean`, `BsdQuotientIsogeny.lean`,
`ExplicitFormulaSeparation.lean`) formalize: 2×2/3×3 Gram determinant algebra
(`det_mul`, `gram_covolume`, `regulator_law`, `dual_index`, `det_rescale`), the
isogeny-invariance bookkeeping over `Rat` (`quotient_isogeny_invariant`,
`reg_index`, `selmer_bookkeeping`, `index_core`), the isogeny-class row tables
(`class11a_invariant` … `class2454_regsha_jumps`), the explicit-formula jet
calculus (`Jet`, `riesz`, `window`, `leading_from_power_sums₂/₃`), and
`constant_curve_leading_term`. **None of these theorems, definitions, or
statements is repeated here.** The present package works at a different level:
a kernel-decidable valuation function on `Nat` with proved spec/maximality/
multiplicativity, list-combinatorial Cassels–Tate readout, decidable
Kodaira/Mazur tables, `Int`-exponent jump identities, prime-power
injectivity, and determinant identities proved by expansion — all with
distinct names and distinct statements. The regulator covolume laws
(`det(MᵀGM) = (det M)² det G` etc.) are deliberately **not** re-proved; the
rank-2 identity here (`rank2_four_height`) is the four-height polynomial
identity, which does not appear in the foundation files.

### 2.2 Module and theorem inventory (125 theorems/examples)

- `PadicValuation.lean` (38): `vpGo`/`vp` (fuel-based, `decide`-reducible),
  `vpGo_spec`, `vp_spec`, `vpGo_max`, `vp_max`, `le_vp_of_dvd`, `strip_factor`,
  `no_overdivide`, `vp_mul` (under `Euclid`), `vp_pow`,
  `vp_eq_zero_of_not_dvd`, 19 decided valuation examples, `parity_law`,
  `selmer_rank_identity`, `denominator_bound`, `conductor2454_modelA_v2`,
  `conductor2454_modelB_v2`, `five_models_v2_exponents`.
- `CasselsTate.lean` (29): `pairedOrder_square`, `shaExponent_even`,
  `pairedPRank_even`, `square_order_not_doubled`, cons equations,
  `layerCount_zero`, `selmerLayer_zero`, `layerCount_succ`,
  `selmerLayer_succ`, `stepWidth_even`, `selmerLayer_monotone`,
  `stepCount_anti`, `stepCount_eq_zero_iff`, `plateau_iff`,
  `plateau_reaches_sha`, `selmerLayer_le_sha`, `stepCountLe_succ`,
  `exact_count_from_steps`, `layerCount_map_cap`, `interval_low_realized`,
  `tail_bound`, `sharp_interval_nat`, `sharp_interval`.
- `KodairaTamagawa.lean` (15): `additive_c_pos`, `additive_c_dvd_twelve`,
  `additive_v2_le_two`, `additive_v3_le_one`, `split_multiplicative_c`,
  `nonsplit_multiplicative_c`, `nonsplit_c_dvd_two`, `nonsplit_v2_le_one`,
  `gcd_two_values`, `inversion_fixes_gcd`, `klein_fixed_counts`,
  `I0star_options_match`, `fiber_v2_bound`, `fiber_v3_bound`,
  `compact_v2_bound`.
- `MazurTorsion.lean` (11): `mazur_count`, `mazur_orders_dvd_5040`,
  `mem_mazur_dvd_5040`, `mazur_denominator_bound`, `mem_mazur_denominator`,
  `mazur_max_costs`, `mazur_no_large_primes`, `mazur_costs_match_vp`,
  `torsion_cost_bound`, `torsion_denominator_even`, `worst_case_denominator`.
- `WeilEtale.lean` (9): `Prime` (structure), `Prime.dvd_of_dvd_pow`,
  `Prime.eq_of_dvd`, `prime_pow_injective`, `archimedean_barrier`,
  `barrier_decided`, `slope_balance_pow`, `test_poly_char_prime`,
  `test_poly_char_prime_decided`, `comparison_exponent_law`.
- `IsogenyTwist.lean` (9): `quotient_ratio_eq_arithmetic`, `isogeny_parity`,
  `index_interval`, `jump_kernel_consistency`, `prime_to_degree_no_jump`,
  `twist_odd_split`, `twist_two_correction_even`, `conductor2454_jump`,
  `conductor2454_jump_laws`.
- `HeightDeterminants.lean` (14): `diff_of_squares`, `rank2_four_height`,
  `rank2_four_height_decided`, `sq_nonneg`, `sylvester_2x2`,
  `reg_p_can_vanish`, `reg_p_can_be_negative`, `hadamard_2x2`,
  `not_dvd_succ`, `supersingular_euler_valuation`,
  `supersingular_euler_decided`, `square_window_core`,
  `square_window_scaled`, `square_comparison_criterion`.

### 2.3 Build and kernel-replay receipts

All run inside `pkg/` under the pinned `leanprover/lean4:v4.36.0` toolchain:

- `lake build --wfail` — **PASS** (16 jobs, warnings-as-errors).
- `lake env leanchecker -v <module>` — **PASS** on all 7 modules.
- `lake env leanchecker --fresh <module>` — **PASS** on all 7 modules.

### 2.4 Independent exact verifier

`verify_bsd_valuation_bridge.py` (repo root): integer/`Fraction` arithmetic
only, zero float literals, zero bare asserts (every check raises with a
message), whitelisted imports, no eval/exec, fixed-seed LCG for deterministic
test data, and a self-audit (S0) of its own source. **12,461 checks PASS**,
sections S0–S6 mirroring the seven Lean modules (valuation splitting on the
five models; exhaustive Cassels–Tate readout over 45 exponent multisets;
Kodaira/Mazur tables and compact bounds; isogeny/twist jumps; prime-power
injectivity exhaustive for primes ≤ 20 with exponents ≤ 8, slope balance,
characteristic-prime correction; rank-2 identity over `Int` and `Fraction`,
regulator asymmetry, supersingular valuations, square windows).

**3× R4 byte-identical:** runs with `PYTHONHASHSEED=1,2,3` under
`python3 -OO -B`, plus an additional `PYTHONHASHSEED=7 python3 -I -B -W error`
run — all four outputs byte-identical (`cmp` clean, empty stderr).

- verifier output SHA-256:
  `3c61ed9f9ea4a0cf48b3f56c738ee79d10cf221aa607379441d524323ce0f3b5`
  (retained as `verifier_output.txt`)
- verifier source SHA-256:
  `3d04ad2b3c34caea49a0200ccaa1542cce558dbcdcdcfa30af93967ba9ca6ded`

---

## 3. Honest scope

**Proved and machine-checked here:** the valuation function and its laws; the
splitting/parity/Selmer-rank identities; the full Cassels–Tate readout
combinatorics (square order, even p-rank, layers, steps, plateau, level
counts, sharp interval with both ends realized); the Kodaira and Mazur tables
with their exact valuation envelopes and compact bounds; the isogeny and
quadratic-twist jump identities with parity, interval, kernel consistency and
the exact conductor-2454 numbers; the function-field comparison exponent laws
with the characteristic-prime correction; the number-theoretic core of the
archimedean barrier (prime-power injectivity and the commensurability
contradiction); the rank-2 four-height identity, Sylvester positivity vs
p-adic indefiniteness, the supersingular Euler-factor valuation, and the
discreteness-of-squares criterion.

**Not proved here (unchanged from both forks):** strong BSD for any curve of
rank ≥ 2; Theorem D(R) (`Q(E) ∈ ℚ`); Theorem D(V) as a statement about actual
L-values; the p-adic BSD formula itself; any comparison of cohomology
theories over `Spec ℤ`. Classical inputs (Cassels–Tate duality, Mazur's
theorem, the Kodaira–Néron classification, Tate's algorithm, Schneider /
Perrin-Riou p-adic heights, Manin–Shokurov, Gross–Zagier) enter as
hypotheses, as decided finite tables, or as cited framework, exactly as
labeled in each module and in §1 above. The Lean modules are theorems of
integer arithmetic, lists and decidable finite computations; they do not
construct elliptic curves, the Cassels–Tate pairing, or Selmer groups.

**Bottom line.** The two blinded forks converge on a single wall — the missing
archimedean `ℚ`-structure on the height lattice — and on a single sharp
package of exact valuation identities that any proof of Theorem D(R)+(V) must
reproduce prime by prime. That package is now formalized in Pure-`Init` Lean
4.36.0 with kernel-replay verification and an independent byte-identical
exact verifier, staged on `feat/bsd-padic-valuation-and-weil-etale-bridge`
with zero overlap against the foundation files. No new case of strong BSD is
asserted.
