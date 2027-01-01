import Ising.PaperI.Arithmetic.Algebraization.Igusa

/-!
# Igusa's theorem for arbitrary compatible chains (audit IG1)

`manuscript/ising_obstructions_combined.tex`, Appendix D.3, l.3146 (cited from Igusa,
pp. 103-105): the Kummer-coordinate extensions of `F₂(x)`, `x = j⁻¹`, have separable degrees
`2^{m-2}` and cyclic Galois groups of those orders. The library proves this for the chain it
constructs (`combQX_igusa_constructed`); the two statements below give it for EVERY compatible
chain `P_m` of points of exact order `2^m` on `E_x : Y² + XY = X³ + x`, inside an algebraic
closure `Ω̄` of `F₂((x))`.

Both statements are proved here:

* `combQX_igusa_general_field`: `F₂(x)(T_m) = K_{2^{m-2}}` for every compatible chain,
  `T_m = X(P_m)^{2^m}`.
* `combQX_igusa_finSepDegree`: if `F₂(x)(u^{2ⁿ})/F₂(x)` is separable, the separable degree of
  `F₂(x)(u)/F₂(x)` is `[F₂(x)(u^{2ⁿ}) : F₂(x)]` (the extension `F₂(x)(u)/F₂(x)(u^{2ⁿ})` is
  purely inseparable).

## Proofs

`combQX_igusa_general_field`. Write `X_k = combR_thetaX_igusaX k` (`X_{k+2}` of the
manuscript) and `p_k` for its minimal polynomial over `F₂(x)`, of degree `2^k`
(`combQX_ig_minpoly_natDegree`, from `combR_thetaX_igusaX_field` and `combR_Kx_finrank`).
1. `combQX_ig_chain`: every `P j` is affine, `P j = (U j, V j)` with `U j ≠ 0`, and the
   Kummer coordinates `T j = (U j)^{2^{j+2}}` satisfy `T 0 = x` and
   `T (j+1)² + T j · T (j+1) + x^{2^{j+2}} = 0` (`combI_igusa_two_torsion`,
   `combI_igusa_T_two`, `combI_igusa_T_rec`).
2. `combQX_ig_root`: every `T k` is a root of `p_k`. The doubling polynomial
   `q(Y) = Y^{2^k} p_k((Y² + x^{2^{k+2}})/Y)` (`combQX_ig_q`) is monic of degree `2^{k+1}`
   and vanishes at `X_{k+1}` (`combR_thetaX_igusaX_rec`), so `q = p_{k+1}`; it vanishes at
   `T (k+1)` because `(T (k+1)² + x^{2^{k+2}})/T (k+1) = T k` is a root of `p_k`.
3. `combQX_ig_field`: a root `t ∈ Ω̄` of `p_k` is the image of `X_k` under an embedding
   `F₂(x)(X_k) → Ω̄` (`IntermediateField.algHomAdjoinIntegralEquiv`); its image is `K_{2^k}`
   since `K_{2^k}/F₂(x)` is normal (`combR_Kx_galois`, `AlgHom.fieldRange_of_normal`), so
   `F₂(x)(t) ⊆ K_{2^k}`, with equality by comparing degrees.
No automorphism of `Ω̄` is used (`Ω̄` is not algebraic over `F₂(x)`).

`combQX_igusa_finSepDegree`. Let `K = F₂(x)(u)` and `E ⊆ K` the copy of `F₂(x)(u^{2ⁿ})`
(`IntermediateField.restrict`). `E/F₂(x)` is separable, so its separable degree is its degree
(`Field.finSepDegree_eq_finrank_of_isSeparable`); `K = E(u)` with `u^{2ⁿ} ∈ E` is purely
inseparable over `E` (`IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem`), so
`Field.finSepDegree E K = 1`; conclude with `Field.finSepDegree_mul_finSepDegree_of_isAlgebraic`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "Ω̄" => AlgebraicClosure (LaurentSeries (ZMod 2))

/-! ## The doubling polynomial -/

/-- For a polynomial `p = ∑ pᵢ Yⁱ` of degree `d` and a constant `c`, the polynomial
`Y^d p((Y² + c)/Y) = ∑_{i ≤ d} pᵢ (Y² + c)ⁱ Y^{d-i}`. -/
def combQX_ig_q {F : Type*} [Field F] (p : Polynomial F) (c : F) : Polynomial F :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i) * (Polynomial.X ^ 2 + Polynomial.C c) ^ i *
      Polynomial.X ^ (p.natDegree - i)

/-- Evaluation of the doubling polynomial: for `z ≠ 0`,
`q(z) = z^d p((z² + c)/z)`, `d = deg p`. -/
theorem combQX_ig_q_aeval {F L : Type*} [Field F] [Field L] [Algebra F L] (p : Polynomial F)
    (c : F) {z : L} (hz : z ≠ 0) :
    Polynomial.aeval z (combQX_ig_q p c) =
      z ^ p.natDegree * Polynomial.aeval ((z ^ 2 + algebraMap F L c) / z) p := by
  rw [combQX_ig_q, map_sum, Polynomial.aeval_eq_sum_range (p := p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hd : z ^ p.natDegree = z ^ (p.natDegree - i) * z ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.smul_def, div_pow, hd]
  field_simp

/-- For monic `p` of degree `d`, the doubling polynomial is monic of degree at most `2d`. -/
theorem combQX_ig_q_monic {F : Type*} [Field F] {p : Polynomial F} (hp : p.Monic) (c : F) :
    (combQX_ig_q p c).Monic ∧ (combQX_ig_q p c).natDegree ≤ 2 * p.natDegree := by
  have hdeg : ∀ i ≤ p.natDegree, (Polynomial.C (p.coeff i) *
      (Polynomial.X ^ 2 + Polynomial.C c) ^ i *
        Polynomial.X ^ (p.natDegree - i)).natDegree ≤ p.natDegree + i := by
    intro i hi
    compute_degree
    omega
  have hle : (combQX_ig_q p c).natDegree ≤ 2 * p.natDegree :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (hdeg i
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega)
  refine ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle ?_, hle⟩
  rw [combQX_ig_q, Polynomial.finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero,
    zero_add]
  · have hm : ((Polynomial.X ^ 2 + Polynomial.C c) ^ p.natDegree).Monic :=
      (Polynomial.monic_X_pow_add_C c two_ne_zero).pow _
    have hn : ((Polynomial.X ^ 2 + Polynomial.C c) ^ p.natDegree).natDegree =
        2 * p.natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow_add_C, mul_comm]
    rw [hp.coeff_natDegree, map_one, one_mul, Nat.sub_self, pow_zero, mul_one, ← hn]
    exact hm.coeff_natDegree
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg i hi'.le).trans_lt (by omega))

/-! ## The theta elements and their minimal polynomials -/

/-- The theta element `X_{k+2}` is algebraic over `F₂(x)` with minimal polynomial of degree
`2^k = [K_{2^k} : F₂(x)]`. -/
theorem combQX_ig_minpoly_natDegree (k : ℕ) :
    IsIntegral 𝔽 (combR_thetaX_igusaX k) ∧
      (minpoly 𝔽 (combR_thetaX_igusaX k)).natDegree = 2 ^ k := by
  have key : ∀ y : Ω, Module.finrank 𝔽 (IntermediateField.adjoin 𝔽 {y}) = 2 ^ k →
      IsIntegral 𝔽 y ∧ (minpoly 𝔽 y).natDegree = 2 ^ k := by
    intro y hfr
    have : FiniteDimensional 𝔽 (IntermediateField.adjoin 𝔽 {y}) :=
      Module.finite_of_finrank_pos (by rw [hfr]; positivity)
    have h1 : IsIntegral 𝔽 (IntermediateField.AdjoinSimple.gen 𝔽 y) := IsIntegral.of_finite 𝔽 _
    have hint : IsIntegral 𝔽 y :=
      (IntermediateField.isIntegral_iff (x := IntermediateField.AdjoinSimple.gen 𝔽 y)).mp h1
    exact ⟨hint, by rw [← IntermediateField.adjoin.finrank hint, hfr]⟩
  exact key _ (by rw [combR_thetaX_igusaX_field, combR_Kx_finrank])

/-- **Conjugates of the theta elements.** If `T_0 = x` and `T_{j+1} ≠ 0` satisfy the Kummer
recurrence `T_{j+1}² + T_j T_{j+1} + x^{2^{j+2}} = 0` in `Ω̄`, then every `T_k` is a root of the
minimal polynomial of `X_{k+2}` over `F₂(x)`: the minimal polynomial of `X_{k+3}` is the
doubling polynomial `Y^{2^k} p_k((Y² + x^{2^{k+2}})/Y)` of that of `X_{k+2}`. -/
theorem combQX_ig_root (T : ℕ → Ω̄) (h0 : T 0 = algebraMap Ω Ω̄ combI2_x)
    (hne : ∀ j, T (j + 1) ≠ 0)
    (hrec : ∀ j, T (j + 1) ^ 2 + T j * T (j + 1) + algebraMap Ω Ω̄ combI2_x ^ 2 ^ (j + 2) = 0)
    (k : ℕ) : Polynomial.aeval (T k) (minpoly 𝔽 (combR_thetaX_igusaX k)) = 0 := by
  have := modTwo_laurent_charP
  have hK : CharP Ω̄ 2 := charP_of_injective_algebraMap (algebraMap Ω Ω̄).injective 2
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have h2' : (2 : Ω̄) = 0 := CharTwo.two_eq_zero
  induction k with
  | zero =>
    rw [h0, Polynomial.aeval_algebraMap_apply, ← combR_thetaX_igusaX_zero, minpoly.aeval,
      map_zero]
  | succ k ih =>
    obtain ⟨hint, hdeg⟩ := combQX_ig_minpoly_natDegree k
    set p := minpoly 𝔽 (combR_thetaX_igusaX k) with hp
    set c : 𝔽 := RatFunc.X ^ 2 ^ (k + 2) with hc
    obtain ⟨hint', hdeg'⟩ := combQX_ig_minpoly_natDegree (k + 1)
    obtain ⟨hmon, hle⟩ := combQX_ig_q_monic (p := p) (minpoly.monic hint) c
    have hcΩ : algebraMap 𝔽 Ω c = combI2_x ^ 2 ^ (k + 2) := by
      rw [hc, map_pow, combI2_x_eq_aux]
    have hcΩ' : algebraMap 𝔽 Ω̄ c = algebraMap Ω Ω̄ combI2_x ^ 2 ^ (k + 2) := by
      rw [IsScalarTower.algebraMap_apply 𝔽 Ω Ω̄, hcΩ, map_pow]
    have hX : Polynomial.aeval (combR_thetaX_igusaX (k + 1)) (combQX_ig_q p c) = 0 := by
      have hne' := combR_thetaX_igusaX_ne_zero (k + 1)
      have e : (combR_thetaX_igusaX (k + 1) ^ 2 + algebraMap 𝔽 Ω c) /
          combR_thetaX_igusaX (k + 1) = combR_thetaX_igusaX k := by
        rw [div_eq_iff hne', hcΩ]
        linear_combination combR_thetaX_igusaX_rec k -
          combR_thetaX_igusaX k * combR_thetaX_igusaX (k + 1) * h2
      rw [combQX_ig_q_aeval p c hne', e, hp, minpoly.aeval, mul_zero]
    have hq : combQX_ig_q p c = minpoly 𝔽 (combR_thetaX_igusaX (k + 1)) :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint') hmon
        (minpoly.dvd 𝔽 _ hX) (by rw [hdeg', pow_succ]; rw [hdeg] at hle; omega)
    have e : (T (k + 1) ^ 2 + algebraMap 𝔽 Ω̄ c) / T (k + 1) = T k := by
      rw [div_eq_iff (hne k), hcΩ']
      linear_combination hrec k - T k * T (k + 1) * h2'
    rw [← hq, combQX_ig_q_aeval p c (hne k), e, ih, mul_zero]

/-- **A conjugate of `X_{k+2}` generates the theta field.** If `t ∈ Ω̄` is a root of the minimal
polynomial of `X_{k+2}` over `F₂(x)`, then `F₂(x)(t) = K_{2^k}` inside `Ω̄`: the embedding
`F₂(x)(X_{k+2}) → Ω̄`, `X_{k+2} ↦ t`, has image `K_{2^k}` because `K_{2^k}/F₂(x)` is normal. -/
theorem combQX_ig_field (k : ℕ) (t : Ω̄)
    (ht : Polynomial.aeval t (minpoly 𝔽 (combR_thetaX_igusaX k)) = 0) :
    IntermediateField.adjoin 𝔽 {t} =
      (thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄) := by
  set Xb := algebraMap Ω Ω̄ (combR_thetaX_igusaX k)
  obtain ⟨hint, -⟩ := combQX_ig_minpoly_natDegree k
  have hminX : minpoly 𝔽 Xb = minpoly 𝔽 (combR_thetaX_igusaX k) :=
    minpoly.algebraMap_eq (algebraMap Ω Ω̄).injective _
  have hintX : IsIntegral 𝔽 Xb := hint.algebraMap
  have hL : IntermediateField.adjoin 𝔽 {Xb} =
      (thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄) := by
    rw [← combR_thetaX_igusaX_field k, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  have := (combR_Kx_galois k).1
  have hgal : IsGalois 𝔽 ↥(IntermediateField.adjoin 𝔽 {Xb}) := by
    rw [hL]
    exact IsGalois.of_algEquiv (IntermediateField.equivMap _ _)
  have hmem : t ∈ (minpoly 𝔽 Xb).aroots Ω̄ := by
    rw [Polynomial.mem_aroots, hminX]
    exact ⟨minpoly.ne_zero hint, ht⟩
  let φ := (IntermediateField.algHomAdjoinIntegralEquiv 𝔽 hintX).symm ⟨t, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen 𝔽 Xb) = t :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen 𝔽 hintX _
  have htmem : t ∈ IntermediateField.adjoin 𝔽 {Xb} := by
    rw [← AlgHom.fieldRange_of_normal φ, ← hφ]
    exact ⟨_, rfl⟩
  have hle : IntermediateField.adjoin 𝔽 {t} ≤ IntermediateField.adjoin 𝔽 {Xb} :=
    IntermediateField.adjoin_simple_le_iff.mpr htmem
  have : FiniteDimensional 𝔽 (IntermediateField.adjoin 𝔽 {Xb}) :=
    IntermediateField.adjoin.finiteDimensional hintX
  have hint_t : IsIntegral 𝔽 t := (IntermediateField.isIntegral_iff).mp
    (IsIntegral.of_finite 𝔽 (⟨t, htmem⟩ : IntermediateField.adjoin 𝔽 {Xb}))
  have hmin_t : minpoly 𝔽 t = minpoly 𝔽 Xb :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hintX)
      (by rw [hminX]; exact ht) (minpoly.monic hintX)).symm
  exact IntermediateField.eq_of_le_of_finrank_eq hle (by
    rw [IntermediateField.adjoin.finrank hint_t, IntermediateField.adjoin.finrank hintX, hmin_t])

/-! ## Kummer coordinates of an arbitrary compatible chain -/

/-- **Kummer coordinates of a compatible chain.** Over a field of characteristic two, let
`P_m` (`P k = P_{k+2}`) be points of exact order `2^m` of `E_x : Y² + XY = X³ + x` with
`[2]P_{m+1} = P_m`. Then `X(P_m) = U k ≠ 0`, and the Kummer coordinates
`T_m = X(P_m)^{2^m}` satisfy `T_2 = x` and `T_{m+1}² + T_m T_{m+1} + x^{2^m} = 0`. -/
theorem combQX_ig_chain {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {x : K}
    (P : ℕ → (combI_igusaCurve x).toAffine.Point)
    (hstep : ∀ k, 2 • P (k + 1) = P k) (hord : ∀ k, addOrderOf (P k) = 2 ^ (k + 2)) :
    ∃ U : ℕ → K, (∀ k, U k ≠ 0) ∧
      (∀ k (u v : K) (h : (combI_igusaCurve x).toAffine.Nonsingular u v),
        P k = .some u v h → u = U k) ∧
      U 0 ^ 2 ^ (0 + 2) = x ∧
      ∀ j, (U (j + 1) ^ 2 ^ (j + 1 + 2)) ^ 2 +
        U j ^ 2 ^ (j + 2) * U (j + 1) ^ 2 ^ (j + 1 + 2) + x ^ 2 ^ (j + 2) = 0 := by
  have hne : ∀ k, P k ≠ 0 := by
    intro k hk
    have h1 := hord k
    rw [hk, addOrderOf_zero] at h1
    exact (Nat.one_lt_two_pow (by omega : k + 2 ≠ 0)).ne h1
  have hex : ∀ k, ∃ (u v : K) (h : (combI_igusaCurve x).toAffine.Nonsingular u v),
      P k = .some u v h := by
    intro k
    cases hk : P k with
    | zero => exact absurd hk (hne k)
    | some u v h => exact ⟨u, v, h, rfl⟩
  choose U V H hUV using hex
  have hU : ∀ k, U k ≠ 0 := by
    intro k h0
    have h2 : 2 • P k = 0 := by
      rw [two_nsmul, hUV k]
      exact (combI_igusa_two_torsion (H k)).mpr h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [hord k] at hdvd
    have h4 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
    have := Nat.le_of_dvd two_pos hdvd
    have := Nat.one_le_two_pow (n := k)
    omega
  refine ⟨U, hU, fun k u v h hk ↦ ?_, ?_, fun j ↦ ?_⟩
  · rw [hUV k] at hk
    exact ((WeierstrassCurve.Affine.Point.some.inj hk).1).symm
  · obtain ⟨X₁, Y₁, h₁, hd, -⟩ := combI_igusa_double (H 0) (hU 0)
    have h4 : 2 • (2 • P 0) = 0 := by
      rw [smul_smul, show 2 * 2 = addOrderOf (P 0) by rw [hord 0]; norm_num]
      exact addOrderOf_nsmul_eq_zero _
    rw [two_nsmul (P 0), hUV 0, hd, two_nsmul] at h4
    have hX₁ : X₁ = 0 := (combI_igusa_two_torsion h₁).mp h4
    subst hX₁
    rw [show 2 ^ (0 + 2) = 4 by norm_num]
    exact combI_igusa_T_two hd
  · have hd : WeierstrassCurve.Affine.Point.some (U (j + 1)) (V (j + 1)) (H (j + 1)) +
        .some (U (j + 1)) (V (j + 1)) (H (j + 1)) = .some (U j) (V j) (H j) := by
      rw [← hUV, ← hUV, ← two_nsmul, hstep]
    exact combI_igusa_T_rec hd (hU (j + 1)) (j + 2)

open Classical in
/-- **Igusa's Kummer tower for an arbitrary compatible chain** (IG1, l.3146; the argument of
l.3156-3169 applied to any chain). Let `P_m` (`P k = P_{k+2}`) be points of exact order `2^m`
on `E_x : Y² + XY = X³ + x` over an algebraic closure of `F₂((x))` with `[2]P_{m+1} = P_m`.
Then the Kummer coordinate `T_m = X(P_m)^{2^m}` generates the theta field:
`F₂(x)(T_m) = K_{2^{m-2}}`. -/
theorem combQX_igusa_general_field
    (P : ℕ → (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Point)
    (hstep : ∀ k, 2 • P (k + 1) = P k) (hord : ∀ k, addOrderOf (P k) = 2 ^ (k + 2))
    (k : ℕ) (u v : Ω̄)
    (h : (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Nonsingular u v)
    (hP : P k = .some u v h) :
    IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)} =
      (thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄) := by
  have := modTwo_laurent_charP
  have hK : CharP Ω̄ 2 := charP_of_injective_algebraMap (algebraMap Ω Ω̄).injective 2
  obtain ⟨U, hU0, huniq, hbase, hrec⟩ := combQX_ig_chain P hstep hord
  rw [huniq k u v h hP]
  exact combQX_ig_field k _ (combQX_ig_root (fun j ↦ U j ^ 2 ^ (j + 2)) hbase
    (fun j ↦ pow_ne_zero _ (hU0 _)) hrec k)

/-- **Separable degree of a Kummer coordinate.** If `F₂(x)(u^{2ⁿ})` is separable over
`F₂(x)`, then the separable degree of `F₂(x)(u)/F₂(x)` equals `[F₂(x)(u^{2ⁿ}) : F₂(x)]`:
`F₂(x)(u)` is purely inseparable over `F₂(x)(u^{2ⁿ})`. -/
theorem combQX_igusa_finSepDegree (u : Ω̄) (n : ℕ)
    (hsep : Algebra.IsSeparable 𝔽 ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ n})) :
    Field.finSepDegree 𝔽 ↥(IntermediateField.adjoin 𝔽 {u}) =
      Module.finrank 𝔽 ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ n}) := by
  set K := IntermediateField.adjoin 𝔽 {u}
  set E' := IntermediateField.adjoin 𝔽 {u ^ 2 ^ n}
  have hle : E' ≤ K := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self 𝔽 u) _)
  let E := IntermediateField.restrict hle
  let e : E' ≃ₐ[𝔽] E := IntermediateField.restrictAlgEquiv hle
  have : Algebra.IsSeparable 𝔽 E := Algebra.IsSeparable.of_algHom 𝔽 _ e.symm.toAlgHom
  have h1 : Field.finSepDegree 𝔽 E = Module.finrank 𝔽 E' := by
    rw [Field.finSepDegree_eq_finrank_of_isSeparable, ← e.toLinearEquiv.finrank_eq]
  have hint0 : IsIntegral 𝔽 (u ^ 2 ^ n) := by
    have := (Algebra.IsSeparable.isSeparable 𝔽
      (IntermediateField.AdjoinSimple.gen 𝔽 (u ^ 2 ^ n))).isIntegral
    exact (IntermediateField.isIntegral_iff).mp this
  have hint : IsIntegral 𝔽 u := IsIntegral.of_pow (pow_pos two_pos n) hint0
  have : FiniteDimensional 𝔽 K := IntermediateField.adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := 𝔽) E
  set u' : K := IntermediateField.AdjoinSimple.gen 𝔽 u
  have hpow : u' ^ 2 ^ n ∈ E := (IntermediateField.mem_restrict hle _).mpr
    (IntermediateField.mem_adjoin_simple_self 𝔽 _)
  have hgen : IntermediateField.adjoin 𝔽 {u'} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hmap : (IntermediateField.adjoin 𝔽 {u'}).map K.val = K := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    have hx' : x ∈ (IntermediateField.adjoin 𝔽 {u'}).map K.val := by
      rw [hmap]
      exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have hyx' : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hyx']
  have htop : IntermediateField.adjoin E {u'} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := 𝔽), eq_top_iff, ← hgen,
      IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self E u'
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap 𝔽 E).injective 2
  have : ExpChar E 2 := ExpChar.prime Nat.prime_two
  have hpi : IsPurelyInseparable E (IntermediateField.adjoin E {u'}) :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem E K 2).mpr
      ⟨n, ⟨⟨_, hpow⟩, rfl⟩⟩
  have h2 : Field.finSepDegree E K = 1 := by
    rw [← Field.finSepDegree_eq_of_equiv E (⊤ : IntermediateField E K) K
      IntermediateField.topEquiv, ← htop]
    exact IsPurelyInseparable.finSepDegree_eq_one _ _
  rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic 𝔽 E K, h1, h2, mul_one]

end

end Ising3D
