/- Reading edition
Shows that if the dominant-modulus part of an algebraic exponential sum is ever negative,
then every window of explicit length contains an index where it is quantitatively
negative.
-/

import P.Roth.P.PositivityReductionAssembly
import P.Roth.N.NormalizedNumberFieldLogHeights
import P.Roth.S.ScalarHeightProductAndSumReduction
import P.Roth.H.HeightIntegerPowerScaling
import P.Roth.E.EmbeddingNormHeightLowerBound

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 NumberField

def negativeWindowLength (n d h : ℕ) : ℕ :=
  let Lt := torsionBound2 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := nonvanishingDepth d n (2 * n) (factorialPowBound n (boxSizeBound n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (pigeonholeBound n k (3 ^ (d * (n * gridScale2 n k * hν + 1))) + 2)

def negativeDepthDenominator (n d h : ℕ) : ℕ :=
  let Lt := torsionBound2 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * nonvanishingDepth d n (2 * n) (factorialPowBound n (boxSizeBound n d hν)) hc * 3 ^ (d * h)

private theorem torusMonomial_neg {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    monomialEval x (-b) = (monomialEval x b)⁻¹ := by
  simp [monomialEval, zpow_neg, Finset.prod_inv_distrib]

private theorem torusMonomial_pow_coords {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    monomialEval (fun j => x j ^ q) b = monomialEval x b ^ q := by
  simp only [monomialEval, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem norm_torusMonomial_eq_one {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x)
    (b : Fin n → ℤ) : ‖monomialEval x b‖ = 1 := by
  rw [monomialEval, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem conj_torusMonomial {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x)
    (b : Fin n → ℤ) : starRingEnd ℂ (monomialEval x b) = monomialEval x (-b) := by
  rw [torusMonomial_neg, Complex.inv_eq_conj (norm_torusMonomial_eq_one hx b)]

private theorem onTorus_pow {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x) (q : ℕ) :
    IsOnUnitTorus (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem torusMonomial_zero_extend {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    monomialEval x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      monomialEval (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold monomialEval
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem sum_fin_two_mul_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem sum_add_conj_eq_two_re {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : IsOnUnitTorus x) :
    ∑ s, (a s * monomialEval x (E s) + starRingEnd ℂ (a s) * monomialEval x (-E s)) =
      ((2 * ∑ s, (a s * monomialEval x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← conj_torusMonomial hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem logHeight_mul_le3 {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a * b) ≤ scalarHeight a + scalarHeight b :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).1

private theorem logHeight_add_le2 {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a + b) ≤ scalarHeight a + scalarHeight b + Real.log 2 :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).2

private theorem logHeight_zpow {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    scalarHeight (a ^ i) = |(i : ℝ)| * scalarHeight a :=
  height_zpow_of_logHeight_bridge normalized_log_height_identities K a i

private theorem logHeight_pow3 {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    scalarHeight (a ^ k) = k * scalarHeight a := by
  simpa using logHeight_zpow a k

private theorem logHeight_inv {K : Type} [Field K] [NumberField K] (a : K) :
    scalarHeight a⁻¹ = scalarHeight a := by
  simpa using logHeight_zpow a (-1)

private theorem logHeight_zero2 {K : Type} [Field K] [NumberField K] : scalarHeight (0 : K) = 0 := by
  rw [normalized_log_height_identities.1 K, Height.logHeight₁_zero, zero_div]

private theorem logHeight_neg_one {K : Type} [Field K] [NumberField K] :
    scalarHeight (-1 : K) = 0 := by
  rw [normalized_log_height_identities.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_nat_le_three_pow (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem liouville_norm_sub_one_lower {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : scalarHeight w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have hNonzero : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := exp_neg_degree_mul_height_le_norm K σ (w - 1) hNonzero
  have hh : scalarHeight (w - 1) ≤ A + Real.log 2 := by
    have h1 := logHeight_add_le2 w (-1)
    rw [← sub_eq_add_neg, logHeight_neg_one] at h1
    linarith
  rw [map_sub, map_one] at hL
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hHeightEq : formHeight2 ![w - 1] = scalarHeight (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_nat_le_three_pow _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight2 ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [hHeightEq]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem pow_zpow_comm {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prod_zpow_smul_eq_zpow {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem torsion_of_mem_span_torsion {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (hWitness : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (hWitness j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prod_zpow_smul_eq_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem torsion_of_zpow_torsion {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1

private theorem torusSum_conj_extension {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    laurentPolyEval
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * monomialEval x (E s) + σ (τ (c s)) * monomialEval x (-E s)) := by
  rw [laurentPolyEval, sum_fin_two_mul_split]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem window_index_upper_bound {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (hScaledLe19 : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (hMulLe81 : L * (W + 1) ≤ Lt * (W + 1))
    (hLtLower : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem window_index_lower_bound {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem exists_negative_in_window {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (hAlphaHeightLe : ∀ s, scalarHeight (α s) ≤ h) (hEHeightLe : ∀ s, scalarHeight (e s) ≤ h)
    (hneg : ∃ m₁, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + negativeWindowLength n (Module.finrank ℚ K) h ∧
      (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / negativeDepthDenominator n (Module.finrank ℚ K) h := by
  have hAuxFact : TorsionOrderBoundSpec := exists_bounded_torsion_exponent
  have hRelBasis : MultiplicativeRelationBasisSpec :=
    small_torsion_relations_generate small_height_root_of_unity twice_degree_height_eq_abs_log_sum scalar_height_basic_facts
  have hAuxSpec : BoundedTorusParametrization := exists_torus_multiplicative_param
  have hAux2 : QuantitativeTorusApproximation := quantitative_torus_approximation
  have hMin : TorusLaurentNegativityGapSpec := torus_laurent_negativity_gap_reduction exists_torus_minimizer_critical_eq exists_bounded_laurent_mul_matrix
    leading_coeff_vanishes_of_unbounded_roots charPoly_height_bound_holds root_norm_lower_bound_of_height scalar_height_basic_facts
  have hFact : BasicScalarHeightBounds := scalar_height_basic_facts
  classical
  obtain ⟨L, hLLower, hLLeLt2, hLSpec⟩ := hAuxFact K
  set Lt := torsionBound2 (Module.finrank ℚ K) with hLtDef
  set heightScale := 2 * h * Lt with hRelDef
  set Hc := 2 * h + 2 * h * Lt + 2 with hHcDef
  set D₀ := factorialPowBound n (boxSizeBound n (Module.finrank ℚ K) heightScale) with hDZeroDef
  set δ := nonvanishingDepth (Module.finrank ℚ K) n (2 * n) D₀ Hc with hDeltaDef
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with hkDef2
  set κ := 3 ^ (Module.finrank ℚ K * (n * gridScale2 n k * heightScale + 1)) with hKappaDef2
  have hSigmaNe : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have hTauNe : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have hHeightTau : ∀ x : K, scalarHeight (τ x) = scalarHeight x := (hFact K).2.2.2.2.1 τ
  have hHeightNonneg : ∀ x : K, 0 ≤ scalarHeight x := (hFact K).2.2.1
  have hLLeLt : (L : ℝ) ≤ Lt := by exact_mod_cast hLLeLt2
  have hhNonneg : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (hTauNe s))
  have hNuNe : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have hSigmaMu : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hNormMu : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [hSigmaMu, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hSigmaNe s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (hSigmaNe s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [hSigmaMu, ← hm]
    field_simp
  have hHeightMu : ∀ s, scalarHeight (μ s) ≤ 2 * h := fun s => by
    have h1 := logHeight_mul_le3 (α s) (τ (α s))⁻¹
    rw [logHeight_inv, hHeightTau] at h1
    have := hAlphaHeightLe s
    rw [hμs]; linarith
  have hNuHeight : ∀ s, scalarHeight (ν s) ≤ (heightScale : ℝ) := fun s => by
    rw [hνs, logHeight_pow3, hRelDef]
    have h1 := hHeightMu s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right hLLeLt (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, hbBound, hbRoot, hSpan⟩ := hRelBasis K n ν heightScale hNuNe hNuHeight
  have hTorus : IsOnUnitTorus (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, hNormMu, one_pow]
  have hmono : ∀ c : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [monomialEval, map_prod, map_zpow₀]
  have hProdPow : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, pow_zpow_comm]
  have hiff : ∀ c : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact hSpan c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, hMSpec⟩ := torsion_of_zpow_torsion (∏ j, ν j ^ c j) q hq
        (by rw [← prod_zpow_smul_eq_zpow]; exact torsion_of_mem_span_torsion ν hNuNe b hbRoot _ hmem)
      have hTorsion := hLSpec (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos hLLower hM, by rw [pow_mul, ← hProdPow, hMSpec]⟩
      rw [hmono, hProdPow, hTorsion, map_one]
  obtain ⟨reducedDim, B, y, hsn, hy, hBasisData, hRelations, hExpand⟩ :=
    hAuxSpec n (fun j => σ (ν j)) hTorus r (boxSizeBound n (Module.finrank ℚ K) heightScale) b hbBound hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < reducedDim then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have hEvalCast : ∀ (x : Fin n → ℂ) j, monomialEval x (E j) =
      monomialEval (fun i : Fin reducedDim => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact torusMonomial_zero_extend hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < reducedDim then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have hRestrict : (fun i : Fin reducedDim => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have hYTorus : IsOnUnitTorus y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < reducedDim
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have hSigmaNu2 : ∀ j, σ (ν j) = monomialEval y' (E j) := fun j => by
    rw [hEvalCast, hRestrict]; exact hRelations j
  have hExpBound2 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact hBasisData _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ hLLower, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have hSumEq : ∀ q, modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [modulusLayerSum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have hReEq : ∀ q, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [hSumEq]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have hReNeg : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [hReEq] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [modulusLayerSum, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (hSigmaNe s)),
      Finset.sum_empty] at h1
    simp at h1
  have hRSqPos : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, scalarHeight (c s) ≤ (Hc : ℝ) := fun s => by
    have hRhoLeL : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have hEpsLe : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, hHcDef]; dsimp only
    split_ifs
    · have h1 := logHeight_mul_le3 (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := logHeight_mul_le3 (e s) (α s ^ ε)
      rw [logHeight_pow3] at h1 h2
      have h3 := hHeightMu s
      have h4 := hEHeightLe s
      have h5 := hAlphaHeightLe s
      have hIdentity16 := hHeightNonneg (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right hEpsLe hIdentity16,
        mul_le_mul_of_nonneg_right (hRhoLeL.trans hLLeLt) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [logHeight_zero2]; positivity
  have hCoeffNorm2 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((hFact K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_nat_le_three_pow (Module.finrank ℚ K * Hc))
    have hDegNonneg : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) hDegNonneg
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨expVecs, hee⟩ : ∃ expVecs : Fin (2 * n) → Fin n → ℤ, expVecs = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hEvalTorus : ∀ x : Fin n → ℂ, IsOnUnitTorus x → laurentPolyEval (fun i => σ (cc i)) expVecs x =
      ((2 * ∑ s, (σ (c s) * monomialEval x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := torusSum_conj_extension σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (sum_add_conj_eq_two_re _ E hx)
  have hExpBound : ∀ i j, |expVecs i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact hExpBound2 _ _
    · rw [Pi.neg_apply, abs_neg]; exact hExpBound2 _ _
  have hHeightCc : ∀ i, scalarHeight (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [hHeightTau]; exact hch _
  have hReSum : ∀ q : ℕ, ∑ s, (σ (c s) * monomialEval (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [torusMonomial_pow_coords, ← hSigmaNu2]
  rcases hMin K σ n (2 * n) D₀ Hc cc expVecs hExpBound hHeightCc
      (fun x hx => by rw [hEvalTorus x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, hXsSpec⟩
  · exfalso
    have h1 := hpos _ (onTorus_pow hYTorus q₁)
    rw [hEvalTorus _ (onTorus_pow hYTorus q₁), Complex.ofReal_re, hReSum] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * monomialEval xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := hXsSpec
    rw [hEvalTorus xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : IsOnUnitTorus (fun j => monomialEval xs (E j)) := fun j => norm_torusMonomial_eq_one hxs _
  have hRelImp : ∀ c' : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c' = 1 →
      monomialEval (fun j => monomialEval xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : IsOnUnitTorus (fun i : Fin reducedDim => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := hExpand _ hres c' hc'
    simpa only [hEvalCast] using h1
  have hBoundedImp : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ gridScale2 n k) →
      monomialEval (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomialEval (fun j => σ (ν j)) c' - 1‖ := by
    intro c' hcBound hNonzero
    rw [hmono] at hNonzero ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => hNonzero (by rw [h1, map_one])
    have hProdHeight : scalarHeight (∏ j, ν j ^ c' j) ≤ ((n * gridScale2 n k * heightScale : ℕ) : ℝ) := by
      refine ((hFact K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, scalarHeight (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((gridScale2 n k : ℝ) * (heightScale : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [logHeight_zpow]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ gridScale2 n k := by exact_mod_cast hcBound j
            exact mul_le_mul h1 (hNuHeight j) (hHeightNonneg _) (Nat.cast_nonneg _)
        _ = ((n * gridScale2 n k * heightScale : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := liouville_norm_sub_one_lower σ _ hw1 _ hProdHeight
    rw [hKappaDef2]
    push_cast
    exact h2
  have hkPos : 0 < k := by rw [hkDef2]; exact Nat.succ_pos _
  have hKappaPos : 0 < κ := by rw [hKappaDef2]; positivity
  obtain ⟨q, hqLower, hqUpper, hqz⟩ := hAux2 n (fun j => σ (ν j)) (fun j => monomialEval xs (E j))
    hTorus hz hRelImp k κ hkPos hKappaPos hBoundedImp (N₀ / (2 * L) + 1)
  have hApproxNorm : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * monomialEval xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * monomialEval xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (hCoeffNorm2 s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hReLe := (Complex.re_le_norm _).trans hApproxNorm
  rw [Complex.sub_re] at hReLe
  have hDeltaPos : (0 : ℝ) < δ := by
    rw [hDeltaDef]; unfold nonvanishingDepth; positivity
  have hScaleLe : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have hkEq : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [hkDef2]; push_cast; ring
    rw [hkEq]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have hReUpper : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * monomialEval xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have hIdentity16 : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [modulusLayerSum, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have hRLe : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((hFact K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_nat_le_three_pow (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (hAlphaHeightLe s₀) (Nat.cast_nonneg _)
  have hOneLePow13 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have hRPowLe : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using hOneLePow13
    · simpa using hRLe
  have hConstEq : negativeDepthDenominator n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [hDeltaDef, hDZeroDef, hHcDef, hRelDef, hLtDef]
    simp only [negativeDepthDenominator]
  have hConstCast : (negativeDepthDenominator n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [hConstEq]; push_cast; ring
  have hW : negativeWindowLength n (Module.finrank ℚ K) h = 2 * Lt * (pigeonholeBound n k κ + 2) := by
    rw [hKappaDef2, hkDef2, hDeltaDef, hDZeroDef, hHcDef, hRelDef, hLtDef]
    simp only [negativeWindowLength]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have hModLt := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) hqLower
  have hqSucc : q + 1 ≤ N₀ / (2 * L) + 1 + pigeonholeBound n k κ := hqUpper
  have hScaledLe19 := Nat.mul_le_mul_left (2 * L) hqSucc
  have hMulLe81 := Nat.mul_le_mul_right (pigeonholeBound n k κ + 1) hLLeLt2
  have hLtLower : 1 ≤ Lt := le_trans hLLower hLLeLt2
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact window_index_lower_bound hdm hModLt hm1
  · rw [hW]
    exact window_index_upper_bound hdm hScaledLe19 hMulLe81 hLtLower hρ (Nat.lt_succ_iff.1 hε)
  · have hPowPos : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos hRSqPos _
    have hb := mul_le_mul_of_nonneg_left hRPowLe
      (mul_nonneg hPowPos.le (mul_pos (by norm_num : (0 : ℝ) < 4) hDeltaPos).le)
    rw [hReEq]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left hReUpper hPowPos.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hDeltaPos)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) hDeltaPos)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / negativeDepthDenominator n (Module.finrank ℚ K) h := by
          rw [hConstCast, pow_add, pow_mul]; ring

end ArithmeticCore.Roth2.Positivity2
