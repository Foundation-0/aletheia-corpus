/- Reading edition
Combines identities for monomials on the complex unit torus, height estimates, torsion
relations, and index bounds in a conditional reduction.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs
import P.Roth.N.NormalizedNumberFieldLogHeights
import P.Roth.S.ScalarHeightProductAndSumReduction
import P.Roth.H.HeightIntegerPowerScaling
import P.Roth.E.EmbeddingNormHeightLowerBound

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem monomial_eval_neg {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    monomialEval x (-b) = (monomialEval x b)⁻¹ := by
  simp [monomialEval, zpow_neg, Finset.prod_inv_distrib]

private theorem monomial_eval_pow {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    monomialEval (fun j => x j ^ q) b = monomialEval x b ^ q := by
  simp only [monomialEval, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem norm_monomial_eval_eq_one_of_unit_torus {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x)
    (b : Fin n → ℤ) : ‖monomialEval x b‖ = 1 := by
  rw [monomialEval, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem conj_monomial_eval_of_unit_torus {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x)
    (b : Fin n → ℤ) : starRingEnd ℂ (monomialEval x b) = monomialEval x (-b) := by
  rw [monomial_eval_neg, Complex.inv_eq_conj (norm_monomial_eval_eq_one_of_unit_torus hx b)]

private theorem is_on_unit_torus_pow {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x) (q : ℕ) :
    IsOnUnitTorus (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem monomial_eval_extend_zero {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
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

private theorem sum_fin_two_mul_eq_sum_pairs {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem sum_conj_monomial_pairs_eq_twice_re {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : IsOnUnitTorus x) :
    ∑ s, (a s * monomialEval x (E s) + starRingEnd ℂ (a s) * monomialEval x (-E s)) =
      ((2 * ∑ s, (a s * monomialEval x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← conj_monomial_eval_of_unit_torus hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem scalar_height_mul_le {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a * b) ≤ scalarHeight a + scalarHeight b :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).1

private theorem scalar_height_add_le {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a + b) ≤ scalarHeight a + scalarHeight b + Real.log 2 :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).2

private theorem scalar_height_zpow {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    scalarHeight (a ^ i) = |(i : ℝ)| * scalarHeight a :=
  height_zpow_of_logHeight_bridge normalized_log_height_identities K a i

private theorem scalar_height_pow {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    scalarHeight (a ^ k) = k * scalarHeight a := by
  simpa using scalar_height_zpow a k

private theorem scalar_height_inv {K : Type} [Field K] [NumberField K] (a : K) :
    scalarHeight a⁻¹ = scalarHeight a := by
  simpa using scalar_height_zpow a (-1)

private theorem scalar_height_zero {K : Type} [Field K] [NumberField K] : scalarHeight (0 : K) = 0 := by
  rw [normalized_log_height_identities.1 K, Height.logHeight₁_zero, zero_div]

private theorem scalar_height_neg_one {K : Type} [Field K] [NumberField K] :
    scalarHeight (-1 : K) = 0 := by
  rw [normalized_log_height_identities.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_nat_le_three_pow (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem one_div_pow_le_norm_embedding_sub_one {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : scalarHeight w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have hNonzero : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := exp_neg_degree_mul_height_le_norm K σ (w - 1) hNonzero
  have hh : scalarHeight (w - 1) ≤ A + Real.log 2 := by
    have h1 := scalar_height_add_le w (-1)
    rw [← sub_eq_add_neg, scalar_height_neg_one] at h1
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

private theorem prod_zpow_smul {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem prod_zpow_torsion_of_mem_span {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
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
        rw [prod_zpow_smul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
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

private theorem laurent_poly_eval_paired_coefficients {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    laurentPolyEval
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * monomialEval x (E s) + σ (τ (c s)) * monomialEval x (-E s)) := by
  rw [laurentPolyEval, sum_fin_two_mul_eq_sum_pairs]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem doubled_block_index_lt_upper_bound {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (hScaledLe19 : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (hMulLe81 : L * (W + 1) ≤ Lt * (W + 1))
    (hLtLower : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem lower_bound_le_doubled_block_index {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

public theorem torus_monomial_index_reduction : DominantSumNegativityWindowReduction := by
  intro hTorsionCard hRelationBounds hCoreAux hKW hMin hHC K _ _ σ τ hτ n h α e R hα0 hAlpha hEstimate hNormProd hneg N₀
  classical
  obtain ⟨L, hLLower, hLLeLt2, hLSpec⟩ := hTorsionCard K
  set Lt := torsionBound2 (Module.finrank ℚ K) with hLtDef
  set heightScale := 2 * h * Lt with hRelDef
  set Hc := 2 * h + 2 * h * Lt + 2 with hHcDef
  set D₀ := factorialPowBound n (boxSizeBound n (Module.finrank ℚ K) heightScale) with hDZeroDef
  set δ := nonvanishingDepth (Module.finrank ℚ K) n (2 * n) D₀ Hc with hDeltaDef
  set k := 2 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with hkDef2
  set κ := 3 ^ (Module.finrank ℚ K * (n * gridScale2 n k * heightScale + 1)) with hKappaDef2
  have hSigmaNe : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have hTauNe : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have hHeightTau : ∀ x : K, scalarHeight (τ x) = scalarHeight x := (hHC K).2.2.2.2.1 τ
  have hHeightNonneg : ∀ x : K, 0 ≤ scalarHeight x := (hHC K).2.2.1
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
    have h1 := scalar_height_mul_le (α s) (τ (α s))⁻¹
    rw [scalar_height_inv, hHeightTau] at h1
    have := hAlpha s
    rw [hμs]; linarith
  have hNuHeight : ∀ s, scalarHeight (ν s) ≤ (heightScale : ℝ) := fun s => by
    rw [hνs, scalar_height_pow, hRelDef]
    have h1 := hHeightMu s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right hLLeLt (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, hbBound, hbRoot, hSpan⟩ := hRelationBounds K n ν heightScale hNuNe hNuHeight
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
        (by rw [← prod_zpow_smul]; exact prod_zpow_torsion_of_mem_span ν hNuNe b hbRoot _ hmem)
      have hTorsion := hLSpec (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos hLLower hM, by rw [pow_mul, ← hProdPow, hMSpec]⟩
      rw [hmono, hProdPow, hTorsion, map_one]
  obtain ⟨reducedDim, B, y, hsn, hy, hBBound, hMonomialParam, hExpand⟩ :=
    hCoreAux n (fun j => σ (ν j)) hTorus r (boxSizeBound n (Module.finrank ℚ K) heightScale) b hbBound hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < reducedDim then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have hEvalCast : ∀ (x : Fin n → ℂ) j, monomialEval x (E j) =
      monomialEval (fun i : Fin reducedDim => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact monomial_eval_extend_zero hsn x (B j)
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
    rw [hEvalCast, hRestrict]; exact hMonomialParam j
  have hExpBound2 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact hBBound _ _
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
    · have h1 := scalar_height_mul_le (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := scalar_height_mul_le (e s) (α s ^ ε)
      rw [scalar_height_pow] at h1 h2
      have h3 := hHeightMu s
      have h4 := hEstimate s
      have h5 := hAlpha s
      have hAlphaApplied := hHeightNonneg (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right hEpsLe hAlphaApplied,
        mul_le_mul_of_nonneg_right (hRhoLeL.trans hLLeLt) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [scalar_height_zero]; positivity
  have hCoeffNorm2 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((hHC K).2.2.2.2.2 σ (c s)).trans ?_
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
    have h1 := laurent_poly_eval_paired_coefficients σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (sum_conj_monomial_pairs_eq_twice_re _ E hx)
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
    exact Finset.sum_congr rfl fun s _ => by rw [monomial_eval_pow, ← hSigmaNu2]
  rcases hMin K σ n (2 * n) D₀ Hc cc expVecs hExpBound hHeightCc
      (fun x hx => by rw [hEvalTorus x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, hXsSpec⟩
  · exfalso
    have h1 := hpos _ (is_on_unit_torus_pow hYTorus q₁)
    rw [hEvalTorus _ (is_on_unit_torus_pow hYTorus q₁), Complex.ofReal_re, hReSum] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * monomialEval xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := hXsSpec
    rw [hEvalTorus xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : IsOnUnitTorus (fun j => monomialEval xs (E j)) := fun j => norm_monomial_eval_eq_one_of_unit_torus hxs _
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
      refine ((hHC K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, scalarHeight (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((gridScale2 n k : ℝ) * (heightScale : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [scalar_height_zpow]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ gridScale2 n k := by exact_mod_cast hcBound j
            exact mul_le_mul h1 (hNuHeight j) (hHeightNonneg _) (Nat.cast_nonneg _)
        _ = ((n * gridScale2 n k * heightScale : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := one_div_pow_le_norm_embedding_sub_one σ _ hw1 _ hProdHeight
    rw [hKappaDef2]
    push_cast
    exact h2
  have hkPos : 0 < k := by rw [hkDef2]; exact Nat.succ_pos _
  have hKappaPos : 0 < κ := by rw [hKappaDef2]; positivity
  obtain ⟨q, hqLower, hqUpper, hqz⟩ := hKW n (fun j => σ (ν j)) (fun j => monomialEval xs (E j))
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
  have hScaledLtInvDelta : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) < 1 / δ := by
    have hKCast : (k : ℝ) = 2 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [hkDef2]; push_cast; ring
    rw [hKCast]
    have hA : (0 : ℝ) ≤ 2 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 2 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (2 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (2 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_lt_div_iff₀ hpos hDeltaPos]
    linarith
  have hSumReNeg : (∑ s, σ (c s) * σ (ν s) ^ q).re < 0 := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * monomialEval xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h2 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re < 0 := by
      have h3 := hxs'
      have h4 := hScaledLtInvDelta
      have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
      rw [h5] at h3
      linarith
    linarith
  have hW : dominantRootBound n (Module.finrank ℚ K) h = 2 * Lt * (pigeonholeBound n k κ + 2) := by
    rw [hKappaDef2, hkDef2, hDeltaDef, hDZeroDef, hHcDef, hRelDef, hLtDef]
    simp only [dominantRootBound]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have hModLt := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) hqLower
  have hqSucc : q + 1 ≤ N₀ / (2 * L) + 1 + pigeonholeBound n k κ := hqUpper
  have hScaledLe19 := Nat.mul_le_mul_left (2 * L) hqSucc
  have hMulLe81 := Nat.mul_le_mul_right (pigeonholeBound n k κ + 1) hLLeLt2
  have hLtLower : 1 ≤ Lt := le_trans hLLower hLLeLt2
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact lower_bound_le_doubled_block_index hdm hModLt hm1
  · rw [hW]
    exact doubled_block_index_lt_upper_bound hdm hScaledLe19 hMulLe81 hLtLower hρ (Nat.lt_succ_iff.1 hε)
  · rw [hReEq]; exact mul_neg_of_pos_of_neg (pow_pos hRSqPos _) hSumReNeg

end ArithmeticCore.Roth2.Subspace2
