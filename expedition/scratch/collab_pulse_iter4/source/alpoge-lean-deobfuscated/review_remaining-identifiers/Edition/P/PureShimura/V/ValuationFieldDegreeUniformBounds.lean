/- Reading edition
Develops valuations of rationals and number field elements, uniformizers, small-coordinate
representations and orbit-bounded annihilating polynomials, combining them to bound field
extension degrees uniformly by a relative subgroup index.
-/

import Mathlib
import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section

namespace PureShimura2.ModPFrobenius
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

section AlgebraicCase
variable (V : ValuationSubring ℂ)

theorem valuation_intCast_le_one11 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (intCast_mem V n)

theorem valuation_natCast_eq_one_of_not_dvd7 {p : ℕ} (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) :
    V.valuation (n : ℂ) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  refine le_antisymm (by simpa using valuation_intCast_le_one11 V n) ?_
  by_contra h
  push Not at h
  have h1 : ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) = 1 := by exact_mod_cast hxy
  have h2 : V.valuation ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V.valuation (x : ℂ) * V.valuation (p : ℂ) ≤ 1 * V.valuation (p : ℂ) :=
            mul_le_mul_of_nonneg_right (valuation_intCast_le_one11 V x) zero_le
        _ < 1 := by rw [one_mul]; exact hWitness
    · rw [map_mul]
      calc V.valuation (y : ℂ) * V.valuation (n : ℂ) ≤ 1 * V.valuation (n : ℂ) :=
            mul_le_mul_of_nonneg_right (valuation_intCast_le_one11 V y) zero_le
        _ < 1 := by rw [one_mul]; exact h
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem valuation_natCast_eq_pow {p : ℕ} (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, valuation_natCast_eq_one_of_not_dvd7 V hWitness hp n' hn', mul_one]

theorem valuation_intCast_eq_pow {p : ℕ} (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, he⟩ := valuation_natCast_eq_pow V hWitness hp n.natAbs (Int.natAbs_ne_zero.2 hn)
  refine ⟨e, ?_⟩
  rw [← he]
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem valuation_ratCast_eq_zpow {p : ℕ} (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (q : ℚ) (hq : q ≠ 0) :
    ∃ m : ℤ, V.valuation (q : ℂ) = V.valuation (p : ℂ) ^ m := by
  have hValPNeZero2 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨a, ha⟩ := valuation_intCast_eq_pow V hWitness hp q.num (Rat.num_ne_zero.2 hq)
  obtain ⟨b, hb⟩ := valuation_natCast_eq_pow V hWitness hp q.den q.den_nz
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [Rat.cast_def, map_div₀, ha, hb, zpow_sub₀ hValPNeZero2, zpow_natCast, zpow_natCast]

theorem exists_equal_valuation_of_sum_zero3 {s : Finset ℕ} {f : ℕ → ℂ} (h0 : ∑ i ∈ s, f i = 0) (h1 : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i ≠ 0 ∧ V.valuation (f i) = V.valuation (f j) := by
  obtain ⟨k, hk, hFkNeZero⟩ := h1
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => V.valuation (f i)) ⟨k, hk⟩
  have hNonzero : V.valuation (f i₀) ≠ 0 := by
    intro h
    have h' := hmax k hk
    rw [h] at h'
    exact hFkNeZero ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have hFMaxNeZero : f i₀ ≠ 0 := fun h => hNonzero (by rw [h, map_zero])
  have hex : ∃ j ∈ s.erase i₀, V.valuation (f j) = V.valuation (f i₀) := by
    by_contra hc
    push Not at hc
    have hlt : ∀ j ∈ s.erase i₀, V.valuation (f j) < V.valuation (f i₀) :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hc j hj)
    have hs := Valuation.map_sum_lt V.valuation hNonzero hlt
    rw [← Finset.add_sum_erase s f hi₀] at h0
    have he : ∑ j ∈ s.erase i₀, f j = - f i₀ := by linear_combination h0
    rw [he, Valuation.map_neg] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj, hValJ⟩ := hex
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hjs := Finset.mem_of_mem_erase hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hjs, i₀, hi₀, h, fun hz => hNonzero (by rw [← hValJ, hz, map_zero]), hValJ⟩
  · exact ⟨i₀, hi₀, j, hjs, h, hFMaxNeZero, hValJ.symm⟩

theorem valuation_pow_factorial_eq_zpow {p : ℕ} (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (a : ℂ) (ha : a ∈ K) (ha0 : a ≠ 0) :
    ∃ m : ℤ, V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ m := by
  have hValPNeZero2 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hAIntegral : IsIntegral ℚ (⟨a, ha⟩ : K) := Algebra.IsIntegral.isIntegral _
  have hint : IsIntegral ℚ a := hAIntegral.map (IsScalarTower.toAlgHom ℚ K ℂ)
  have hDegLe28 : (minpoly ℚ a).natDegree ≤ Module.finrank ℚ K := by
    have h := minpoly.natDegree_le (A := ℚ) (⟨a, ha⟩ : K)
    rwa [← minpoly.algebraMap_eq (algebraMap K ℂ).injective] at h
  have hsum : ∑ i ∈ Finset.range ((minpoly ℚ a).natDegree + 1),
      (((minpoly ℚ a).coeff i : ℚ) : ℂ) * a ^ i = 0 := by
    have h := minpoly.aeval ℚ a
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def] using h
  obtain ⟨i, hi, j, hj, hij, hfi, hFj⟩ := exists_equal_valuation_of_sum_zero3 V hsum ⟨(minpoly ℚ a).natDegree,
    Finset.self_mem_range_succ _, by rw [(minpoly.monic hint).coeff_natDegree]; simp [ha0]⟩
  have hci : (minpoly ℚ a).coeff i ≠ 0 := fun h => hfi (by simp [h])
  have hcj : (minpoly ℚ a).coeff j ≠ 0 := by
    intro h
    apply hfi
    apply (Valuation.zero_iff V.valuation).1
    rw [hFj, h]
    simp
  obtain ⟨expI, hmi⟩ := valuation_ratCast_eq_zpow V hWitness hp _ hci
  obtain ⟨hCoeffAux, hCoeffValPow⟩ := valuation_ratCast_eq_zpow V hWitness hp _ hcj
  have hjLeMinpolyDegree : j ≤ (minpoly ℚ a).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have key : V.valuation a ^ (j - i) = V.valuation (p : ℂ) ^ (expI - hCoeffAux) := by
    rw [map_mul, map_mul, map_pow, map_pow, hmi, hCoeffValPow] at hFj
    have hj' : j = i + (j - i) := by omega
    rw [hj', pow_add] at hFj
    have e1 : V.valuation (p : ℂ) ^ hCoeffAux * V.valuation a ^ i * V.valuation a ^ (j - i) =
        V.valuation (p : ℂ) ^ expI * V.valuation a ^ i := by
      rw [mul_assoc, ← hFj]
    rw [zpow_sub₀ hValPNeZero2, eq_div_iff (zpow_ne_zero _ hValPNeZero2)]
    apply mul_right_cancel₀ (pow_ne_zero i hva)
    rw [← e1]
    ac_rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ Module.finrank ℚ K)
  refine ⟨(expI - hCoeffAux) * c, ?_⟩
  rw [hc, pow_mul, key, ← zpow_natCast, ← zpow_mul]

theorem exists_uniformizer9 {p : ℕ} (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] :
    ∃ π ∈ K, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  classical
  have hValPNeZero2 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hD : 0 < (Module.finrank ℚ K).factorial := Nat.factorial_pos _
  have hpMemK : (p : ℂ) ∈ K := by simpa using K.algebraMap_mem (p : ℚ)
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ K, a ≠ 0 ∧ V.valuation a < 1 ∧
      V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ (n : ℤ) :=
    ⟨_, hD, p, hpMemK, Nat.cast_ne_zero.2 hp.ne_zero, hWitness, by rw [zpow_natCast]⟩
  obtain ⟨-, π, hPiMem14, hPiNeZero, hValLtOne15, hPiSpec⟩ := Nat.find_spec ex
  refine ⟨π, hPiMem14, hPiNeZero, hValLtOne15, fun a haK hA7 => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := valuation_pow_factorial_eq_zpow V hWitness hp K a haK ha0
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ m :=
      one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hValPNeZero2) hWitness.le hc
    have h2 : V.valuation a ^ (Module.finrank ℚ K).factorial < 1 := pow_lt_one₀ zero_le hA7 hD.ne'
    rw [hm] at h2
    exact absurd h1 (not_le.2 h2)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hn : 0 < n := by exact_mod_cast hm0
  have hle : Nat.find ex ≤ n := Nat.find_min' ex ⟨hn, a, haK, ha0, hA7, hm⟩
  have hD' : V.valuation a ^ (Module.finrank ℚ K).factorial ≤ V.valuation π ^ (Module.finrank ℚ K).factorial := by
    rw [hm, hPiSpec]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hValPNeZero2) hWitness.le (by exact_mod_cast hle)
  exact (pow_le_pow_iff_left₀ zero_le zero_le hD.ne').1 hD'

theorem generatedField_mono (T : AuxiliaryBounds) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    HasCompatibleGaloisLift T K u ≤ HasCompatibleGaloisLift T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem exists_finite_field_mem_generated (T : AuxiliaryBounds) (u : Set T.R) (y : T.Ω) (hy : y ∈ HasCompatibleGaloisLift T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ HasCompatibleGaloisLift T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => HasCompatibleGaloisLift T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, generatedField_mono T le_sup_left u, generatedField_mono T le_sup_right u⟩
  have hle : HasCompatibleGaloisLift T ⊤ u ≤ ⨆ K : ι', HasCompatibleGaloisLift T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => HasCompatibleGaloisLift T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap AlgNumbers T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => HasCompatibleGaloisLift T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem exists_common_finite_field (T : AuxiliaryBounds) (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (r : ℕ)
    (u : Fin r → Set T.R) (y : Fin r → T.Ω) (hy : ∀ i, y i ∈ HasCompatibleGaloisLift T ⊤ (u i)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ K₀ ≤ K ∧ ∀ i, y i ∈ HasCompatibleGaloisLift T K (u i) := by
  choose subfields hKs hy' using fun i => exists_finite_field_mem_generated T (u i) (y i) (hy i)
  have : ∀ i, FiniteDimensional ℚ (subfields i) := hKs
  refine ⟨K₀ ⊔ ⨆ i, subfields i, inferInstance, le_sup_left, fun i => generatedField_mono T ?_ _ (hy' i)⟩
  exact le_sup_of_le_right (le_iSup subfields i)

theorem exists_good_field_family : ∀ (T : AuxiliaryBounds) (V : ValuationSubring ℂ) (p : ℕ) P, p.Prime → V.valuation p < 1 → EventuallyForUniformizers V P →
    ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ HasCompatibleGaloisLift T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ HasCompatibleGaloisLift T K (u i) := by
  intro T V p P hp hWitness hL r u y hy
  obtain ⟨K₀, hK₀, hP⟩ := hL
  have := hK₀
  obtain ⟨K, hK, hKSpec10, hKExtension⟩ := exists_common_finite_field T K₀ r u y hy
  have := hK
  obtain ⟨π, hPiMem14, hPiNeZero, hValLtOne15, hπ⟩ := exists_uniformizer9 V hWitness hp K
  have hPiAlgebraic : π ∈ AlgNumbers := by
    have hi : IsIntegral ℚ (⟨π, hPiMem14⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact mem_algebraicClosure_iff'.2 (hi.map (IsScalarTower.toAlgHom ℚ K ℂ))
  refine ⟨K, ⟨π, hPiAlgebraic⟩, hP K hKSpec10 hK ⟨π, hPiAlgebraic⟩ hPiMem14 ?_ hValLtOne15 ?_, hKExtension⟩
  · intro h
    apply hPiNeZero
    simpa using congrArg Subtype.val h
  · intro a ha hA7
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hπ a ha hA7) zero_le

end AlgebraicCase

section SubringLift
open AuxiliaryBounds

theorem algebraMap_mem_integralModel {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ} (b : AlgNumbers)
    (hV : (b : ℂ) ∈ V) (hK : (b : ℂ) ∈ K) : algebraMap AlgNumbers T.R b ∈ m.A V K :=
  Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨b, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hV, hK⟩), rfl⟩))

theorem algebraMap_mem_ideal_iff {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (hIsPrime : (m.toFamily2 V ⊤).IsPrime) (b : AlgNumbers)
    (hV : (b : ℂ) ∈ V) :
    (⟨algebraMap AlgNumbers T.R b, algebraMap_mem_integralModel m V b hV IntermediateField.mem_top⟩ : m.A V ⊤) ∈ m.toFamily2 V ⊤ ↔
      V.valuation (b : ℂ) < 1 := by
  constructor
  · intro h
    by_contra hc
    have h1 : V.valuation (b : ℂ) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hV) (not_lt.1 hc)
    have hNonneg6 : b ≠ 0 := by
      rintro rfl
      simp at h1
    have hinv : ((b⁻¹ : AlgNumbers) : ℂ) ∈ V := by
      rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
    apply hIsPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h2 := (m.toFamily2 V ⊤).mul_mem_left
      ⟨algebraMap AlgNumbers T.R b⁻¹, algebraMap_mem_integralModel m V _ hinv IntermediateField.mem_top⟩ h
    have e : (⟨algebraMap AlgNumbers T.R b⁻¹, algebraMap_mem_integralModel m V _ hinv IntermediateField.mem_top⟩ : m.A V ⊤) *
        ⟨algebraMap AlgNumbers T.R b, algebraMap_mem_integralModel m V b hV IntermediateField.mem_top⟩ = 1 := by
      apply Subtype.ext
      show algebraMap AlgNumbers T.R b⁻¹ * algebraMap AlgNumbers T.R b = 1
      rw [← map_mul, inv_mul_cancel₀ hNonneg6, map_one]
    rwa [e] at h2
  · intro h
    exact Ideal.subset_span ⟨b, h, rfl⟩

theorem valuation_algebraMap_le_one6 {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (hIsPrime : (m.toFamily2 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.IsAdaptedValuation2 V w) (b : AlgNumbers) (hV : (b : ℂ) ∈ V) :
    w.valuation (T.ι (algebraMap AlgNumbers T.R b)) ≤ 1 ∧
      (w.valuation (T.ι (algebraMap AlgNumbers T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  obtain ⟨h1, h2⟩ := hw ⟨algebraMap AlgNumbers T.R b, algebraMap_mem_integralModel m V b hV IntermediateField.mem_top⟩
  exact ⟨(w.valuation_le_one_iff _).2 h1, h2.trans (algebraMap_mem_ideal_iff m V hIsPrime b hV)⟩

theorem valuation_algebraMap_iff {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (hIsPrime : (m.toFamily2 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.IsAdaptedValuation2 V w) (b : AlgNumbers) (hb : b ≠ 0) :
    (w.valuation (T.ι (algebraMap AlgNumbers T.R b)) ≤ 1 ↔ V.valuation (b : ℂ) ≤ 1) ∧
      (w.valuation (T.ι (algebraMap AlgNumbers T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  by_cases hV : V.valuation (b : ℂ) ≤ 1
  · obtain ⟨h1, h2⟩ := valuation_algebraMap_le_one6 m V hIsPrime hw b ((V.valuation_le_one_iff _).1 hV)
    exact ⟨⟨fun _ => hV, fun _ => h1⟩, h2⟩
  · push Not at hV
    have hInvValLtOne : V.valuation ((b⁻¹ : AlgNumbers) : ℂ) < 1 := by
      rw [IntermediateField.coe_inv, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hV
    obtain ⟨-, h2⟩ := valuation_algebraMap_le_one6 m V hIsPrime hw b⁻¹ ((V.valuation_le_one_iff _).1 hInvValLtOne.le)
    have hw1 := h2.2 hInvValLtOne
    have hInvValMulVal : w.valuation (T.ι (algebraMap AlgNumbers T.R b⁻¹)) * w.valuation (T.ι (algebraMap AlgNumbers T.R b)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ hb, map_one, map_one, map_one]
    have hgt : 1 < w.valuation (T.ι (algebraMap AlgNumbers T.R b)) := by
      by_contra hc
      push Not at hc
      have h3 : w.valuation (T.ι (algebraMap AlgNumbers T.R b⁻¹)) * w.valuation (T.ι (algebraMap AlgNumbers T.R b)) < 1 := by
        refine lt_of_le_of_lt ?_ hw1
        simpa using mul_le_mul_of_nonneg_left hc (zero_le : 0 ≤ w.valuation (T.ι (algebraMap AlgNumbers T.R b⁻¹)))
      rw [hInvValMulVal] at h3
      exact lt_irrefl _ h3
    exact ⟨⟨fun h => absurd h (not_le.2 hgt), fun h => absurd h (not_le.2 hV)⟩,
      ⟨fun h => absurd h (not_lt.2 hgt.le), fun h => absurd h (not_lt.2 hV.le)⟩⟩

def HasSmallCoords {T : AuxiliaryBounds} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgNumbers id S) (x : T.R) : Prop :=
  ∃ hx : x ∈ Submodule.span AlgNumbers (Set.range (fun y : S => id (y : T.R))),
    ∀ s, V.valuation ((((Module.Basis.span hS.linearIndependent).repr ⟨x, hx⟩ s : AlgNumbers)) : ℂ) < 1

theorem hasSmallCoords_zero {T : AuxiliaryBounds} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgNumbers id S) :
    HasSmallCoords V hS 0 := by
  refine ⟨zero_mem _, fun s => ?_⟩
  have e : (⟨0, zero_mem _⟩ : Submodule.span AlgNumbers (Set.range (fun y : S => id (y : T.R)))) = 0 := rfl
  simp [e]

theorem hasSmallCoords_add {T : AuxiliaryBounds} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn AlgNumbers id S) {x y : T.R}
    (hx : HasSmallCoords V hS x) (hy : HasSmallCoords V hS y) : HasSmallCoords V hS (x + y) := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨add_mem hx hy, fun s => ?_⟩
  have e : (⟨x + y, add_mem hx hy⟩ : Submodule.span AlgNumbers (Set.range (fun y : S => id (y : T.R)))) =
      ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact Valuation.map_add_lt _ (hx' s) (hy' s)

theorem hasSmallCoords_smul_basis {T : AuxiliaryBounds} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn AlgNumbers id S) {s : T.R}
    (hs : s ∈ S) (e : AlgNumbers) (he : V.valuation (e : ℂ) < 1) : HasSmallCoords V hS (e • s) := by
  classical
  have hmem : s ∈ Submodule.span AlgNumbers (Set.range (fun y : S => id (y : T.R))) :=
    Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  refine ⟨Submodule.smul_mem _ e hmem, fun j => ?_⟩
  have e1 : (⟨e • s, Submodule.smul_mem _ e hmem⟩ : Submodule.span AlgNumbers (Set.range (fun y : S => id (y : T.R)))) =
      e • (Module.Basis.span hS.linearIndependent) ⟨s, hs⟩ := by
    rw [Module.Basis.span_apply]
    rfl
  rw [e1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · rw [mul_one]; exact he
  · rw [mul_zero]; simp

theorem hasSmallCoords_smul_integral {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgNumbers id S)
    (hOneMem3 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.constantLift V ⊤) S) {y : T.R} (hy : y ∈ m.A V ⊤) (e : AlgNumbers)
    (he : V.valuation (e : ℂ) < 1) : HasSmallCoords V hS (e • y) := by
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((hOneMem3 y).1 hy)
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_induction _ (HasSmallCoords V hS) (fun a b ha hb => hasSmallCoords_add hS ha hb) (hasSmallCoords_zero V hS)
    (fun a ha => ?_)
  obtain ⟨d, hd, hMapDEq⟩ := Subring.mem_map.1 (F a).2
  have hValDLeOne : V.valuation (d : ℂ) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (Subring.mem_inf.1 (Subring.mem_comap.1 hd)).1
  have e2 : e • (F a • a) = (e * d) • a := by
    rw [Subring.smul_def, smul_eq_mul, ← hMapDEq, ← Algebra.smul_def, smul_smul]
  rw [e2]
  refine hasSmallCoords_smul_basis hS (htS ha) _ ?_
  rw [IntermediateField.coe_mul, map_mul]
  calc V.valuation (e : ℂ) * V.valuation (d : ℂ) ≤ V.valuation (e : ℂ) * 1 :=
        mul_le_mul_of_nonneg_left hValDLeOne zero_le
    _ < 1 := by rwa [mul_one]

theorem hasSmallCoords_of_mem_ideal {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgNumbers id S)
    (hOneMem3 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.constantLift V ⊤) S) (x : m.A V ⊤) (hx : x ∈ m.toFamily2 V ⊤) :
    HasSmallCoords V hS x.1 := by
  change x ∈ Submodule.span (m.A V ⊤) _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    rw [hxb]
    have h := hasSmallCoords_smul_integral m V hS hOneMem3 (one_mem _) b hb
    rwa [Algebra.smul_def, mul_one] at h
  | zero => exact hasSmallCoords_zero V hS
  | add x y _ _ hx hy => exact hasSmallCoords_add hS hx hy
  | smul r x _ hx =>
    obtain ⟨hxW, hx'⟩ := hx
    have hrep := congrArg Subtype.val ((Module.Basis.span hS.linearIndependent).linearCombination_repr ⟨x.1, hxW⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrep
    have hx1 : x.1 = ∑ i ∈ ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩).support,
        ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩ i) • (i : T.R) := by
      refine hrep.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Submodule.coe_smul, Module.Basis.span_apply]
      rfl
    show HasSmallCoords V hS (r.1 * x.1)
    rw [hx1, Finset.mul_sum]
    refine Finset.sum_induction _ (HasSmallCoords V hS) (fun a b ha hb => hasSmallCoords_add hS ha hb) (hasSmallCoords_zero V hS)
      (fun i _ => ?_)
    rw [mul_smul_comm]
    exact hasSmallCoords_smul_integral m V hS hOneMem3 (mul_mem r.2 ((hOneMem3 _).2 (Submodule.subset_span i.2))) _ (hx' i)

theorem exists_scalar_factor_not_mem_ideal {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (hIsPrime : (m.toFamily2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgNumbers id S) (hOneMem3 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.constantLift V ⊤) S)
    {K : IntermediateField ℚ ℂ} (hSubset6 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.constantLift V K) S)
    (f : T.R) (hf : f ∈ m.A V K) (hfNeZero2 : f ≠ 0) :
    ∃ c : AlgNumbers, c ≠ 0 ∧ (c : ℂ) ∈ V ∧ (c : ℂ) ∈ K ∧ ∃ g ∈ m.A V K, ∃ hg : g ∈ m.A V ⊤,
      f = algebraMap AlgNumbers T.R c * g ∧ (⟨g, hg⟩ : m.A V ⊤) ∉ m.toFamily2 V ⊤ := by
  classical
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((hSubset6 f).1 hf)
  choose B hB hSubsetF using fun a => Subring.mem_map.1 (F a).2
  have hMemInf : ∀ a, (B a : ℂ) ∈ V ∧ (B a : ℂ) ∈ K := fun a => Subring.mem_inf.1 (Subring.mem_comap.1 (hB a))
  have hsum' : ∑ a ∈ t, algebraMap AlgNumbers T.R (B a) * a = f := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subring.smul_def, smul_eq_mul, hSubsetF]
  have ht : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hfNeZero2 (by rw [← hsum']; simp)
  obtain ⟨a₀, ha₀, hmax⟩ := t.exists_max_image (fun a => V.valuation (B a : ℂ)) ht
  have hValMax : ∀ a ∈ t, V.valuation (B a : ℂ) ≤ V.valuation (B a₀ : ℂ) := hmax
  have hc0 : B a₀ ≠ 0 := by
    intro h0
    apply hfNeZero2
    rw [← hsum']
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := hValMax a ha
    rw [h0] at h1
    have h3 : B a = 0 := by simpa using h1
    rw [h3, map_zero, zero_mul]
  have hq : ∀ a ∈ t, ((B a / B a₀ : AlgNumbers) : ℂ) ∈ V := by
    intro a ha
    rw [IntermediateField.coe_div, ← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hValMax a ha) zero_le
  have hFieldContains : ∀ K' : IntermediateField ℚ ℂ, (∀ a ∈ t, ((B a / B a₀ : AlgNumbers) : ℂ) ∈ K') →
      ∑ a ∈ t, algebraMap AlgNumbers T.R (B a / B a₀) * a ∈ Submodule.span (T.constantLift V K') S := by
    intro K' hK'
    refine Submodule.sum_mem _ fun a ha => ?_
    have hm : algebraMap AlgNumbers T.R (B a / B a₀) ∈ T.constantLift V K' :=
      Subring.mem_map.2 ⟨B a / B a₀, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hq a ha, hK' a ha⟩), rfl⟩
    have e : algebraMap AlgNumbers T.R (B a / B a₀) * a = (⟨_, hm⟩ : T.constantLift V K') • a := by
      rw [Subring.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htS ha))
  have hSumMemK : ∑ a ∈ t, algebraMap AlgNumbers T.R (B a / B a₀) * a ∈ m.A V K :=
    (hSubset6 _).2 (hFieldContains K fun a _ => by
      rw [IntermediateField.coe_div]; exact div_mem (hMemInf a).2 (hMemInf a₀).2)
  have hSumMemTop : ∑ a ∈ t, algebraMap AlgNumbers T.R (B a / B a₀) * a ∈ m.A V ⊤ :=
    (hOneMem3 _).2 (hFieldContains ⊤ fun a _ => IntermediateField.mem_top)
  refine ⟨B a₀, hc0, (hMemInf a₀).1, (hMemInf a₀).2, _, hSumMemK, hSumMemTop, ?_, ?_⟩
  · rw [Finset.mul_sum, ← hsum']
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : B a₀ * (B a / B a₀) = B a := by field_simp
    rw [← mul_assoc, ← map_mul, e]
  · intro hNotMem33
    obtain ⟨hW, hStrictBound⟩ := hasSmallCoords_of_mem_ideal m V hS hOneMem3 _ hNotMem33
    have hlt := hStrictBound ⟨a₀, htS ha₀⟩
    have e1 : (⟨_, hW⟩ : Submodule.span AlgNumbers (Set.range (fun y : S => id (y : T.R)))) =
        ∑ a ∈ t.attach, (B a.1 / B a₀) • (Module.Basis.span hS.linearIndependent) ⟨a.1, htS a.2⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Module.Basis.span_apply, id, Algebra.smul_def]
      exact (Finset.sum_attach t (fun a => algebraMap AlgNumbers T.R (B a / B a₀) * a)).symm
    rw [e1, map_sum] at hlt
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hlt
    rw [Finset.sum_eq_single ⟨a₀, ha₀⟩] at hlt
    · rw [Finsupp.single_eq_same, mul_one, div_self hc0] at hlt
      simp at hlt
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne, mul_zero]
      intro h
      apply hb
      exact Subtype.ext (congrArg Subtype.val h).symm
    · intro h
      exact absurd (Finset.mem_attach _ _) h

theorem exists_fraction_integralModel {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (y : T.Ω)
    (hy : y ∈ HasCompatibleGaloisLift T K (Set.range m.z)) :
    ∃ f ∈ m.A V K, ∃ g ∈ m.A V K, g ≠ 0 ∧ y = T.ι f / T.ι g := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hNonzero : ∀ g : T.R, g ≠ 0 → T.ι g ≠ 0 := fun g hg h => hg (hι (h.trans (map_zero _).symm))
  induction hy using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rcases hc with hc | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hc)
      have hbMemK : (b : ℂ) ∈ K := (Subring.mem_inf.1 (Subring.mem_comap.1 hb)).2
      by_cases hBMem8 : (b : ℂ) ∈ V
      · exact ⟨_, algebraMap_mem_integralModel m V b hBMem8 hbMemK, 1, one_mem _, one_ne_zero, by rw [map_one, div_one]⟩
      · have hNonneg6 : b ≠ 0 := by
          rintro rfl
          exact hBMem8 (by simp)
        have hinv : ((b⁻¹ : AlgNumbers) : ℂ) ∈ V := by
          rw [← V.valuation_le_one_iff, not_le] at hBMem8
          rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hBMem8).le
        have hInvBMemK : ((b⁻¹ : AlgNumbers) : ℂ) ∈ K := by
          rw [IntermediateField.coe_inv]
          exact inv_mem hbMemK
        have hR1 : algebraMap AlgNumbers T.R b * algebraMap AlgNumbers T.R b⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hNonneg6, map_one]
        refine ⟨1, one_mem _, _, algebraMap_mem_integralModel m V _ hinv hInvBMemK, right_ne_zero_of_mul_eq_one hR1, ?_⟩
        have h1 : T.ι (algebraMap AlgNumbers T.R b) * T.ι (algebraMap AlgNumbers T.R b⁻¹) = 1 := by
          rw [← map_mul, hR1, map_one]
        rw [map_one, eq_div_iff (right_ne_zero_of_mul_eq_one h1), h1]
    · exact ⟨m.z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩), 1, one_mem _, one_ne_zero,
        by rw [map_one, div_one]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, hGNeZero3, rfl⟩ := hy
    refine ⟨f1 * g2 + f2 * g1, add_mem (mul_mem hf1 hg2) (mul_mem hf2 hg1), g1 * g2, mul_mem hg1 hg2,
      mul_ne_zero hg10 hGNeZero3, ?_⟩
    have h1 := hNonzero g1 hg10
    have h2 := hNonzero g2 hGNeZero3
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  | neg x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    exact ⟨-f, neg_mem hf, g, hg, hg0, by rw [map_neg, neg_div]⟩
  | inv x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    by_cases hfNeZero2 : f = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hfNeZero2]⟩
    · exact ⟨g, hg, f, hf, hfNeZero2, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, hGNeZero3, rfl⟩ := hy
    exact ⟨f1 * f2, mul_mem hf1 hf2, g1 * g2, mul_mem hg1 hg2, mul_ne_zero hg10 hGNeZero3,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩

theorem exists_unit_fraction_representation {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (hIsPrime : (m.toFamily2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgNumbers id S) (hOneMem3 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.constantLift V ⊤) S)
    {K : IntermediateField ℚ ℂ} (hSubset6 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.constantLift V K) S)
    {w : ValuationSubring T.Ω} (hw : m.IsAdaptedValuation2 V w) (y : T.Ω) (hy : y ∈ HasCompatibleGaloisLift T K (Set.range m.z)) (hy0 : y ≠ 0) :
    ∃ c : AlgNumbers, c ≠ 0 ∧ (c : ℂ) ∈ K ∧ ∃ f' g' : T.R, ∃ hf' : f' ∈ m.A V ⊤, ∃ hg' : g' ∈ m.A V ⊤,
      (⟨g', hg'⟩ : m.A V ⊤) ∉ m.toFamily2 V ⊤ ∧ w.valuation (T.ι f') = 1 ∧ w.valuation (T.ι g') = 1 ∧
      y = T.ι (algebraMap AlgNumbers T.R c) * T.ι f' / T.ι g' := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hValOneOfNotMem : ∀ g (hg : g ∈ m.A V ⊤), (⟨g, hg⟩ : m.A V ⊤) ∉ m.toFamily2 V ⊤ → w.valuation (T.ι g) = 1 := by
    intro g hg hNotMem33
    obtain ⟨h1, h2⟩ := hw ⟨g, hg⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => hNotMem33 (h2.1 h))
  obtain ⟨f, hf, g, hg, hg0, rfl⟩ := exists_fraction_integralModel m V K y hy
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    simp at hy0
  obtain ⟨cf, hCfNeZero, -, hCfSpec, f', -, hFLift, rfl, hFEq4⟩ := exists_scalar_factor_not_mem_ideal m V hIsPrime hS hOneMem3 hSubset6 f hf hfNeZero2
  obtain ⟨cg, hCgNeZero, -, hGNonneg4, g', -, hgPrimeSpec2, rfl, hGEq12⟩ := exists_scalar_factor_not_mem_ideal m V hIsPrime hS hOneMem3 hSubset6 g hg hg0
  refine ⟨cf / cg, div_ne_zero hCfNeZero hCgNeZero, by rw [IntermediateField.coe_div]; exact div_mem hCfSpec hGNonneg4,
    f', g', hFLift, hgPrimeSpec2, hGEq12, hValOneOfNotMem f' hFLift hFEq4, hValOneOfNotMem g' hgPrimeSpec2 hGEq12, ?_⟩
  have hgZero : T.ι g' ≠ 0 := fun h => by
    have h2 := hValOneOfNotMem g' hgPrimeSpec2 hGEq12
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  have hcg : T.ι (algebraMap AlgNumbers T.R cg) ≠ 0 := fun h =>
    hCgNeZero ((algebraMap AlgNumbers T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hc : T.ι (algebraMap AlgNumbers T.R cf) = T.ι (algebraMap AlgNumbers T.R (cf / cg)) * T.ι (algebraMap AlgNumbers T.R cg) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hCgNeZero]
  rw [map_mul, map_mul, hc]
  field_simp

theorem uniformizer_bounds_and_fractions {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (hIsPrime : (m.toFamily2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgNumbers id S) (hOneMem3 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.constantLift V ⊤) S)
    (K : IntermediateField ℚ ℂ) (hSubset6 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.constantLift V K) S)
    (π : AlgNumbers) (hPiMem14 : π.1 ∈ K) (hPiNeZero : π ≠ 0) (hValLtOne15 : V.valuation π.1 < 1)
    (hUniformizer5 : ∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V)
    (w : ValuationSubring T.Ω) (hw : m.IsAdaptedValuation2 V w) (hPowMulMem : ∀ y : T.Ω, ∃ j : ℕ, algToOmega T π ^ j * y ∈ w) :
    isUniformizerFor (HasCompatibleGaloisLift T K (.range m.z)) w (algToOmega T π) ∧ ∀ y ∈ HasCompatibleGaloisLift T K (.range m.z), y ∈ w →
            ∃ a b : m.A V ⊤, b ∉ m.toFamily2 V ⊤ ∧ y * T.ι b.1 = T.ι a.1 := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hPiMemV : (π : ℂ) ∈ V := (V.valuation_le_one_iff _).1 hValLtOne15.le
  have hValOneProduct : ∀ (c : AlgNumbers) (f' g' : T.R), w.valuation (T.ι f') = 1 → w.valuation (T.ι g') = 1 →
      w.valuation (T.ι (algebraMap AlgNumbers T.R c) * T.ι f' / T.ι g') = w.valuation (T.ι (algebraMap AlgNumbers T.R c)) := by
    intro c f' g' h1 h2
    rw [map_div₀, map_mul, h1, h2, mul_one, div_one]
  refine ⟨⟨Subfield.subset_closure ⟨algebraMap AlgNumbers T.R π, Or.inl (Subring.mem_map.2 ⟨π, Subring.mem_comap.2
      (Subring.mem_inf.2 ⟨ValuationSubring.mem_top _, hPiMem14⟩), rfl⟩), rfl⟩, ?_, ?_, ?_, hPowMulMem⟩, ?_⟩
  · intro h
    apply hPiNeZero
    exact (algebraMap AlgNumbers T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  · exact (valuation_algebraMap_le_one6 m V hIsPrime hw π hPiMemV).2.2 hValLtOne15
  · intro a ha hA7
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]
      exact zero_le
    obtain ⟨c, hc0, hCVal, f', g', hf', hg', -, h1, h2, rfl⟩ := exists_unit_fraction_representation m V hIsPrime hS hOneMem3 hSubset6 hw a ha ha0
    rw [hValOneProduct c f' g' h1 h2] at hA7 ⊢
    have hVc : V.valuation (c : ℂ) < 1 := (valuation_algebraMap_iff m V hIsPrime hw c hc0).2.1 hA7
    have hq : ((c / π : AlgNumbers) : ℂ) ∈ V := by
      rw [IntermediateField.coe_div]
      exact hUniformizer5 _ hCVal hVc
    have hle := (valuation_algebraMap_le_one6 m V hIsPrime hw (c / π) hq).1
    have e : T.ι (algebraMap AlgNumbers T.R c) = T.ι (algebraMap AlgNumbers T.R (c / π)) * T.ι (algebraMap AlgNumbers T.R π) := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hPiNeZero]
    rw [e, map_mul]
    calc w.valuation (T.ι (algebraMap AlgNumbers T.R (c / π))) * w.valuation (T.ι (algebraMap AlgNumbers T.R π))
        ≤ 1 * w.valuation (T.ι (algebraMap AlgNumbers T.R π)) := mul_le_mul_of_nonneg_right hle zero_le
      _ = w.valuation (algToOmega T π) := one_mul _
  · intro y hy hyw
    by_cases hy0 : y = 0
    · refine ⟨0, 1, fun h => hIsPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
      rw [hy0, zero_mul]
      simp
    obtain ⟨c, hc0, hCVal, f', g', hf', hg', hNotMem33, h1, h2, rfl⟩ := exists_unit_fraction_representation m V hIsPrime hS hOneMem3 hSubset6 hw y hy hy0
    have hw1 : w.valuation (T.ι (algebraMap AlgNumbers T.R c)) ≤ 1 := by
      rw [← hValOneProduct c f' g' h1 h2]
      exact (w.valuation_le_one_iff _).2 hyw
    have hcMemV : (c : ℂ) ∈ V := (V.valuation_le_one_iff _).1 ((valuation_algebraMap_iff m V hIsPrime hw c hc0).1.1 hw1)
    refine ⟨⟨algebraMap AlgNumbers T.R c * f', mul_mem (algebraMap_mem_integralModel m V c hcMemV IntermediateField.mem_top) hf'⟩,
      ⟨g', hg'⟩, hNotMem33, ?_⟩
    have hgZero : T.ι g' ≠ 0 := fun h => by
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    show T.ι (algebraMap AlgNumbers T.R c) * T.ι f' / T.ι g' * T.ι g' = T.ι (algebraMap AlgNumbers T.R c * f')
    rw [div_mul_cancel₀ _ hgZero, map_mul]

def FieldDegreeBound : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) (V : ValuationSubring ℂ) (p : ℕ), TaggedIndex m V p → ∀ A ∈ T.Op,
  ∀ u ⊆ T.fixedPoints A, u.Finite → ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → HasSpanningSetOfCard (HasCompatibleGaloisLift T K (.range m.z)) (HasCompatibleGaloisLift T K (.range m.z ∪ u)) (A.relIndex m.Γ)

def UniformizerPowerClearing : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) (V : ValuationSubring ℂ) (p : ℕ), TaggedIndex m V p →
  ∀ w, m.IsAdaptedValuation2 V w → ∀ π : AlgNumbers, π ≠ 0 → V.valuation (π : ℂ) < 1 → ∀ y : T.Ω, ∃ j : ℕ, algToOmega T π ^ j * y ∈ w

theorem uniformGeneralTypeBound_holds (hD : FieldDegreeBound) (hC : UniformizerPowerClearing) : uniformGeneralTypeBound := by
  refine ⟨exists_good_field_family, ?_⟩
  intro T m V p hG A hA u hu hfin
  obtain ⟨hp, baseField10, hSquare2, s, hFinDim5, hTheta22⟩ := hG
  obtain ⟨K₁, hK₁, hDegLe28⟩ := hD T m V p ⟨hp, baseField10, hSquare2, s, hFinDim5, hTheta22⟩ A hA u hu hfin
  obtain ⟨S, hS, hOneMem3⟩ := hTheta22.theta_congruence_up_to_sign
  have hFiniteDimensional : FiniteDimensional ℚ baseField10 := hFinDim5.1
  refine ⟨K₁ ⊔ baseField10, inferInstance, fun K hK hKf π hPiMem14 hPiNeZero hValLtOne15 hUniformizer5 =>
    ⟨hDegLe28 K (le_sup_left.trans hK) hKf, fun w hw => ?_⟩⟩
  exact uniformizer_bounds_and_fractions m V hTheta22.paired_common_condition_proof hS (hOneMem3 ⊤ le_top) K (hOneMem3 K (le_sup_right.trans hK)) π hPiMem14 hPiNeZero hValLtOne15 hUniformizer5 w hw
    (hC T m V p ⟨hp, baseField10, hSquare2, s, hFinDim5, hTheta22⟩ w hw π hPiNeZero hValLtOne15)

section ValuationLift
open Polynomial

theorem orbit_finite {T : AuxiliaryBounds} (m : T.termModel) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.exists_finite_valuation_conditions f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem exists_monic_annihilator3 {T : AuxiliaryBounds} (m : T.termModel) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin AlgNumbers (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) := by
  classical
  have hO : ∀ h, h ∈ (orbit_finite m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (orbit_finite m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have hMapProd2 : (∏ h ∈ (orbit_finite m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (orbit_finite m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) hMapProd2
    simpa [Polynomial.coeff_map] using h2
  · intro hfNeZero2
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => hfNeZero2 ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))

end ValuationLift

theorem eventually_pow_mul_valuation_le_one2 {p : ℕ} (V : ValuationSubring ℂ) (hWitness : V.valuation (p : ℂ) < 1) (hp : p.Prime) (π r : AlgNumbers)
    (hPiNeZero : π ≠ 0) (hValLtOne15 : V.valuation (π : ℂ) < 1) : ∃ J : ℕ, ∀ j ≥ J, V.valuation ((π : ℂ) ^ j * r) ≤ 1 := by
  by_cases hr : r = 0
  · exact ⟨0, fun j _ => by simp [hr]⟩
  have hValPNeZero2 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hfin : ∀ x : AlgNumbers, FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : ℂ)}) := fun x =>
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.1 x.2)
  have hr0 : (r : ℂ) ≠ 0 := fun h => hr (Subtype.ext h)
  have hPiCoeNeZero : (π : ℂ) ≠ 0 := fun h => hPiNeZero (Subtype.ext h)
  obtain ⟨d, hd⟩ := valuation_pow_factorial_eq_zpow V hWitness hp _ (r : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hr0
  obtain ⟨e, he⟩ := valuation_pow_factorial_eq_zpow V hWitness hp _ (π : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hPiCoeNeZero
  set a := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})).factorial with haDef
  set c := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(π : ℂ)})).factorial with hcDef
  have ha : 0 < a := Nat.factorial_pos _
  have hc : 0 < c := Nat.factorial_pos _
  have he0 : 0 < e := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ e := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hValPNeZero2) hWitness.le h
    have h2 : V.valuation (π : ℂ) ^ c < 1 := pow_lt_one₀ zero_le hValLtOne15 hc.ne'
    rw [he] at h2
    exact absurd h1 (not_le.2 h2)
  refine ⟨c * d.natAbs, fun j hj => ?_⟩
  have hPiValPowEq : V.valuation (π : ℂ) ^ (j * (a * c)) = V.valuation (p : ℂ) ^ (e * ((j * a : ℕ) : ℤ)) := by
    rw [show j * (a * c) = c * (j * a) by ring, pow_mul, he, zpow_mul, zpow_natCast]
  have hRValPowEq : V.valuation (r : ℂ) ^ (a * c) = V.valuation (p : ℂ) ^ (d * (c : ℤ)) := by
    rw [pow_mul, hd, zpow_mul, zpow_natCast]
  have h1 : (c : ℤ) * |d| ≤ (j : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hj
    push_cast at h
    exact h
  have hExponentNonneg : 0 ≤ e * ((j * a : ℕ) : ℤ) + d * (c : ℤ) := by
    have h2 : -(d * (c : ℤ)) ≤ (c : ℤ) * |d| := by nlinarith [neg_abs_le d, abs_nonneg d]
    have hA7 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have h4 : (j : ℤ) ≤ j * a := by nlinarith
    have h5 : (j : ℤ) * a ≤ e * (j * a) := le_mul_of_one_le_left (by positivity) (by omega)
    have h3 : (j : ℤ) ≤ e * ((j * a : ℕ) : ℤ) := by push_cast; linarith
    linarith
  have hX : V.valuation ((π : ℂ) ^ j * r) ^ (a * c) ≤ 1 ^ (a * c) := by
    rw [one_pow, map_mul, map_pow, mul_pow, ← pow_mul, hPiValPowEq, hRValPowEq, ← zpow_add₀ hValPNeZero2]
    exact (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hValPNeZero2) hWitness.le hExponentNonneg).trans_eq (zpow_zero _)
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero ha.ne' hc.ne')).1 hX

theorem mem_of_monic_relation {Ω : Type} [Field Ω] (w : ValuationSubring Ω) (x : Ω) (n : ℕ) (b : ℕ → Ω)
    (hb : ∀ i < n, b i ∈ w) (h : x ^ n + ∑ i ∈ Finset.range n, b i * x ^ i = 0) : x ∈ w := by
  by_contra hx
  rw [← w.valuation_le_one_iff, not_le] at hx
  have hx0 : w.valuation x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlt : ∀ i ∈ Finset.range n, w.valuation (b i * x ^ i) < w.valuation x ^ n := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w.valuation (b i) * w.valuation x ^ i ≤ 1 * w.valuation x ^ i :=
          mul_le_mul_of_nonneg_right ((w.valuation_le_one_iff _).2 (hb i hi')) zero_le
      _ = w.valuation x ^ i := one_mul _
      _ < w.valuation x ^ n := pow_lt_pow_right₀ hx hi'
  have hs := Valuation.map_sum_lt w.valuation (pow_ne_zero n hx0) hlt
  have he : ∑ i ∈ Finset.range n, b i * x ^ i = - x ^ n := by linear_combination h
  rw [he, Valuation.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

theorem eventually_pow_mul_mem_integralModel {T : AuxiliaryBounds} (m : T.termModel) {p : ℕ} (V : ValuationSubring ℂ) (hWitness : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : AlgNumbers) (hPiNeZero : π ≠ 0) (hValLtOne15 : V.valuation (π : ℂ) < 1) (c : T.R)
    (hc : c ∈ Algebra.adjoin AlgNumbers (Set.range m.z)) :
    ∃ J : ℕ, ∀ j ≥ J, algebraMap AlgNumbers T.R π ^ j * c ∈ m.A V ⊤ := by
  have hMapPiMem : algebraMap AlgNumbers T.R π ∈ m.A V ⊤ :=
    algebraMap_mem_integralModel m V π ((V.valuation_le_one_iff _).1 hValLtOne15.le) IntermediateField.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨0, fun j _ => mul_mem (pow_mem hMapPiMem j) (Subring.subset_closure (Or.inr ⟨i, rfl⟩))⟩
  | algebraMap r =>
    obtain ⟨J, hIndexJ⟩ := eventually_pow_mul_valuation_le_one2 V hWitness hp π r hPiNeZero hValLtOne15
    refine ⟨J, fun j hj => ?_⟩
    rw [← map_pow, ← map_mul]
    refine algebraMap_mem_integralModel m V _ ?_ IntermediateField.mem_top
    rw [← V.valuation_le_one_iff]
    have h := hIndexJ j hj
    push_cast
    exact h
  | add x y _ _ hx hy =>
    obtain ⟨hOneLeJ, h1⟩ := hx
    obtain ⟨hLambdaBounds, h2⟩ := hy
    exact ⟨max hOneLeJ hLambdaBounds, fun j hj => by
      rw [mul_add]
      exact add_mem (h1 j (le_of_max_le_left hj)) (h2 j (le_of_max_le_right hj))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨hOneLeJ, h1⟩ := hx
    obtain ⟨hLambdaBounds, h2⟩ := hy
    refine ⟨hOneLeJ + hLambdaBounds, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = hOneLeJ + k := ⟨j - hOneLeJ, by omega⟩
    have e : algebraMap AlgNumbers T.R π ^ (hOneLeJ + k) * (x * y) =
        (algebraMap AlgNumbers T.R π ^ hOneLeJ * x) * (algebraMap AlgNumbers T.R π ^ k * y) := by
      rw [pow_add]
      ring
    rw [e]
    exact mul_mem (h1 hOneLeJ le_rfl) (h2 k (by omega))

theorem exists_pow_mul_mem_valuationSubring {T : AuxiliaryBounds} (m : T.termModel) {p : ℕ} (V : ValuationSubring ℂ) (hWitness : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : AlgNumbers) (hPiNeZero : π ≠ 0) (hValLtOne15 : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.IsAdaptedValuation2 V w) (f : T.R) :
    ∃ J : ℕ, T.ι (algebraMap AlgNumbers T.R π ^ J * f) ∈ w := by
  classical
  obtain ⟨P, hPMonic, hPf, hPc, -⟩ := exists_monic_annihilator3 m f
  choose J hIndexJ using fun i => eventually_pow_mul_mem_integralModel m V hWitness hp π hPiNeZero hValLtOne15 (P.coeff i) (hPc i)
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap AlgNumbers T.R π ^ ((Finset.range P.natDegree).sup J) := ⟨_, rfl⟩
  refine ⟨(Finset.range P.natDegree).sup J, ?_⟩
  rw [← ht]
  apply mem_of_monic_relation w (T.ι (t * f)) P.natDegree (fun i => T.ι (P.coeff i * t ^ (P.natDegree - i)))
  · intro i hi
    have hle : J i ≤ (Finset.range P.natDegree).sup J * (P.natDegree - i) :=
      le_trans (Finset.le_sup (f := J) (Finset.mem_range.2 hi)) (Nat.le_mul_of_pos_right _ (by omega))
    have hmem := hIndexJ i _ hle
    have e : P.coeff i * t ^ (P.natDegree - i) =
        algebraMap AlgNumbers T.R π ^ ((Finset.range P.natDegree).sup J * (P.natDegree - i)) * P.coeff i := by
      rw [ht, ← pow_mul, mul_comm]
    show T.ι (P.coeff i * t ^ (P.natDegree - i)) ∈ w
    rw [e]
    exact (hw ⟨_, hmem⟩).1
  · have hEvalSum : P.eval f = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f ^ i := Polynomial.eval_eq_sum_range f
    have key : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree =
        t ^ P.natDegree * P.eval f := by
      rw [hEvalSum, Finset.sum_range_succ, hPMonic.coeff_natDegree, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ P.natDegree := le_of_lt (Finset.mem_range.1 hi)
        have e2 : t ^ P.natDegree = t ^ (P.natDegree - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
        rw [e2]
        ring
      · ring
    have h0 : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree = 0 := by
      rw [key, hPf, mul_zero]
    have h1 := congrArg T.ι h0
    rw [map_add, map_sum, map_zero] at h1
    rw [add_comm]
    simpa only [map_mul, map_pow] using h1

theorem exists_pow_valuation_le2 {T : AuxiliaryBounds} (m : T.termModel) {p : ℕ} (V : ValuationSubring ℂ) (hWitness : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : AlgNumbers) (hPiNeZero : π ≠ 0) (hValLtOne15 : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.IsAdaptedValuation2 V w) (hIsPrime : (m.toFamily2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgNumbers id S) (hOneMem3 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.constantLift V ⊤) S)
    (b : T.R) (hb : b ≠ 0) :
    ∃ J : ℕ, w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ J ≤ w.valuation (T.ι b) := by
  obtain ⟨P, hPMonic, hPb, hPc, hP0⟩ := exists_monic_annihilator3 m b
  have hc0 := hP0 hb
  have hQ : b * P.divX.eval b = - P.coeff 0 := by
    have h := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hPb] at h
    linear_combination h
  obtain ⟨hOneLeJ, hJ1⟩ := exists_pow_mul_mem_valuationSubring m V hWitness hp π hPiNeZero hValLtOne15 hw (P.divX.eval b)
  obtain ⟨hLambdaBounds, hJ2⟩ := eventually_pow_mul_mem_integralModel m V hWitness hp π hPiNeZero hValLtOne15 _ (hPc 0)
  have hmem := hJ2 hLambdaBounds le_rfl
  have hMapPiNeZero2 : algebraMap AlgNumbers T.R π ≠ 0 := (map_ne_zero_iff _ (algebraMap AlgNumbers T.R).injective).2 hPiNeZero
  have hNonzero : algebraMap AlgNumbers T.R π ^ hLambdaBounds * P.coeff 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hMapPiNeZero2) hc0
  obtain ⟨d, hdNeZero, hValDLeOne, -, g', -, hgPrimeSpec2, hFactorization, hNotMem33⟩ := exists_scalar_factor_not_mem_ideal m V hIsPrime hS hOneMem3 hOneMem3 _ hmem hNonzero
  have hGPrimeValOne : w.valuation (T.ι g') = 1 := by
    obtain ⟨h1, h2⟩ := hw ⟨g', hgPrimeSpec2⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => hNotMem33 (h2.1 h))
  obtain ⟨exponent, hExponentSpec⟩ := eventually_pow_mul_valuation_le_one2 V hWitness hp π d⁻¹ hPiNeZero hValLtOne15
  have hq : ((π ^ exponent * d⁻¹ : AlgNumbers) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have h := hExponentSpec exponent le_rfl
    push_cast
    exact h
  have hScaledInvVal := (valuation_algebraMap_le_one6 m V hIsPrime hw (π ^ exponent * d⁻¹) hq).1
  have hx1 : w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ≤ 1 :=
    (valuation_algebraMap_le_one6 m V hIsPrime hw π ((V.valuation_le_one_iff _).1 hValLtOne15.le)).1
  have hA : w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ exponent ≤ w.valuation (T.ι (algebraMap AlgNumbers T.R d)) := by
    have e : T.ι (algebraMap AlgNumbers T.R π) ^ exponent = T.ι (algebraMap AlgNumbers T.R (π ^ exponent * d⁻¹)) * T.ι (algebraMap AlgNumbers T.R d) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hdNeZero, mul_one]
    rw [← map_pow, e, map_mul]
    calc w.valuation (T.ι (algebraMap AlgNumbers T.R (π ^ exponent * d⁻¹))) * w.valuation (T.ι (algebraMap AlgNumbers T.R d))
        ≤ 1 * w.valuation (T.ι (algebraMap AlgNumbers T.R d)) := mul_le_mul_of_nonneg_right hScaledInvVal zero_le
      _ = _ := one_mul _
  have hB : w.valuation (T.ι (algebraMap AlgNumbers T.R d)) =
      w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b))) := by
    have e1 := congrArg (fun x => w.valuation (T.ι x)) hFactorization
    simp only [map_mul, map_pow, hGPrimeValOne, mul_one] at e1
    rw [← e1]
    have e2 : P.coeff 0 = -(b * P.divX.eval b) := by rw [hQ, neg_neg]
    rw [e2, map_neg, Valuation.map_neg, map_mul, map_mul]
  have h1 : w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hOneLeJ * w.valuation (T.ι (P.divX.eval b)) ≤ 1 := by
    have h := (w.valuation_le_one_iff _).2 hJ1
    simp only [map_mul, map_pow] at h
    exact h
  refine ⟨exponent + hOneLeJ, ?_⟩
  calc w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ (exponent + hOneLeJ)
      = w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ exponent * w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hOneLeJ := pow_add _ _ _
    _ ≤ (w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b)))) *
        w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hOneLeJ := mul_le_mul_of_nonneg_right (hB ▸ hA) zero_le
    _ = (w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds * w.valuation (T.ι b)) *
        (w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hOneLeJ * w.valuation (T.ι (P.divX.eval b))) := by ac_rfl
    _ ≤ (w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds * w.valuation (T.ι b)) * 1 :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds * w.valuation (T.ι b) := mul_one _
    _ ≤ 1 * w.valuation (T.ι b) := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hx1) zero_le
    _ = w.valuation (T.ι b) := one_mul _

theorem uniformizerPowerClearing_holds : UniformizerPowerClearing := by
  intro T m V p hG w hw π hPiNeZero hValLtOne15 y
  obtain ⟨hp, baseField10, hSquare2, s, hFinDim5, hTheta22⟩ := hG
  obtain ⟨S, hS, hOneMem3⟩ := hTheta22.theta_congruence_up_to_sign
  have hWitness : V.valuation (p : ℂ) < 1 := hTheta22.exists_poly_derivation_extends.1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
  have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hIotaBNeZero : T.ι b ≠ 0 := fun h => hNonneg6 (hι (h.trans (map_zero _).symm))
  obtain ⟨hOneLeJ, hJ1⟩ := exists_pow_mul_mem_valuationSubring m V hWitness hp π hPiNeZero hValLtOne15 hw a
  obtain ⟨hLambdaBounds, hJ2⟩ := exists_pow_valuation_le2 m V hWitness hp π hPiNeZero hValLtOne15 hw hTheta22.paired_common_condition_proof hS (hOneMem3 ⊤ le_top) b hNonneg6
  refine ⟨hOneLeJ + hLambdaBounds, ?_⟩
  rw [← w.valuation_le_one_iff]
  have e : algToOmega T π ^ (hOneLeJ + hLambdaBounds) * (T.ι a / T.ι b) =
      T.ι (algebraMap AlgNumbers T.R π ^ hOneLeJ * a) * (T.ι (algebraMap AlgNumbers T.R π) ^ hLambdaBounds / T.ι b) := by
    rw [map_mul, map_pow, pow_add]
    ring
  rw [e, map_mul, map_div₀, map_pow]
  have h1 := (w.valuation_le_one_iff _).2 hJ1
  have h2 : w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds / w.valuation (T.ι b) ≤ 1 :=
    div_le_one_of_le₀ hJ2 zero_le
  calc w.valuation (T.ι (algebraMap AlgNumbers T.R π ^ hOneLeJ * a)) *
        (w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds / w.valuation (T.ι b))
      ≤ 1 * (w.valuation (T.ι (algebraMap AlgNumbers T.R π)) ^ hLambdaBounds / w.valuation (T.ι b)) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ 1 := by rw [one_mul]; exact h2

theorem uniform_bound_of_degree_bound (hD : FieldDegreeBound) : uniformGeneralTypeBound := uniformGeneralTypeBound_holds hD uniformizerPowerClearing_holds

end SubringLift

section IntegralClosure2
open Polynomial

theorem generatedField_le_of_le (T : AuxiliaryBounds) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    HasCompatibleGaloisLift T K u ≤ HasCompatibleGaloisLift T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem exists_finite_subfield_mem_generated (T : AuxiliaryBounds) (u : Set T.R) (y : T.Ω) (hy : y ∈ HasCompatibleGaloisLift T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ HasCompatibleGaloisLift T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => HasCompatibleGaloisLift T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, generatedField_le_of_le T le_sup_left u, generatedField_le_of_le T le_sup_right u⟩
  have hle : HasCompatibleGaloisLift T ⊤ u ≤ ⨆ K : ι', HasCompatibleGaloisLift T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => HasCompatibleGaloisLift T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap AlgNumbers T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => HasCompatibleGaloisLift T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem exists_finite_subfield_finset_generated (T : AuxiliaryBounds) (u : Set T.R) (Y : Set T.Ω) (hY : Y.Finite) (h : Y ⊆ HasCompatibleGaloisLift T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ y ∈ Y, y ∈ HasCompatibleGaloisLift T K u := by
  haveI : Finite Y := hY.to_subtype
  choose subfields hKs hy' using fun y : Y => exists_finite_subfield_mem_generated T u y.1 (h y.2)
  haveI : ∀ y, FiniteDimensional ℚ (subfields y) := hKs
  exact ⟨⨆ y, subfields y, inferInstance, fun y hy => generatedField_le_of_le T (le_iSup subfields ⟨y, hy⟩) u (hy' ⟨y, hy⟩)⟩

theorem generatedField_le_union (T : AuxiliaryBounds) (K : IntermediateField ℚ ℂ) (z u : Set T.R) : HasCompatibleGaloisLift T K z ≤ HasCompatibleGaloisLift T K (z ∪ u) :=
  Subfield.closure_mono (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))

theorem orbit_finite_range {T : AuxiliaryBounds} (m : T.termModel) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.exists_finite_valuation_conditions f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem card_orbit_le_relIndex {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) (hA : A ∈ T.Op) (f : T.R)
    (hf : ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f) :
    (orbit_finite_range m f).toFinset.card ≤ A.relIndex m.Γ := by
  classical
  have hidx : (A.subgroupOf m.Γ).index ≠ 0 := m.op.2 A hA
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  letI := (A.subgroupOf m.Γ).fintypeQuotientOfFiniteIndex
  let φ : m.Γ ⧸ A.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hf _ (a⁻¹ * b).2 hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : (orbit_finite_range m f).toFinset = Finset.univ.image φ := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
    · rintro ⟨q, -, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact le_rfl

theorem exists_monic_annihilator_orbit_degree {T : AuxiliaryBounds} (m : T.termModel) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin AlgNumbers (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) ∧
    P.natDegree = (orbit_finite_range m f).toFinset.card := by
  classical
  have hO : ∀ h, h ∈ (orbit_finite_range m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (orbit_finite_range m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have hMapProd2 : (∏ h ∈ (orbit_finite_range m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (orbit_finite_range m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) hMapProd2
    simpa [Polynomial.coeff_map] using h2
  · intro hfNeZero2
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => hfNeZero2 ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))
  · rw [natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    · intro h _
      exact monic_X_sub_C h

def fixedSubalgebra2 {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) : Subalgebra AlgNumbers T.R where
  carrier := {f | ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f}
  mul_mem' := by
    intro a b ha hb g hg hgA
    rw [map_mul, ha g hg hgA, hb g hg hgA]
  add_mem' := by
    intro a b ha hb g hg hgA
    rw [map_add, ha g hg hgA, hb g hg hgA]
  algebraMap_mem' := by
    intro c g _ _
    exact AlgEquiv.commutes _ c

theorem adjoin_le_fixedSubalgebra {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) :
    Algebra.adjoin AlgNumbers (Set.range m.z) ≤ fixedSubalgebra2 m A := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩ g hg _
  exact (m.full (m.z i)).2 (Algebra.subset_adjoin ⟨i, rfl⟩) g hg

theorem eval_mem_subalgebra3 {T : AuxiliaryBounds} (S : Subalgebra AlgNumbers T.R) (P : Polynomial T.R) (hP : ∀ i, P.coeff i ∈ S)
    (x : T.R) (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem exists_mul_mem_adjoin_ne_zero {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) (b : T.R) (hb : b ∈ fixedSubalgebra2 m A) (hNonneg6 : b ≠ 0) :
    ∃ c ∈ fixedSubalgebra2 m A, b * c ∈ Algebra.adjoin AlgNumbers (Set.range m.z) ∧ b * c ≠ 0 := by
  obtain ⟨P, -, hP, hc, h0, -⟩ := exists_monic_annihilator_orbit_degree m b
  have h2 := congrArg (eval b) (divX_mul_X_add P)
  rw [eval_add, eval_mul, eval_X, eval_C, hP] at h2
  have h3 : b * -(P.divX.eval b) = P.coeff 0 := by linear_combination -h2
  refine ⟨-(P.divX.eval b), neg_mem (eval_mem_subalgebra3 _ _ ?_ b hb), ?_, ?_⟩
  · intro i
    rw [coeff_divX]
    exact adjoin_le_fixedSubalgebra m A (hc _)
  · rw [h3]; exact hc 0
  · rw [h3]; exact h0 hNonneg6

theorem algebraMap_mem_generatedField {T : AuxiliaryBounds} (m : T.termModel) (x : T.R) (hx : x ∈ Algebra.adjoin AlgNumbers (Set.range m.z)) :
    T.ι x ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩
  | algebraMap r =>
    refine Subfield.subset_closure ⟨algebraMap AlgNumbers T.R r, Or.inl ⟨r, ?_, rfl⟩, rfl⟩
    simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
    exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_top (F := ℚ) (E := ℂ)⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem exists_monic_poly_degree_le_relIndex {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.fixedPoints A)
    (θ : T.Ω) (hθ : θ ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z ∪ u)) :
    ∃ p : Polynomial T.Ω, p.Monic ∧ p.natDegree ≤ A.relIndex m.Γ ∧ p.eval θ = 0 ∧
      ∀ i, p.coeff i ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z) := by
  have hN : 1 ≤ A.relIndex m.Γ := Nat.one_le_iff_ne_zero.2 (m.op.2 A hA)
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hX : (T.constantLift ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u) ⊆ fixedSubalgebra2 m A := by
    rintro x (hx | hx | hx)
    · obtain ⟨r, -, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hx)
      exact Subalgebra.algebraMap_mem _ r
    · exact adjoin_le_fixedSubalgebra m A (Algebra.subset_adjoin hx)
    · intro g _ hgA
      exact hu hx g hgA
  have hClosureLe : Subring.closure (T.ι '' ((T.constantLift ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u))) ≤
      (fixedSubalgebra2 m A).toSubring.map T.ι := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subring.mem_map.2 ⟨x, hX hx, rfl⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hθ
  obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 (hClosureLe hy)
  obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (hClosureLe hw)
  by_cases hNonneg6 : b = 0
  · subst hNonneg6
    refine ⟨X, monic_X, by rw [natDegree_X]; exact hN, by simp, fun i => ?_⟩
    rw [coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨c, hc, hn, hMulNeZero⟩ := exists_mul_mem_adjoin_ne_zero m A b hb hNonneg6
  have hc0 : c ≠ 0 := fun h => hMulNeZero (by rw [h, mul_zero])
  have hfx : a * c ∈ fixedSubalgebra2 m A := mul_mem ha hc
  obtain ⟨P, hPMonic, hP, hPc, -, hPolySpec⟩ := exists_monic_annihilator_orbit_degree m (a * c)
  have hcard := card_orbit_le_relIndex m A hA (a * c) hfx
  have hIotaMulNeZero : T.ι (b * c) ≠ 0 := fun h => hMulNeZero (hι (h.trans (map_zero _).symm))
  have hIotaCNeZero : T.ι c ≠ 0 := fun h => hc0 (hι (h.trans (map_zero _).symm))
  have hDivEqInvMul : T.ι a / T.ι b = (T.ι (b * c))⁻¹ * T.ι (a * c) := by
    rw [inv_mul_eq_div, map_mul, map_mul, mul_div_mul_right _ _ hIotaCNeZero]
  refine ⟨scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹, (monic_scaleRoots_iff _).2 (hPMonic.map _), ?_, ?_, ?_⟩
  · rw [natDegree_scaleRoots, natDegree_map_eq_of_injective hι, hPolySpec]
    exact hcard
  · rw [hDivEqInvMul]
    have h := scaleRoots_eval₂_mul (RingHom.id T.Ω) (T.ι (a * c)) (T.ι (b * c))⁻¹ (p := P.map T.ι)
    have h' : eval ((T.ι (b * c))⁻¹ * T.ι (a * c)) (scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹) =
        (T.ι (b * c))⁻¹ ^ (P.map T.ι).natDegree * eval (T.ι (a * c)) (P.map T.ι) := h
    rw [h', eval_map, eval₂_hom, hP, map_zero, mul_zero]
  · intro i
    rw [coeff_scaleRoots, coeff_map]
    exact mul_mem (algebraMap_mem_generatedField m _ (hPc i)) (pow_mem (inv_mem (algebraMap_mem_generatedField m _ hn)) _)

theorem isIntegral_minpoly_degree_le {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.fixedPoints A)
    (θ : T.Ω) (hθ : θ ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z ∪ u)) :
    IsIntegral (HasCompatibleGaloisLift T ⊤ (Set.range m.z)) θ ∧ (minpoly (HasCompatibleGaloisLift T ⊤ (Set.range m.z)) θ).natDegree ≤ A.relIndex m.Γ := by
  obtain ⟨p, hpMonic, hpd, hp0, hpc⟩ := exists_monic_poly_degree_le_relIndex m A hA u hu θ hθ
  have hl : p ∈ Polynomial.lifts (algebraMap (HasCompatibleGaloisLift T ⊤ (Set.range m.z)) T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hpc n⟩, rfl⟩
  obtain ⟨q, hqp, hqDegree, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hpMonic
  have hqAevalZero : Polynomial.aeval θ q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqp, hp0]
  refine ⟨⟨q, hqm, by rw [← Polynomial.aeval_def]; exact hqAevalZero⟩, ?_⟩
  refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hqm.ne_zero hqAevalZero)) ?_
  rw [hqDegree]
  exact hpd


theorem exists_field_degree_bound {T : AuxiliaryBounds} (m : T.termModel) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.fixedPoints A)
    (hfin : u.Finite) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → HasSpanningSetOfCard (HasCompatibleGaloisLift T K (.range m.z)) (HasCompatibleGaloisLift T K (.range m.z ∪ u)) (A.relIndex m.Γ) := by
  classical
  haveI : CharZero T.Ω := charZero_of_injective_ringHom
    (f := ((algebraMap T.R T.Ω).comp (algebraMap AlgNumbers T.R)).comp (algebraMap ℚ AlgNumbers)) (RingHom.injective _)
  set F := HasCompatibleGaloisLift T ⊤ (Set.range m.z) with hF
  haveI : CharZero F := charZero_of_inj_zero fun n h => by
    have h' := congrArg F.subtype h
    rw [map_natCast, map_zero] at h'
    exact Nat.cast_eq_zero.1 h'
  have hmem : ∀ x ∈ u, T.ι x ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z ∪ u) := fun x hx =>
    Subfield.subset_closure ⟨x, Or.inr (Or.inr hx), rfl⟩
  let E : IntermediateField F T.Ω := IntermediateField.adjoin F (T.ι '' u)
  haveI : Finite (T.ι '' u) := (hfin.image _).to_subtype
  have hint : ∀ x ∈ T.ι '' u, IsIntegral F x := by
    rintro _ ⟨x, hx, rfl⟩
    exact (isIntegral_minpoly_degree_le m A hA u hu _ (hmem x hx)).1
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hAdjoinAlphaEq : IntermediateField.adjoin F {(α : T.Ω)} = E := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hα
  have hMapFMem : ∀ x : F, algebraMap F T.Ω x ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z ∪ u) := fun x =>
    generatedField_le_union T ⊤ _ u x.2
  have hELeLiftField : E ≤ (HasCompatibleGaloisLift T ⊤ (Set.range m.z ∪ u)).toIntermediateField hMapFMem := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  have hAlphaMem : (α : T.Ω) ∈ HasCompatibleGaloisLift T ⊤ (Set.range m.z ∪ u) := hELeLiftField α.2
  obtain ⟨hIntegral, hMinpolySpec⟩ := isIntegral_minpoly_degree_le m A hA u hu _ hAlphaMem
  have hq : ∀ x ∈ u, ∃ q : Polynomial F, Polynomial.aeval (α : T.Ω) q = T.ι x := by
    intro x hx
    have h1 : T.ι x ∈ IntermediateField.adjoin F {(α : T.Ω)} := by
      rw [hAdjoinAlphaEq]
      exact IntermediateField.subset_adjoin F _ ⟨x, hx, rfl⟩
    have h2 : T.ι x ∈ (IntermediateField.adjoin F {(α : T.Ω)}).toSubalgebra := h1
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntegral.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨q, hq⟩
  choose! q hq using hq
  set μ := minpoly F (α : T.Ω) with hμ
  let Y : Set T.Ω := Set.range (fun i : Fin (μ.natDegree + 1) => ((μ.coeff i : F) : T.Ω)) ∪
    ⋃ x ∈ u, Set.range (fun i : Fin ((q x).natDegree + 1) => (((q x).coeff i : F) : T.Ω))
  have hYFinite : Y.Finite := (Set.finite_range _).union (hfin.biUnion fun x _ => Set.finite_range _)
  have hYSubset : Y ⊆ HasCompatibleGaloisLift T ⊤ (Set.range m.z) := by
    rintro y (⟨i, rfl⟩ | hy)
    · exact (μ.coeff i).2
    · obtain ⟨x, -, i, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact ((q x).coeff i).2
  obtain ⟨K₀, hKZeroSpec, hK₀⟩ := exists_finite_subfield_finset_generated T _ Y hYFinite hYSubset
  refine ⟨K₀, hKZeroSpec, fun K hK _ => ?_⟩
  set liftField := HasCompatibleGaloisLift T K (Set.range m.z) with hEq5
  have hYMemLiftField : ∀ y ∈ Y, y ∈ liftField := fun y hy => generatedField_le_of_le T hK _ (hK₀ y hy)
  have hCoeffMem9 : ∀ n, ((μ.coeff n : F) : T.Ω) ∈ liftField := by
    intro n
    by_cases hn : n ≤ μ.natDegree
    · exact hYMemLiftField _ (Or.inl ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hCoeffMemLiftField : ∀ x ∈ u, ∀ n, (((q x).coeff n : F) : T.Ω) ∈ liftField := by
    intro x hx n
    by_cases hn : n ≤ (q x).natDegree
    · exact hYMemLiftField _ (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hl : μ.map (algebraMap F T.Ω) ∈ Polynomial.lifts (algebraMap liftField T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hCoeffMem9 n⟩, by rw [coeff_map]; rfl⟩
  obtain ⟨liftedPoly, hMapEq29, hNatDegEq4, hMonicLift⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic hIntegral).map _)
  have hAevalZero5 : Polynomial.aeval (α : T.Ω) liftedPoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hMapEq29, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F (α : T.Ω)
  have hAlphaIntegral : IsIntegral liftField (α : T.Ω) := ⟨liftedPoly, hMonicLift, by rw [← Polynomial.aeval_def]; exact hAevalZero5⟩
  have hdk : liftedPoly.natDegree = μ.natDegree := by
    rw [hNatDegEq4, natDegree_map]
  have hMuDegreePos : 0 < μ.natDegree := minpoly.natDegree_pos hIntegral
  have hsub : HasCompatibleGaloisLift T K (Set.range m.z ∪ u) ≤ (IntermediateField.adjoin liftField {(α : T.Ω)}).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx | hx
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inl hx, rfl⟩⟩ : liftField)
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩⟩ : liftField)
    · show T.ι x ∈ IntermediateField.adjoin liftField {(α : T.Ω)}
      rw [← hq x hx, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self liftField _) _)
      exact IntermediateField.algebraMap_mem _ (⟨_, hCoeffMemLiftField x hx i⟩ : liftField)
  refine ⟨generatedField_le_union T K _ u, fun i : Fin (A.relIndex m.Γ) => (α : T.Ω) ^ (i : ℕ), fun y hy => ?_⟩
  have h2 : y ∈ (IntermediateField.adjoin liftField {(α : T.Ω)}).toSubalgebra := hsub hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hAlphaIntegral.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨r, rfl⟩ := (AlgHom.mem_range _).1 h2
  have hNonzero : liftedPoly ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_one, hdk] at this
    omega
  have hlt := natDegree_modByMonic_lt r hMonicLift hNonzero
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hAevalZero5, Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  rw [Finset.mem_range] at hi
  omega

end IntegralClosure2

theorem uniform_general_type_bound3 : uniformGeneralTypeBound :=
  uniform_bound_of_degree_bound fun _ m _ _ _ A hA u hu hfin => exists_field_degree_bound m A hA u hu hfin

end PureShimura2.ModPFrobenius
