/- Reading edition
Uses slot degrees to bound weights under Witt substitutions and in scaled derivative sums,
and proves membership of two lifted relations in the relation space.
-/

module
public import P.Roth.W.WittWeightBoundsAndCorrectedPullbacks
public import P.Roth.W.WittFrobeniusLiftSubstitution

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

variable {p : ℕ} [Fact p.Prime]
section transfer_prime_family_laws
variable {K : Type} [Field K]

theorem slotDegree_eq_zero_of_not_mem_support {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : WittMultiIndex dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : slotDegree p a l = 0 := by
  rw [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hWitness => by rw [if_neg (h v hWitness), smul_zero]

theorem indexWeight_le_uniformBound {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : WittMultiIndex fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (hUNeE : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) (h1 : slotDegree p a u + slotDegree p a e = p ^ j)
    (h2 : slotDegree p a u + ∑ k, slotDegree p a (y k) = p ^ j) (ω : ι → ℝ) (highWeight weightFactor : ℝ) (hyWeight : ∀ k, ω (y k) = weightFactor)
    (hu : ω u ≤ highWeight) (he : ω e + weightFactor ≤ highWeight) : indexWeight p ω a ≤ highWeight * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [indexWeight_eq_sum]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, slotDegree p a l = 0 := fun l hl => slotDegree_eq_zero_of_not_mem_support fun v hWitness hvMem => hl (by
    rcases hs v hWitness with h | h | ⟨k, hk⟩
    · rw [← hvMem, h]; exact Finset.mem_insert_self _ _
    · rw [← hvMem, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← hvMem, ← hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨hUNeE, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have heNotMem : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert heNotMem, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [hyWeight]
  have hsum : (∑ k, (slotDegree p a (y k) : ℝ)) = slotDegree p a e := by
    have : ∑ k, slotDegree p a (y k) = slotDegree p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, weightFactor * ((slotDegree p a (y k) : ℝ) * p / (p : ℝ) ^ n) = weightFactor * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (slotDegree p a u : ℝ) + slotDegree p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hPowEq : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((slotDegree p a u : ℝ) + slotDegree p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [hPowEq]
  have hU : (0 : ℝ) ≤ slotDegree p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ slotDegree p a e := Nat.cast_nonneg _
  have hUNonneg := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have hENonneg := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((slotDegree p a u : ℝ) * p / (p : ℝ) ^ n) = ω u * (slotDegree p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) = ω e * (slotDegree p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have hMulAssoc : weightFactor * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) = weightFactor * (slotDegree p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, hMulAssoc]
  nlinarith

theorem indexWeight_eq_of_slotDegrees {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ} {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1}
    (h0 : slotDegree p a 0 = m * p ^ j) (hk : slotDegree p a k.succ = p ^ j) (ho : ∀ k', k' ≠ k → slotDegree p a k'.succ = 0) :
    indexWeight p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [indexWeight_eq_sum, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp) (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem indexWeight_eq_sum_indicator {n N : ℕ} (ω : Fin N → ℝ) (b : WittMultiIndex fun _ : Fin N => n) :
    indexWeight p ω b = ∑ k, ω k * indexWeight p (indicatorWeight2 {k}) b := by
  rw [indexWeight_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [indexWeight_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [indicatorWeight2, hl]) (by simp)]
  simp [indicatorWeight2]

theorem X_mem_weightAtMost4 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : CoordIndex dep) :
    (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K ω (ω v.1.1 * coordWeight p v) := by
  rw [X, mem_weightAtMost_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_single, one_smul]

theorem X_pow_mem_weightAtMost {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1) : CoordPolynomial K fun _ : ι => m + 1) ^ k ∈
      weightAtMost p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine mem_weight_at_most_mono7 (le_of_eq ?_) (pow_mem_weight_le (X_mem_weightAtMost4 ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight]
  field_simp
  ring

theorem frobeniusLift_X_mem_weightAtMost {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [wittFrobeniusSubstitution, aeval_X, witt_variables_coeff_zero8]
  refine mem_weight_at_most_mono7 (le_of_eq ?_) (X_pow_mem_weightAtMost m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end transfer_prime_family_laws

section bounds2
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem expansion_coeff_mem_weightAtMost (hL : WittLinearCombinationSupportWeight) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (ω : VariableIndex2 N q d (rankBound2 N t) × Fin d → ℝ) (w0 : ℝ) (wn : Fin N → ℝ) (h0 : ω (VariableIndex2.multiIndexScalarVar ρ, i) = w0)
    (hn : ∀ k b, ω (VariableIndex2.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < wittLength N q t + 1, (linearPresentationFamily p N q d t i ρ a l).coeff j ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) ω ((Fin.cases w0 wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (wittLength N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.multiIndexScalarVar ρ, i)).coeff j =
        X ⟨((VariableIndex2.multiIndexScalarVar ρ, i), j), hj⟩ := by
      simp only [wittVariables, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [linearPresentationFamily, Fin.cases_zero]
    rw [hc]
    refine mem_weight_at_most_mono7 (le_of_eq ?_) (X_mem_weightAtMost4 ω _)
    simp only [coordWeight, h0]
  · simp only [linearPresentationFamily, Fin.cases_succ]
    refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittLength N q t + 1) (Fin (N - 1)) a (fun b => (VariableIndex2.n ρ k b, i)) j hj a' ha'
    rw [index_weight_eq_mul_of_const_on_support ω (wn k) a' (fun v hWitness => by obtain ⟨b, hb⟩ := hs v hWitness; rw [← hb, hn]), hd]

theorem expansion_coeff_mem_weightAtMost_uniform (hL : WittLinearCombinationSupportWeight) (hR : WittLinearRelationSupportDegrees)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (ω : VariableIndex2 N q d (rankBound2 N t) × Fin d → ℝ) (highWeight weightFactor : ℝ) (hy : ∀ b j, ω (VariableIndex2.y b j, i) = weightFactor)
    (hu : ∀ k b, ω (VariableIndex2.n ρ k b, i) ≤ highWeight) (he : ω (VariableIndex2.multiIndexScalarVar ρ, i) + weightFactor ≤ highWeight) :
    ∀ l : Fin (N + 1), ∀ j < wittLength N q t + 1, (evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ a l).coeff j ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) ω ((Fin.cases 0 (fun _ => highWeight) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (wittLength N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [evaluatedLinearCorrectionFamily, linearRelationCorrectionFamily, CoordinateFamily.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [evaluatedLinearCorrectionFamily, CoordinateFamily.map, Fin.cases_succ, WittVector.map_coeff]
  refine ev_mem_weight_at_most_of_coeff_on_support ω (fun _ => highWeight)
    {x | ∃ b, x = ((.inl (ρ, k, b) : RelationIndex2 N q d (rankBound2 N t)), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [witt_relation_family_linear_entry]
    refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    have hUNeE : ((VariableIndex2.n ρ k b : VariableIndex2 N q d (rankBound2 N t)), i) ≠ (VariableIndex2.multiIndexScalarVar ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((VariableIndex2.y b j : VariableIndex2 N q d (rankBound2 N t)), i) ≠ (VariableIndex2.n ρ k b, i) ∧
        ((VariableIndex2.y b j : VariableIndex2 N q d (rankBound2 N t)), i) ≠ (VariableIndex2.multiIndexScalarVar ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((VariableIndex2.y b j : VariableIndex2 N q d (rankBound2 N t)), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (PrimeCoordinates.PrimeFieldClosure p) _ (wittLength N q t + 1) N (fun j => σ i (B (matrixIndex ρ) k j))
      (VariableIndex2.n ρ k b, i) (VariableIndex2.multiIndexScalarVar ρ, i) (fun j => (VariableIndex2.y b j, i)) hUNeE hy' hinj j' hj' a' ha'
    exact indexWeight_le_uniformBound _ _ _ hUNeE hy' hinj hs h1 h2 ω highWeight weightFactor (fun j => hy b j) (hu k b) he
  · refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittLength N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : RelationIndex2 N q d (rankBound2 N t)), i)) j hj a' ha'
    rw [index_weight_eq_mul_of_const_on_support (fun _ => highWeight) highWeight a' (fun _ _ => rfl), hd]
  · intro a' ha' v hWitness
    obtain ⟨hs, _⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittLength N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : RelationIndex2 N q d (rankBound2 N t)), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v hWitness
    exact ⟨b, hb.symm⟩

theorem matrixAction_mem_exactWeight (hL : WittLinearCombinationSupportWeight) {m N : ℕ} (wittMatrix3 : Matrix (Fin N) (Fin N) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ} (hP : P ∈ exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => m + 1) (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) m N wittMatrix3) P ∈
      exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D := by
  have h := ev_mem_exact_weight_scale (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p) m N wittMatrix3) (c := 1) (fun l j hj => mem_exactWeight_iff.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) (Fin N) (m + 1) (Fin N) (fun j => wittMatrix3 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem homogenized_mem_exactWeight (hS : CofactorFamilySlotDegrees) {m N : ℕ} {P' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => m + 1) (cofactorFamily p (PrimeCoordinates.PrimeFieldClosure p) m N) P' ∈
      exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((m + 1) * D) :=
  ev_mem_exact_weight_scale (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1) (cofactorFamily p (PrimeCoordinates.PrimeFieldClosure p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => mem_exactWeight_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (PrimeCoordinates.PrimeFieldClosure p) m N k j hj a ha
      rw [indexWeight_eq_of_slotDegrees 1 k h0 hk ho]
      simp) hP

theorem homogenized_mem_weightAtMost (hS : CofactorFamilySlotDegrees) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => m + 1} {weightLimit : ℝ}
    (hP : P' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) weightLimit) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => m + 1) (cofactorFamily p (PrimeCoordinates.PrimeFieldClosure p) m N) P' ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) ω' weightLimit :=
  ev_mem_weight_at_most_of_coeff ω' _ (cofactorFamily p (PrimeCoordinates.PrimeFieldClosure p) m N) (fun k j hj => mem_weightAtMost_iff.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (PrimeCoordinates.PrimeFieldClosure p) m N k j hj a ha
    exact le_of_eq (indexWeight_eq_of_slotDegrees ω' k h0 hk ho)) hP
end bounds2

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem lowWeightExpansion_mem_weightAtMost (hL : WittLinearCombinationSupportWeight) (hR : WittLinearRelationSupportDegrees)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1)
    (ω : VariableIndex2 N q d (rankBound2 N t) × Fin d → ℝ) (w0 : ℝ) (wn : Fin N → ℝ) (highWeight weightFactor lowWeight importedConstantZero : ℝ)
    (h0 : ω (VariableIndex2.multiIndexScalarVar ρ, i) = w0) (hn : ∀ k b, ω (VariableIndex2.n ρ k b, i) = wn k) (hy : ∀ b j, ω (VariableIndex2.y b j, i) = weightFactor)
    (hu : ∀ k, wn k ≤ highWeight) (he : w0 + weightFactor ≤ highWeight) (hWr : 0 ≤ highWeight)
    (hBelowFind : ∀ l, lowWeight ≤ (Fin.cases w0 wn : Fin (N + 1) → ℝ) l) (hLowLe : lowWeight ≤ highWeight)
    (hQ : inverseMatrixCofactorTransform p N q d t σ B i (matrixIndex ρ) P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (Fin.cases w0 wn : Fin (N + 1) → ℝ) importedConstantZero) :
    linearCorrectionTaylorTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ a P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) ω (importedConstantZero + (highWeight - lowWeight)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := ev_mem_weight_at_most_of_coeff ω _ (linearPresentationFamily p N q d t i ρ a)
    (expansion_coeff_mem_weightAtMost N q d t hL i ρ a ω w0 wn h0 hn) (deriv_mem_weightedDegLe I hQ)
  have hm : (monomial I 1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin (N + 1) => wittLength N q t + 1) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (Fin.cases 0 (fun _ => highWeight) : Fin (N + 1) → ℝ)
        (indexWeight p (Fin.cases 0 (fun _ => highWeight) : Fin (N + 1) → ℝ) I) :=
    mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := ev_mem_weight_at_most_of_coeff ω _ (evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ a)
    (expansion_coeff_mem_weightAtMost_uniform N q d t hL hR σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ a ω highWeight weightFactor hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine mem_weight_at_most_mono7 ?_ (mul_mem_weightAtMost h1 h2)
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hlo : lowWeight * indexWeight p 1 I ≤ indexWeight p (Fin.cases w0 wn : Fin (N + 1) → ℝ) I := by
    rw [← index_weight_eq_mul_of_const_on_support (fun _ => lowWeight) lowWeight I (fun _ _ => rfl)]
    exact indexWeight_mono hBelowFind I
  have hhi : indexWeight p (Fin.cases 0 (fun _ => highWeight) : Fin (N + 1) → ℝ) I ≤ highWeight * indexWeight p 1 I := by
    rw [← index_weight_eq_mul_of_const_on_support (fun _ => highWeight) highWeight I (fun _ _ => rfl)]
    refine indexWeight_mono (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def twistedLowWeightExpansion (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) :
    PresentationWittPolynomial p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.multiIndexScalarVar ρ, i)) ^ cn ρ) *
    X (presentationZerothCoord N q d t (VariableIndex2.multiIndexScalarVar ρ₀, i)) ^ (p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) - (wittLength N q t + 1) * W) *
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.n' ρ₀, i)) ^ relationDegree N q d t *
    linearCorrectionTaylorTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P

theorem natCast_sub_div_pow_eq {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem twistedExpansion_mem_weightAtMost (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) (ω : VariableIndex2 N q d (rankBound2 N t) × Fin d → ℝ)
    (w0 wn offset8 : ℝ) (h0 : ∀ ρ, ω (VariableIndex2.multiIndexScalarVar ρ, i) = w0) (hn : ω (VariableIndex2.n' ρ₀, i) = wn)
    (affine_height_le_projection_add_const : linearCorrectionTaylorTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) ω offset8)
    (hsum : ∑ ρ, cn ρ = approxDenominator N q d t * relationDegree N q d t) :
    twistedLowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) ω
      (((approxDenominator N q d t * relationDegree N q d t : ℕ) - cn ρ₀ : ℝ) * w0 +
        ((p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) - (wittLength N q t + 1) * W : ℕ) : ℝ) * (w0 / (p : ℝ) ^ wittLength N q t) +
        relationDegree N q d t * wn + offset8) := by
  have h1 := prod_pow_mem_weight_at_most2 ω (Finset.univ.erase ρ₀)
    (fun ρ => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.multiIndexScalarVar ρ, i)))
    cn (fun ρ => ω (VariableIndex2.multiIndexScalarVar ρ, i)) (fun ρ _ => frobeniusLift_X_mem_weightAtMost (wittLength N q t) ω _)
  have h2 := X_pow_mem_weightAtMost (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) ω (VariableIndex2.multiIndexScalarVar ρ₀, i)
    (p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) - (wittLength N q t + 1) * W)
  have h3 := pow_mem_weight_le (frobeniusLift_X_mem_weightAtMost (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) ω (VariableIndex2.n' ρ₀, i)) (relationDegree N q d t)
  refine mem_weight_at_most_mono7 (le_of_eq ?_) (mul_mem_weightAtMost (mul_mem_weightAtMost (mul_mem_weightAtMost h1 h2) h3) affine_height_le_projection_add_const)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((approxDenominator N q d t * relationDegree N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((approxDenominator N q d t * relationDegree N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section BlockSection
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem frobeniusLift_X6 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, witt_variables_coeff_zero8, Nat.add_sub_cancel]
  try rfl

theorem frobeniusLift_mem_relationSpace (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy, i)) -
            (∑ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.multiIndexScalarVar ρ, i))) ^
              approxDenominator N q d t * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero, i)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
        (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
  have h := lifted_relations_membership N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inl 0))) i (one_le_multi_index_relation_bound N q d t u)
  simpa [presentationRelations, relationFamily2, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem frobeniusLift_slot_mem_relationSpace (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.n' ρ, i)) -
            wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.multiIndexScalarVar ρ, i)) *
              wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero, i)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
        (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
  have h := lifted_relations_membership N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inl ρ)) i (one_le_multi_index_relation_bound N q d t u)
  simpa [presentationRelations, relationFamily2, map_sub, map_mul, rename_X, map_X] using h
end BlockSection

end ArithmeticCore.Roth2.Subspace2
