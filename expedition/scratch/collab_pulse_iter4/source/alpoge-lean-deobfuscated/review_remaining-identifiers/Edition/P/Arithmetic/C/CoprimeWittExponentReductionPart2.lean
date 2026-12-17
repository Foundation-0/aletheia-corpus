/- Reading edition
Uses a modular inverse for an exponent prime to p and filtered Witt rescaling to derive
the coprime exponent reduction with weight bound 4W.
-/

module
public import P.Arithmetic.W.WittReductionCasesPart2
public import P.Arithmetic.W.WeightedWittPowerSubstitutionPart2
public import Q.SpecialSubvarieties.W.WittPowerTruncationAndChartApproximation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3.PivotWittReduction
open MvPolynomial WittAuxiliary ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.AuxVar.WeightedFiltration3

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def normalizedRowWittVector (i : Fin s) : WittVector p (MvPolynomial (WittReductionVar s m) L) :=
  zeroPaddedWittVector p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def baseWittVector : WittVector p (MvPolynomial (WittReductionVar s m) L) :=
  zeroPaddedWittVector p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def pivotPowerSubstitution (i₀ : Fin s) (e' : ℕ) (intervalProjection2 : Fin s → ℕ) (v : Fin s × Fin m) : MvPolynomial (WittReductionVar s m) L :=
  if v.1 = i₀ then (baseWittVector p L * normalizedRowWittVector p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (normalizedRowWittVector p L v.1 * (normalizedRowWittVector p L i₀ ^ e') ^ (p ^ m - intervalProjection2 v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def doubledWeightFiltration (w : σ → ℕ) : Filtration2 (MvPolynomial σ R) where
  F r := admissible2 w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ admissible2 w (2 * 0)
    rw [mul_zero]
    exact (weightFiltration5 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ admissible2 w (2 * (x + y))
    rw [mul_add]
    exact (weightFiltration5 (R := R) w).mul ha hb

theorem mem_doubled_weight_filtration (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (doubledWeightFiltration (R := R) w).F r ↔ P ∈ admissible2 w (2 * r) := Iff.rfl

theorem doubled_weight_filtration_mono (w : σ → ℕ) : Monotone (doubledWeightFiltration (R := R) w).F := fun _ _ h =>
  weighted_filtration_monotone (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem normalized_row_witt_filtered (i : Fin s) :
    WittFilteredShifted (doubledWeightFiltration (R := L) (wittReductionWeight p (s := s) (m := m))) 0 m (normalizedRowWittVector p L i) := by
  intro j hj
  rw [mem_doubled_weight_filtration]
  rcases j with _ | j
  · simp only [normalizedRowWittVector, zeroPaddedWittVector, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one, mul_zero]
    exact (weightFiltration5 (R := L) _).one
  · simp only [normalizedRowWittVector, zeroPaddedWittVector, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine weighted_filtration_monotone _ ?_ ((weightFiltration5 _).mul
      (pow_mem_filtration2 (weightFiltration5 _) (variable_mem_weight_bound _ (Sum.inr i)) _) (variable_mem_weight_bound _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [wittReductionWeight, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem base_witt_degree_bound : HasWittDegreeBound (weightFiltration5 (R := L) (wittReductionWeight p (s := s) (m := m))) 1 m (baseWittVector p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [baseWittVector, zeroPaddedWittVector, WittVector.coeff_mk]
    refine weighted_filtration_monotone _ (le_of_eq ?_) (variable_mem_weight_bound _ _)
    simp [wittReductionWeight]
  · simp only [baseWittVector, zeroPaddedWittVector, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine weighted_filtration_monotone _ (le_of_eq ?_) (variable_mem_weight_bound _ _)
    simp [wittReductionWeight]

theorem unit_rescaling_polynomial_mem [CharP (MvPolynomial (WittReductionVar s m) L) p] (i₀ : Fin s) (e' : ℕ) (intervalProjection2 : Fin s → ℕ)
    (v : Fin s × Fin m) :
    pivotPowerSubstitution p L i₀ e' intervalProjection2 v ∈ admissible2 (wittReductionWeight p (s := s) (m := m)) ((3 * chartVariableWeight p v : ℕ) : ℤ) := by
  have hWittWeightSpec := doubled_weight_filtration_mono (R := L) (wittReductionWeight p (s := s) (m := m))
  have hε : WittFilteredShifted (doubledWeightFiltration (R := L) (wittReductionWeight p (s := s) (m := m))) 0 m (normalizedRowWittVector p L i₀ ^ e') :=
    WittFilteredShifted.pow hWittWeightSpec (normalized_row_witt_filtered p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hIndexNonneg : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold pivotPowerSubstitution
  split_ifs with h
  · have hWeightDegree : HasWittDegreeBound (weightFiltration5 (R := L) (wittReductionWeight p (s := s) (m := m))) ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (normalizedRowWittVector p L i₀ ^ e') := by
      intro j hj
      have h1 := WittFilteredShifted.toI hWittWeightSpec (fun j' hj' => hε j' (hj'.trans hk) :
        WittFilteredShifted (doubledWeightFiltration (R := L) (wittReductionWeight p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [mem_doubled_weight_filtration] at h1
      refine weighted_filtration_monotone _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : HasWittDegreeBound (weightFiltration5 (R := L) (wittReductionWeight p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1) (baseWittVector p L) :=
      fun j hj => base_witt_degree_bound p L j (hj.trans hk)
    refine weighted_filtration_monotone _ ?_ (HasWittDegreeBound.mul hu hWeightDegree ((v.2 : ℕ) + 1) le_rfl)
    simp only [chartVariableWeight]
    push_cast
    nlinarith [mul_nonneg hIndexNonneg hq]
  · have h1 := WittFilteredShifted.mul hWittWeightSpec (normalized_row_witt_filtered p L v.1) (WittFilteredShifted.pow hWittWeightSpec hε (p ^ m - intervalProjection2 v.1)) ((v.2 : ℕ) + 1) hk
    rw [mem_doubled_weight_filtration] at h1
    refine weighted_filtration_monotone _ ?_ h1
    simp only [chartVariableWeight]
    push_cast
    nlinarith [mul_nonneg hIndexNonneg hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem exists_inverse_mod_prime_pow (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hPowPos14 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hPowPos14.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem chart_row_weight_le_full_weight {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (rowPrimePowerWeight p i₀) b ≤ Finsupp.weight (chartVariableWeight p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold rowPrimePowerWeight chartVariableWeight
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem weight_triple_eq_three_mul {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * chartVariableWeight p v) b = 3 * Finsupp.weight (chartVariableWeight p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem map_mem_weight_bound_subgroup {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ admissible2 w x) : map g P ∈ admissible2 w x :=
  (mem_weight_bound_subgroup w).2 fun b hb => (mem_weight_bound_subgroup w).1 h b (support_map_subset g P hb)

theorem coeff_eq_of_truncate_eq_of_le {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem truncate_witt_mk_eq_of_coeff_eq {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (zeroPaddedWittVector p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [zeroPaddedWittVector, h0]
  · simp only [zeroPaddedWittVector, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end ArithmeticCore.UniformSelection.Approximation3.PivotWittReduction

open MvPolynomial WittAuxiliary ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.AuxVar.WeightedFiltration3 ArithmeticCore.UniformSelection.Approximation3.PivotWittReduction in
theorem ArithmeticCore.UniformSelection.Approximation3.approximation_over_prime_characteristic : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticCore.UniformSelection.Approximation3.PivotReductionOfNormalization p K := by
  intro p _ K _ _
  unfold ArithmeticCore.UniformSelection.Approximation3.PivotReductionOfNormalization ArithmeticCore.UniformSelection.Approximation3.PivotWittReduction ArithmeticCore.UniformSelection.Approximation3.HasWittReduction
  intro hNormAux hpPrime R _ _ s m W V q hqV hqW e i₀ N he hNBound
  obtain ⟨hc1, hChartWeightBound, hc3⟩ := ArithmeticCore.UniformSelection.AuxVar.chartPolynomial p K s m R e i₀ q
  have hWittWeightBound : WeightedDegeneration (chartVariableWeight p) W (wittPowerSubstitution p R m e i₀ q) := hc1 W hqW
  have hRowWeightBound : WeightedDegeneration (rowPrimePowerWeight p i₀) (min N W) (wittPowerSubstitution p R m e i₀ q) := fun b hb =>
    le_min (hNBound b hb) ((chart_row_weight_le_full_weight p i₀ b).trans (hWittWeightBound b hb))
  obtain ⟨intervalProjection2, het⟩ : ∃ intervalProjection2 : Fin s → ℕ, ∀ i, intervalProjection2 i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', hExponentEq⟩ := exists_inverse_mod_prime_pow p m (e i₀) he
  rw [← het] at hExponentEq
  haveI : CharP (MvPolynomial (WittReductionVar s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (WittReductionVar s m) R,
      ∀ v, G v = map (algebraMap K R) (pivotPowerSubstitution p K i₀ e' intervalProjection2 v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (wittPowerSubstitution p R m e i₀ q).support, C ((wittPowerSubstitution p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : WittReductionVar s m) ^ (min N W - Finsupp.weight (rowPrimePowerWeight p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hCoeffMulPow : C ((wittPowerSubstitution p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : WittReductionVar s m) ^ (min N W - Finsupp.weight (rowPrimePowerWeight p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((wittPowerSubstitution p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : WittReductionVar s m) ^ (min N W - Finsupp.weight (rowPrimePowerWeight p i₀) b) *
            ∏ v ∈ b.support, pivotPowerSubstitution p K i₀ e' intervalProjection2 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [hCoeffMulPow, coeff_C_mul, coeff_map, mul_comm ((wittPowerSubstitution p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hChartWeightBound V hqV b)
  · rw [← mem_iff_weighted_degree_le]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have hGWeightedMem : ∀ v, G v ∈ admissible2 (wittReductionWeight p (s := s) (m := m)) ((3 * chartVariableWeight p v : ℕ) : ℤ) := fun v => by
      rw [hG]
      exact map_mem_weight_bound_subgroup (algebraMap K R) _ (unit_rescaling_polynomial_mem p K i₀ e' intervalProjection2 v)
    have hMonomialWeight := prod_pow_mem_weight_bound (fun v => 3 * chartVariableWeight p v) (wittReductionWeight p (s := s) (m := m)) G hGWeightedMem b
    have hX := pow_mem_filtration2 (weightFiltration5 (R := R) (wittReductionWeight p (s := s) (m := m)))
      (variable_mem_weight_bound (R := R) (wittReductionWeight p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (rowPrimePowerWeight p i₀) b)
    have h := (weightFiltration5 (R := R) _).mul ((weightFiltration5 (R := R) _).mul
      (constant_mem_weight_bound_zero (wittReductionWeight p (s := s) (m := m)) ((wittPowerSubstitution p R m e i₀ q).coeff b)) hX) hMonomialWeight
    refine weighted_filtration_monotone _ ?_ h
    have h2 := hWittWeightBound b hb
    have h3 : min N W - Finsupp.weight (rowPrimePowerWeight p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : wittReductionWeight p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [wittReductionWeight]
    rw [weight_triple_eq_three_mul p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have hScaledConstCoeff : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hPowPos14 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, intervalProjection2 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hPowPos14
      have h2 := Int.emod_nonneg (e i) hPowPos14.ne'
      have h3 : ((intervalProjection2 i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (WittReductionVar s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (wittVarEval p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hNConstCoeff : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_mul_coeff2, pow_zero, pow_one, hScaledConstCoeff]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [WittChartRepresentation.pow_coeff_zero2, hNConstCoeff, one_pow]
    have hTeichMulConstCoeff : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_mul_coeff2, pow_zero, pow_one, mul_comm, ha]
    have hEvalBaseVar : wittVarEval p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [wittVarEval]
    have hTruncateMapBase : WittVector.truncate (m + 1) (WittVector.map φ (baseWittVector p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [baseWittVector, map_wittOfCoords]
      refine truncate_witt_mk_eq_of_coeff_eq p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [wittVarEval]
      · rw [hφ]; simp [wittVarEval]
    have hTruncateMapRows : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (normalizedRowWittVector p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [normalizedRowWittVector, map_wittOfCoords]
      refine truncate_witt_mk_eq_of_coeff_eq p _ _ (n i) ?_ fun j => ?_
      · rw [hNConstCoeff, map_one]
      · rw [hn, teichmuller_mul_coeff2, hφ]; simp [wittVarEval]
    have hPhiCoeff : ∀ v : Fin s × Fin m, φ (pivotPowerSubstitution p K i₀ e' intervalProjection2 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - intervalProjection2 v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold pivotPowerSubstitution
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_truncate_eq_of_le p ?_ hk
        simp only [map_mul, map_pow, hTruncateMapBase, hTruncateMapRows]
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_truncate_eq_of_le p ?_ hk
        simp only [map_mul, map_pow, hTruncateMapRows]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (pivotPowerSubstitution p K i₀ e' intervalProjection2 v)
        else φ (pivotPowerSubstitution p K i₀ e' intervalProjection2 v) := ⟨_, fun _ => rfl⟩
    have hEvalG : ∀ v, eval₂ f.toRingHom (wittVarEval p u u' t) (G v) = φ (pivotPowerSubstitution p K i₀ e' intervalProjection2 v) := fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have hScaledY : ∀ v, wittVarEval p (m := m) u u' t (Sum.inl (none, 0)) ^ rowPrimePowerWeight p i₀ v * y v =
        eval₂ f.toRingHom (wittVarEval p u u' t) (G v) := fun v => by
      rw [hEvalG, hEvalBaseVar, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, rowPrimePowerWeight, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, rowPrimePowerWeight, if_neg h, pow_zero, one_mul]
    have hH := hpPrime R A (Fin s × Fin m) (WittReductionVar s m) f.toRingHom (rowPrimePowerWeight p i₀) (min N W)
      (wittPowerSubstitution p R m e i₀ q) y G (wittVarEval p u u' t) (Sum.inl (none, 0)) hRowWeightBound hScaledY
    rw [hEvalBaseVar] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c) (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (zeroPaddedWittVector p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_witt_mk_eq_of_coeff_eq p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hTeichMulConstCoeff, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, hPhiCoeff, if_pos rfl, mul_assoc, teichmuller_mul_coeff2]
    have hTruncateOtherRow : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (zeroPaddedWittVector p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - intervalProjection2 i')) := fun i' hi' => by
      refine truncate_witt_mk_eq_of_coeff_eq p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hNConstCoeff, WittChartRepresentation.pow_coeff_zero2, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', hPhiCoeff, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((zeroPaddedWittVector p 1 fun j' => y (i₀, j')) ^ intervalProjection2 i *
          (if i = i₀ then 1 else zeroPaddedWittVector p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ intervalProjection2 i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((zeroPaddedWittVector p 1 fun j' => y (i₀, j')) ^ intervalProjection2 i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ intervalProjection2 i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * intervalProjection2 i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul, map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ intervalProjection2 i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [WittChartRepresentation.truncate_pow_eq_pow_mod (hNConstCoeff i₀) (e' * intervalProjection2 i₀), hExponentEq, ← WittChartRepresentation.truncate_pow_eq_pow_mod (hNConstCoeff i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = intervalProjection2 i + (p ^ m - intervalProjection2 i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1) ((zeroPaddedWittVector p 1 fun j' => y (i₀, j')) ^ intervalProjection2 i * zeroPaddedWittVector p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ intervalProjection2 i *
                (n i * (n i₀ ^ e') ^ (p ^ m - intervalProjection2 i))) := by
              simp only [map_mul, map_pow, hV0, hTruncateOtherRow i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ intervalProjection2 i * n i *
                (n i₀ ^ e') ^ (intervalProjection2 i + (p ^ m - intervalProjection2 i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1)) ((WittVector.teichmuller p a * u) ^ intervalProjection2 i * n i),
                truncate_pow_p_pow_eq_one hε0, mul_one]
    have hN := hNormAux A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_mul_coeff2, WittVector.mul_coeff_zero, teichmuller_mul_coeff2, WittChartRepresentation.pow_coeff_zero2, hTeichMulConstCoeff] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * hScaledConstCoeff i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by rw [teichmuller_mul_coeff2, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ intervalProjection2 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeff_eq_of_truncate_eq_of_le p hT hk).symm
