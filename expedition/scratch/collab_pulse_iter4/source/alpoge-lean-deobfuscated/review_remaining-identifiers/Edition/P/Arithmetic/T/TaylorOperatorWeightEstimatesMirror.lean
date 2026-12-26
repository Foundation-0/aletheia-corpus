/- Reading edition
Mirrors the truncated Taylor operator development, giving index weight identities,
derivative vanishing for pulled-back variables, weight filtration closure under products,
and coefficient bounds for evaluated quotient Witt families.
-/

import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem indexWeight_one_eq {ι : Type} (I : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 I = wittWeightedDegree p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [indexWeight, wittWeightedDegree, Finsupp.weight_apply, Finsupp.sum, coordWeight, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem inl_support_factor_eq (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : WittMultiIndex fun _ : α ⊕ β => n}
    {v : CoordIndex fun _ : α ⊕ β => n}
    (hWitness : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (graphSubstitution2 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hWitness ?_
  rw [ha]
  simp [graphSubstitution2, Finsupp.mem_support_iff.1 hWitness]

omit [Fact p.Prime] in
theorem pull_inl_eq_rename (N : WittCoordinatePolynomial K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : CoordIndex fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : CoordIndex fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : WittCoordinatePolynomial K n α →ₐ[K] WittCoordinatePolynomial K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, ev_X]
  erw [rename_X]
  simp [wittVariables, v.2]
  rfl

theorem coeff_eq_zero_of_mixed_index [Fintype α] [Fintype β] (N : WittCoordinatePolynomial K n α) {J : WittMultiIndex fun _ : α ⊕ β => n}
    {v : CoordIndex fun _ : α ⊕ β => n}
    (hWitness : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ weightAtMost p _ K ω 0 := by
    rw [pull_inl_eq_rename]
    refine mem_weightAtMost_iff.2 fun b hb => ?_
    have hOmegaZeroOnSupport : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [hOmegaZeroOnSupport u hu, zero_mul, smul_zero]).le
  have h1 := deriv_mem_weightedDegLe J h0
  have hpos : 0 < indexWeight p ω J := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (coord_weight_pos u).le))
      ⟨v, hWitness, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hWitness)) (by simpa [ω] using coord_weight_pos v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra hNonzero
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hNonzero
  have := (mem_weightAtMost_iff.1 h1) a ha
  have := indexWeight_nonneg (p := p) hω a
  linarith

theorem D_one_eq_zero_of_ne_zero {ι : Type} {dep : ι → ℕ} {I : WittMultiIndex dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [diff_eq_coeff_addition_pullback, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem taylorOperator_apply [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : WittCoordinatePolynomial K n (α ⊕ β)) :
    taylorOperator2 p K n den num t A = ∑ I ∈ indicesWeightBelow p (fun _ : α ⊕ β => n) t, D p K I A *
      ((evaluatedDenominator p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - wittWeightedDegree p I)) *
        ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) := by
  simp [taylorOperator2, LinearMap.sum_apply, mul_assoc]

theorem mem_indicesWeightBelow_iff {ι : Type} [Finite ι] {t : ℝ} {I : WittMultiIndex fun _ : ι => n} :
    I ∈ indicesWeightBelow p (fun _ : ι => n) t ↔ indexWeight p 1 I < t := by
  simp only [indicesWeightBelow, indicesWeightAtMost, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem taylor_pullback_linearity : HasTaylorPullbackLinearity := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [taylorOperator_apply, taylorOperator_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, hWitness, a, ha⟩ := hI
    rw [inl_support_factor_eq den num hWitness ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [diff_mul, Finset.sum_eq_single (0, I)]
    · rw [D_zero]
      rfl
    · intro q hq hNonzero
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hQNeZero : q.1 ≠ 0 := by
        intro h
        apply hNonzero
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, hWitness⟩ := Finsupp.support_nonempty_iff.2 hQNeZero
      have hVMemSupport : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at hWitness ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v hVMemSupport a)
      · rw [coeff_eq_zero_of_mixed_index N hWitness h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem taylor_value_at_one : HasTaylorValueAtOne := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [taylorOperator_apply, Finset.sum_eq_single 0]
  · rw [D_zero]
    simp only [Module.End.one_apply, wittWeightedDegree, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, denominatorFrobeniusPower, evaluatedDenominator]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [D_one_eq_zero_of_ne_zero hI, zero_mul]
  · intro h
    exact absurd (mem_indicesWeightBelow_iff.2 (by simp [indexWeight]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_weightAtMost_of_le3 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : WittCoordinatePolynomial K n ι}
    (h : Q ∈ weightAtMost p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weightAtMost p _ K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

theorem one_mem_weightAtMost {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : WittCoordinatePolynomial K n ι) ∈ weightAtMost p _ K ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [indexWeight] using hγ

def scaledWeightFiltration4 {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittAuxiliary.Filtration2 (WittCoordinatePolynomial K n ι) where
  F x := (weightAtMost p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : WittCoordinatePolynomial K n ι) ∈ weightAtMost p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact one_mem_weightAtMost le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightAtMost p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weightAtMost ha hb

theorem ev_monomial_mem_weightAtMost3 {ι κ : Type} {τ : ι → ℝ} (z : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (a : ℝ)
    (hz : ∀ v : CoordIndex fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weightAtMost p _ K τ (a * coordWeight p v))
    (I : WittMultiIndex fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ weightAtMost p _ K τ (a * indexWeight p 1 I) := by
  classical
  have key : ∀ s : Finset (CoordIndex fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      weightAtMost p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * coordWeight p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_weightAtMost (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact mul_mem_weightAtMost (pow_mem_weight_le (hz v) _) ih
  have e : a * indexWeight p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * coordWeight p v) := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem quotient_coeff_mem_weightAtMost [CharP K p] {α β : Type} (hID : HasInverseNumeratorWeightBounds)
    (hApproximation12 : RelationCoeffWeightBound)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : CoordIndex fun _ : α ⊕ β => n) :
    (graphSubstitution2 p K n den num v.1.1).coeff v.1.2 ∈ weightAtMost p _ K τ (t₀ * (n * c + 1) * coordWeight p v) := by
  have hWitness : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [graphSubstitution2]
  have hR := hApproximation12 p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration4 (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ weightAtMost p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration4 (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittInverseNumerator n (evaluatedDenominator p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (evaluatedDenominator p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ weightAtMost p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WittAuxiliary.HasWittDegreeBound.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * coordWeight p v := by
    simp only [u, coordWeight]
    push_cast
    ring
  change (rel p K n den num l * -wittInverseNumerator n (evaluatedDenominator p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem flat_approximation_weight_bound : TaylorOperatorReduction := by
  intro hID hApproximation12 p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [taylorOperator_apply]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := mem_indicesWeightBelow_iff.1 hI
  have hR := hApproximation12 p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := wittWeightedDegree p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hqPos2 : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hCastInv : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have hLq : (L : ℝ) * q = indexWeight p 1 I := by
    rw [indexWeight_one_eq, hq, mul_div_assoc]
  have hLLePowMulT : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [hLq, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, hCastInv, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hqPos2.le).le
  have hLead3 := pow_mem_weight_le (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have hFractionEstimate := ev_monomial_mem_weightAtMost3 (graphSubstitution2 p K n den num) (t₀ * (n * c + 1))
    (quotient_coeff_mem_weightAtMost hID hApproximation12 den num hden hnum h0 hτ) I
  refine mem_weightAtMost_of_le3 (mul_mem_weightAtMost (deriv_mem_weightedDegLe I hA) (mul_mem_weightAtMost hLead3 hFractionEstimate)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - indexWeight p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hLLePowMulT, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * hCastInv - (n * t₀ * c) * hLq
  rw [he]
  have h1 : t₀ * indexWeight p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := indexWeight_nonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section squareThickening
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem one_mem_exactWeight {ι : Type} {ω : ι → ℝ} : (1 : WittCoordinatePolynomial K n ι) ∈ exactWeight p _ K ω 0 := by
  classical
  refine mem_exactWeight_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [indexWeight]

theorem weightAtMost_mul_le2 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    weightAtMost p (fun _ : ι => n) K ω a * weightAtMost p _ K ω a' ≤ weightAtMost p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

theorem weightFiltration_mul_le {ι κ : Type} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (w w' : ℝ) :
    positiveFilteredSpan p K n w r * positiveFilteredSpan p K n w' r ≤ positiveFilteredSpan p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, weightedHomog_mul_mem hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem mul_mem_exactEval_weightAtMost {ι κ : Type} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : WittCoordinatePolynomial K n ι}
    (hx : x ∈ positiveFilteredSpan p K n w r * weightAtMost p _ K 1 (a * w))
    (hy : y ∈ positiveFilteredSpan p K n w' r * weightAtMost p _ K 1 (a * w')) :
    x * y ∈ positiveFilteredSpan p K n (w + w') r * weightAtMost p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (weightFiltration_mul_le r w w') (weightAtMost_mul_le2 _ _) h

theorem one_mem_exactEval_weightAtMost {ι κ : Type} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (a : ℝ) :
    (1 : WittCoordinatePolynomial K n ι) ∈ positiveFilteredSpan p K n 0 r * weightAtMost p _ K 1 (a * 0) := by
  rw [← mul_one (1 : WittCoordinatePolynomial K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, one_mem_exactWeight, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (one_mem_weightAtMost le_rfl)

theorem eval_monomial_mem_exactEval_weight {ι κ σ : Type} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι))
    (z : CoordinateFamily p σ (WittCoordinatePolynomial K n ι)) (a : ℝ)
    (hz : ∀ v : CoordIndex fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ positiveFilteredSpan p K n (coordWeight p v) r * weightAtMost p _ K 1
        (a * coordWeight p v))
    (I : WittMultiIndex fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ positiveFilteredSpan p K n (indexWeight p 1 I) r * weightAtMost p _ K 1 (a * indexWeight p 1 I) := by
  classical
  have hCoeffMem32 : ∀ (v : CoordIndex fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      positiveFilteredSpan p K n (k * coordWeight p v) r * weightAtMost p _ K 1 (a * (k * coordWeight p v)) := by
    intro v k
    induction k with
    | zero => simpa using one_mem_exactEval_weightAtMost r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mul_mem_exactEval_weightAtMost r a ih (hz v)
  have key : ∀ s : Finset (CoordIndex fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      positiveFilteredSpan p K n (∑ v ∈ s, (I v : ℝ) * coordWeight p v) r * weightAtMost p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * coordWeight p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_exactEval_weightAtMost r a
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact mul_mem_exactEval_weightAtMost r a (hCoeffMem32 v (I v)) ih
  have e : indexWeight p 1 I = ∑ v ∈ I.support, (I v : ℝ) * coordWeight p v := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem mem_weightAtMost_aux {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : WittCoordinatePolynomial K n ι} (hn : 0 < n)
    {I : WittMultiIndex fun _ : κ => n} {x : ℕ} (hI : indexWeight p 1 I ≤ x)
    (hQ : Q ∈ weightAtMost p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    wittWeightedDegree p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - wittWeightedDegree p I)) ∈ weightAtMost p _ K τ (n * a * (x - indexWeight p 1 I)) := by
  set L := wittWeightedDegree p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hqPos2 : 0 < q := by positivity
  have hCastInv : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have hLq : (L : ℝ) * q = indexWeight p 1 I := by
    rw [indexWeight_one_eq, hq, mul_div_assoc]
  have hLLePowMulX : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [hLq, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, hCastInv, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 hqPos2
  refine ⟨hLLePowMulX, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - indexWeight p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hLLePowMulX, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * hCastInv - (n * a) * hLq
  have h := pow_mem_weight_le hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end squareThickening

theorem taylor_thickening_of_coeff_bounds : TaylorThickeningOfCoeffBounds := by
  intro hSumZero hAuxBound hApproximation12 p _ K _ _ n α β _ _ den num c t hn ht hden hnum hFrob b A hTLeB hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast hTLeB
  have hR1 := hApproximation12 p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have hLead3 := (hR1 0 hn).1
  set f : WittMultiIndex (fun _ : α ⊕ β => n) → WittCoordinatePolynomial K n (α ⊕ β) := fun I => D p K I A *
    ((evaluatedDenominator p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - wittWeightedDegree p I)) *
      ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) with hf
  have hDenPowMulEq : denominatorFrobeniusPower p K n (β := β) den ^ (n * (b - t)) * taylorOperator2 p K n den num t A =
      ∑ I ∈ indicesWeightBelow p (fun _ : α ⊕ β => n) t, f I := by
    rw [taylorOperator_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (mem_weightAtMost_aux hn (mem_indicesWeightBelow_iff.1 hI).le hLead3).1
    have hIndexLePowMulB : wittWeightedDegree p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ hTLeB)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - wittWeightedDegree p I) =
        n * (p ^ (n - 1) * b - wittWeightedDegree p I) := by
      zify [hTLeB, hL, hIndexLePowMulB]
      ring
    simp only [hf, denominatorFrobeniusPower, evaluatedDenominator]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (indicesWeightAtMost p (fun _ : α ⊕ β => n) b)
    (fun I => indexWeight p 1 I < t) f
  have hWeightFilterEq : (indicesWeightAtMost p (fun _ : α ⊕ β => n) b).filter (fun I => indexWeight p 1 I < t) =
      indicesWeightBelow p _ t := by
    ext I
    simp only [indicesWeightBelow, indicesWeightAtMost, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have hSumEqZero : ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, f I = 0 :=
      hSumZero p K n α β den num b A hn hFrob hA hV
  rw [hWeightFilterEq, hSumEqZero] at hsplit
  rw [hDenPowMulEq, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have hWeightLeB : indexWeight p 1 I ≤ b := by
    have := hI.1
    simp only [indicesWeightAtMost, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have hTLeWeight : (t : ℝ) ≤ indexWeight p 1 I := not_lt.1 hI.2
  have hIndexWeightNonneg : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hm := eval_monomial_mem_exactEval_weight (rel p K n den num) (graphSubstitution2 p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [graphSubstitution2]
      · have := hAuxBound p K n α β den num c hden hnum l v.1.2 v.2
        simpa [coordWeight, mul_assoc] using this) I
  have hRelationBound : positiveFilteredSpan p K n (indexWeight p 1 I) (rel p K n den num) ≤
      squareThickening p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_weightAtLeast_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).symm ▸ hTLeWeight,
      mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).symm ▸ hWeightLeB⟩
  have hCoeffMem32 := (mem_weightAtMost_aux hn hWeightLeB hLead3).2
  have hy := mul_mem_weightAtMost (deriv_mem_weightedDegLe I hA) hCoeffMem32
  have hx := Submodule.mul_mem_mul (mul_le_mul' hRelationBound le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * indexWeight p 1 I + ((b : ℝ) - indexWeight p 1 I + n * (1 * c) * (b - indexWeight p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * indexWeight p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (graphSubstitution2 p K n den num) (monomial I 1) * (D p K I A *
      (evaluatedDenominator p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - wittWeightedDegree p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((weightAtMost_mul_le2 _ _).trans fun Q hQ => mem_weightAtMost_of_le3 hQ hle) hx

end ArithmeticCore.UniformSelection.IsSplitGadget
