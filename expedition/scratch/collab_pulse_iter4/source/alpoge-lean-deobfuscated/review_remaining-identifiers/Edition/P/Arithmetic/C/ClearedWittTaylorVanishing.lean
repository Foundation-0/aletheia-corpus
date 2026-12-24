/- Reading edition
Combines Witt product coefficient bounds, support control and the truncated inverse
identity to prove a cleared Taylor sum vanishes for polynomials vanishing on the quotient
graph.
-/

import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

section Weights3
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weightAtMost_zero (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 :=
  mem_weightAtMost_iff.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WittAuxiliary.WeightedBounds.eq_zero_of_mem_support_C ha]
    simp [indexWeight]

theorem C_mem_exact_weight_zero2 (ω : ι → ℝ) (x : K) : (C x : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 :=
  mem_exactWeight_iff.2 fun a ha => by
    rw [WittAuxiliary.WeightedBounds.eq_zero_of_mem_support_C ha]
    simp [indexWeight]

theorem X_mem_exactWeight [Nontrivial K] (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ exactWeight p dep K 1 (coordWeight p v) :=
  mem_exactWeight_iff.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [indexWeight, Finsupp.weight_single]

theorem coeff_X_mem_weight_at_most_zero {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (CoordPolynomial K dep)).coeff a ∈ weightAtMost p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_mem_weightAtMost_zero ω
  · exact zero_mem _

variable (p K dep) in
def coeffwiseWeightAtMost (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (CoordPolynomial K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weightAtMost p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (CoordPolynomial K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem mem_coeffwise_weight_at_most {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (CoordPolynomial K dep)} :
    P ∈ coeffwiseWeightAtMost p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weightAtMost p dep K ω t := Iff.rfl

variable (p K dep) in
def coeffwiseFiltration2 (σ : Type) (ω : ι → ℝ) (c : ℝ) : WittAuxiliary.Filtration2 (MvPolynomial σ (CoordPolynomial K dep)) where
  F k := coeffwiseWeightAtMost p K dep σ ω (c * k)
  one := mem_coeffwise_weight_at_most.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_mem_weightAtMost_zero (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_coeffwise_weight_at_most.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_weightAtMost (mem_coeffwise_weight_at_most.1 hP b.1) (mem_coeffwise_weight_at_most.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def exactWeightFiltration (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial R dep) where
  F k := (exactWeight p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact C_mem_exact_weight_zero2 1 1
  mul := by
    intro x y P Q hP hQ
    have h := weightedHomog_mul_mem ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem mem_exact_weight_filtration {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : CoordPolynomial R dep} :
    P ∈ (exactWeightFiltration p R dep c).F k ↔ P ∈ exactWeight p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end Weights3

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem witt_variable_coeffwise_degree_zero (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration2 p K dep (CoordIndex fun _ : κ => N) ω c) 0 m
        (wittVariables p (fun _ : κ => N) (CoordPolynomial K dep) i) := by
  intro k _
  refine mem_coeffwise_weight_at_most.2 fun a => ?_
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · simpa using coeff_X_mem_weight_at_most_zero (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (CoordIndex fun _ : κ => N) (CoordPolynomial K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem witt_variable_exact_degree_one [Nontrivial K] (N m : ℕ) (i : κ) :
    WittAuxiliary.HasWittDegreeBound (exactWeightFiltration p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
        (wittVariables p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_exact_weight_filtration]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · have e : coordWeight (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [coordWeight]; push_cast; ring
    rw [← e]
    exact X_mem_exactWeight _
  · exact zero_mem _

theorem map_C_exact_degree_zero {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WittAuxiliary.HasWittDegreeBound (exactWeightFiltration p R dep c) 0 m (WittVector.map (C : R →+* CoordPolynomial R dep) Z) := by
  intro k _
  rw [mem_exact_weight_filtration, WittVector.map_coeff]
  simpa using C_mem_exact_weight_zero2 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem map_C_coeffwise_degree_one (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (WittCoordinatePolynomial K (m + 1) ι))
    (hDataZ : ∀ k < m + 1, Z.coeff k ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration2 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : WittCoordinatePolynomial K (m + 1) ι →+* MvPolynomial σ (WittCoordinatePolynomial K (m + 1) ι)) Z) := by
  intro k hk
  refine mem_coeffwise_weight_at_most.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hDataZ k (by omega)
  · exact zero_mem _

theorem eval_mem_exact_image_mul_weight {n : ℕ} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : CoordPolynomial (WittCoordinatePolynomial K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ weightAtMost p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ exactWeight p (fun _ : κ => n) (WittCoordinatePolynomial K n ι) 1 w) :
    MvPolynomial.eval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      positiveFilteredSpan p K n w r * weightAtMost p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_exactWeight_iff.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_exactWeight_iff.1 h2 a ha
  · show MvPolynomial.aeval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
        (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_mul_eq_eval {m : ℕ} (r : CoordinateFamily p κ (WittCoordinatePolynomial K (m + 1) ι)) (i : κ)
    (Z : WittVector p (WittCoordinatePolynomial K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval
        (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((wittVariables p (fun _ : κ => m + 1) (WittCoordinatePolynomial K (m + 1) ι) i *
        WittVector.map (C : WittCoordinatePolynomial K (m + 1) ι →+* CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hDataZ : WittVector.map (MvPolynomial.eval fun v : CoordIndex (fun _ : κ => m + 1) =>
      (r v.1.1).coeff v.1.2)
      (WittVector.map (C : WittCoordinatePolynomial K (m + 1) ι →+* CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (wittVariables p (fun _ : κ => m + 1) (WittCoordinatePolynomial K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval
        (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : CoordIndex fun _ : κ => m + 1) : CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : CoordIndex fun _ : κ => m + 1)).symm
  rw [hDataZ]
  refine WittAuxiliary.truncate_eq_iff_coeff.1 ?_ j hj
  rw [map_mul, map_mul, WittAuxiliary.truncate_eq_iff_coeff.2 hY]

end Evaluation

theorem witt_product_coeff_bound : HasWittProductCoeffBound := by
  intro p _ K _ _ n ι κ r i Z ω γ hDataZ j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (witt_variable_coeffwise_degree_zero (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (map_C_coeffwise_degree_one m (CoordIndex fun _ : κ => m + 1) ω γ Z hDataZ) j hj'
  have h2 := (witt_variable_exact_degree_one (p := p) (K := WittCoordinatePolynomial K (m + 1) ι) (m + 1) m i).mul
    (map_C_exact_degree_zero (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeff_mul_eq_eval r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [mem_exact_weight_filtration, e2] at h2
  have hApplied := mem_coeffwise_weight_at_most.1 h1
  rw [e1] at hApplied
  exact eval_mem_exact_image_mul_weight r ω _ _ _ hApplied h2

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem index_weight_eq_scaled_perturbation {n : ℕ} {ι : Type} (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a = (wittWeightedDegree p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [indexWeight, wittWeightedDegree, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem perturbationWeight_le {n : ℕ} {ι : Type} (hn : 0 < n)
    {a : WittMultiIndex fun _ : ι => n} {b : ℕ}
    (h : indexWeight p 1 a ≤ b) : wittWeightedDegree p a ≤ p ^ (n - 1) * b := by
  rw [index_weight_eq_scaled_perturbation] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (wittWeightedDegree p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) =
      (wittWeightedDegree p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (wittWeightedDegree p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem ev_teichmuller_mul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S)
    (y : CoordinateFamily p ι S) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ wittWeightedDegree p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittAuxiliary.teichmuller_mul_coeff2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [wittWeightedDegree, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem map_witt_eval4 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    evalWittPolynomial p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (evalWittPolynomial p K z P) := by
  have h : evalWittPolynomial p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (evalWittPolynomial p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [evalWittPolynomial]
  exact RingHom.congr_fun h P

private theorem map_witt_inverse_numerator {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittInverseNumerator m D) = wittInverseNumerator m (WittVector.map f D) := by
  simp [wittInverseNumerator, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem mul_coeff_eq_of_truncated_eq {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S}
    (h : WittCoeffAgreement2 m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate];
                                          exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem quotient_correction_under_map (hE : HasTruncatedInverseIdentity) {S : Type} [CommRing S] [Algebra K S]
    [CharP S p]
    (φ : WittCoordinatePolynomial K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den) * y =
      WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S)
          (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((graphSubstitution2 p K n den num (.inr l)).coeff j) =
      (φ ((evaluatedDenominator p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (wittVariables p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (graphSubstitution2 p K n den num (.inr l)) =
      (y - WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (wittVariables p _ K (.inr l))) *
        (WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den) *
          wittInverseNumerator n (WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S)
              (evaluatedDenominator p K n (β := β) den))) := by
    simp only [graphSubstitution2, Sum.elim_inr, rel, map_mul, map_neg, map_sub, map_witt_inverse_numerator]
    rw [← hy]
    simp only [evaluatedDenominator]
    ring
  have hEval := hE p S n (WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den))
  have hc : φ ((graphSubstitution2 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (graphSubstitution2 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, mul_coeff_eq_of_truncated_eq hEval _ hj, ← map_pow, mul_comm, WittAuxiliary.teichmuller_mul_coeff2,
      WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α]
  [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem addition_pullback_support_subset {b : ℕ} {A : WittCoordinatePolynomial K n (α ⊕ β)} (hA : A ∈ weightAtMost p _ K 1 b) :
    (wittAdditionPullback p _ K A).support ⊆ indicesWeightAtMost p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold indicesWeightAtMost
  rw [Set.Finite.mem_toFinset]
  show indexWeight p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hNonzero
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hNonzero
  have h1 := (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ indexWeight p (1 : α ⊕ β → ℝ) a := indexWeight_nonneg (fun _ => by simp) a
  linarith

private theorem cleared_taylor_vanishing_under_map (hE : HasTruncatedInverseIdentity) {S : Type} [Field S] [Algebra K S]
    [CharP S p]
    (φ : WittCoordinatePolynomial K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : WittCoordinatePolynomial K n (α ⊕ β)}
    (hn : 0 < n)
    (hden : denominatorFrobeniusPower p K n (β := β) den ≠ 0) (hA : A ∈ weightAtMost p _ K 1 b)
    (hV : VanishesOnGraph p K n den num A) :
    ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, D p K I A * ((evaluatedDenominator p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - wittWeightedDegree p I)) * ev K _ (graphSubstitution2 p K n den num)
          (monomial I 1)) = 0 := by
  have hc0 : (evaluatedDenominator p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (evaluatedDenominator p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hD0Eq⟩ : ∃ d0, φ ((evaluatedDenominator p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have hD0NeZero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hD0Eq, h, map_zero]))
  let X : CoordinateFamily p (α ⊕ β) S := CoordinateFamily.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (wittVariables p _ K)
  let mappedDen : WittVector p S := WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den)
  have hCoeffZero : mappedDen.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hD0Eq
  have hU : IsUnit mappedDen := WittVector.isUnit_of_coeff_zero_ne_zero mappedDen (by rw [hCoeffZero]; exact hD0NeZero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S)
        (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, mappedDen * y l =
      WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S)
          (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)) := fun l => by
    show mappedDen * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : CoordinateFamily p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a =>
      WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (wittVariables p _ K (.inl a)) := by
    funext a
    simp [η, X, CoordinateFamily.map]
  have hDenEq : evalWittPolynomial p K ((X + η) ∘ Sum.inl) den = mappedDen := by
    rw [hxl, map_witt_eval4]
    all_goals rfl
  have hNumEq : ∀ l, evalWittPolynomial p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S)
          (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, map_witt_eval4]
  have hEvZero : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hDenEq, hCoeffZero]; exact hD0NeZero) fun l => by
    rw [hDenEq, hNumEq, ← hy l]
    simp [η]
  have hPhiEv : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := ev_map_eq (p := p) φ (wittVariables p (fun _ : α ⊕ β => n) K) Q
    rwa [ev_witt_variables] at h
  have hEvalMonomial : ∀ I : WittMultiIndex fun _ : α ⊕ β => n, φ (ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ wittWeightedDegree p I * ev K _ η (monomial I 1) := by
    intro I
    rw [ev_map_eq, ← ev_teichmuller_mul_monomial (d0 ^ n) η I]
    congr 1
    refine ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [graphSubstitution2, CoordinateFamily.map, η]
    · rw [show (CoordinateFamily.map (φ : WittCoordinatePolynomial K n (α ⊕ β) →+* S) (graphSubstitution2 p K n den num) (.inr l)).coeff
          (i : ℕ) =
          φ ((graphSubstitution2 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        quotient_correction_under_map den num hE φ l (y l) (hy l) i.2, WittAuxiliary.teichmuller_mul_coeff2, hD0Eq]
      all_goals rfl
  have hP : ∀ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, wittWeightedDegree p I ≤ p ^ (n - 1) * b :=
      fun I hI => by
    unfold indicesWeightAtMost at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact perturbationWeight_le hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((evaluatedDenominator p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - wittWeightedDegree p I)) * ev K _ (graphSubstitution2 p K n den num)
            (monomial I 1)))
      = ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, hEvalMonomial I, hPhiEv (D p K I A), hD0Eq]
        have e : n * (p ^ (n - 1) * b - wittWeightedDegree p I) + n * wittWeightedDegree p I =
            n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (wittWeightedDegree p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, ev_add_taylor X η A (addition_pullback_support_subset hA)]
    _ = 0 := by rw [hEvZero, mul_zero]

end

end ArithmeticCore.UniformSelection.IsSplitGadget

theorem ArithmeticCore.UniformSelection.IsSplitGadget.taylor_vanishing_of_inverse_identity : ArithmeticCore.UniformSelection.IsSplitGadget.TaylorVanishingOfInverseIdentity := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (ArithmeticCore.UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K
        (FractionRing (ArithmeticCore.UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K n (α ⊕ β)))).injective p
  exact ArithmeticCore.UniformSelection.IsSplitGadget.cleared_taylor_vanishing_under_map den num hE
    (IsScalarTower.toAlgHom K (ArithmeticCore.UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K n (α ⊕ β))
        (FractionRing (ArithmeticCore.UniformSelection.WittPolynomialInputs.WittCoordinatePolynomial K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV

end

end
