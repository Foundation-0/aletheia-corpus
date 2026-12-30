import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace NatWeight

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def coordWeight (v : Var (fun _ : Tw' ι φ s => n)) : ℤ := ((omN n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def grading : WittJetsTheory.Fil (O K (fun _ : Tw' ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (coordWeight (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : O K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem weight_coordWeight (a : Mon (fun _ : Tw' ι φ s => n)) :
    Finsupp.weight (coordWeight p n k τ) a = (wtN p n k τ a : ℤ) := by
  rw [wtN, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [coordWeight]

theorem mem_wEq_of_mem_grading {F : O K (fun _ : Tw' ι φ s => n)} {N : ℕ}
    (h : F ∈ (grading p K n k τ).F N) : F ∈ wEq p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [wEq, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [weight_coordWeight] at h'
  exact_mod_cast h'

theorem universal_components_natWeight (l : Tw' ι φ s) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (grading p K n k τ) (omN n k τ l) m (uni p (fun _ : Tw' ι φ s => n) K l) := by
  intro j _
  simp only [uni, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (coordWeight p n k τ) (⟨(l, j), h⟩ : Var (fun _ : Tw' ι φ s => n)) using 1
    simp [coordWeight]
  · exact zero_mem _

theorem weight_hom_exponent (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (kap n k τ) a ≤ E) :
    Finsupp.weight (omN (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (tT : Tw' ι φ s) (E - Finsupp.weight (kap n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • kap n k τ l) + (E - Finsupp.weight (kap n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem sum_support_mul_eq_weight (S : Tw' ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (omN n k τ v : ℤ) = (Finsupp.weight (omN n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ}

theorem intCast_components_weight_zero (c : ℤ) : WittJetsTheory.ComponentsInFiltration Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact WittJetsTheory.ComponentsInFiltration.zero
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add WittJetsTheory.ComponentsInFiltration.one)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittJetsTheory.ComponentsInFiltration.one.neg

theorem prod_pow_components_weight_sum {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WittJetsTheory.ComponentsInFiltration Φ (γ v) m (f v)) :
    WittJetsTheory.ComponentsInFiltration Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittJetsTheory.ComponentsInFiltration.one
  | insert v t hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end NatWeight

open NatWeight in
theorem relHomog : RelHomog := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply mem_wEq_of_mem_grading
  have key : WittJetsTheory.ComponentsInFiltration (grading (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n k τ)
      (MaxSupportWeight (kap n k τ) (ρ i) : ℤ) j (rNew (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [rNew, rho', hom]
    rw [map_sum]
    refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
    have hwt : Finsupp.weight (kap n k τ) a ≤ MaxSupportWeight (kap n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (kap n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (intCast_components_weight_zero _ |>.mul (prod_pow_components_weight_sum _ _ _ (fun v => (omN n k τ v : ℤ))
      fun v _ => universal_components_natWeight p _ n k τ v j)).of_eq ?_
    rw [zero_add, sum_support_mul_eq_weight, weight_hom_exponent (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end AbcNumberFields.E.Homog
