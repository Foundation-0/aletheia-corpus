import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G

namespace PolynomialNormAndLatticeGenerators

open MvPolynomial

variable {σ τ : Type}

theorem mvNorm_eq_sum_of_subset (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : mvNorm f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold mvNorm
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem mvNorm_add_le (f g : MvPolynomial σ ℤ) : mvNorm (f + g) ≤ mvNorm f + mvNorm g := by
  classical
  rw [mvNorm_eq_sum_of_subset (f + g) (f.support ∪ g.support) support_add,
    mvNorm_eq_sum_of_subset f (f.support ∪ g.support) Finset.subset_union_left,
    mvNorm_eq_sum_of_subset g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem mvNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvNorm]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (mvNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mvNorm_monomial (m : σ →₀ ℕ) (c : ℤ) : mvNorm (monomial m c) = c.natAbs := by
  classical
  rw [mvNorm_eq_sum_of_subset _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem mvNorm_mul_le (f g : MvPolynomial σ ℤ) : mvNorm (f * g) ≤ mvNorm f * mvNorm g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (mvNorm_sum_le _ _).trans ?_
  unfold mvNorm
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (mvNorm_sum_le _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [mvNorm_monomial, Int.natAbs_mul]

theorem mvNorm_one_le : mvNorm (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, mvNorm_monomial]
  rfl

theorem mvNorm_C (c : ℤ) : mvNorm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, mvNorm_monomial]

theorem mvNorm_pow_le (f : MvPolynomial σ ℤ) (n : ℕ) : mvNorm (f ^ n) ≤ mvNorm f ^ n := by
  induction n with
  | zero => simpa using (mvNorm_one_le (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mvNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem mvNorm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvNorm_one_le (σ := σ))
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (mvNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem apply_le_sum (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem sum_tsub_le (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end PolynomialNormAndLatticeGenerators

open MvPolynomial PolynomialNormAndLatticeGenerators

theorem normTotalDegreeSumLe_holds : NormTotalDegreeSumLe := by
  intro σ ι s f
  exact ⟨mvNorm_sum_le s f, totalDegree_finsetSum s f⟩

theorem normTotalDegreeMulLe_holds : NormTotalDegreeMulLe := by
  intro σ f g
  exact ⟨mvNorm_mul_le f g, totalDegree_mul f g⟩

theorem G4pderiv_holds : G4pderiv := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(mvNorm_sum_le _ _).trans ?_, ?_⟩
  · rw [show mvNorm f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mvNorm_monomial, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((apply_le_sum m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((sum_tsub_le m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem G4subst_holds : G4subst := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM hlam => (mvNorm_sum_le _ _).trans ?_, fun hdeg => ?_⟩
  · rw [show mvNorm f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (mvNorm_mul_le _ _).trans ?_
    rw [mvNorm_C]
    refine Nat.mul_le_mul_left _ ?_
    calc mvNorm (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, mvNorm (lam i ^ m i) := mvNorm_prod_le _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (mvNorm_pow_le _ _).trans (Nat.pow_le_pow_left (hlam i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hdeg i))
      _ ≤ f.totalDegree := le_totalDegree hm

end IsogenyEstimate.G
