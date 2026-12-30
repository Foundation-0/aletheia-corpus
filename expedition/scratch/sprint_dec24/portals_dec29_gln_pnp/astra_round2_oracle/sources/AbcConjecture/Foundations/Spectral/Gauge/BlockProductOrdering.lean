module

public import AbcConjecture.Foundations.Spectral.Gauge.RestrictionSums

@[expose] public section

open Finset

namespace AbcFoundations.Gauge

open ModOne

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kroneckerPi_const_intRestriction {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    IsIntegerRestriction (tensorProdFamily (X := fun _ : κ => X) fun _ => T) (pw (Fintype.card κ) T) :=
  IsIntegerRestriction.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem collect (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    IsIntegerRestriction (tensorProdFamily fun i => pw (n i) (kr (pw (a i) S) (pw (c i) T)))
      (kr (pw (∑ i, n i * a i) S) (pw (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine IsIntegerRestriction.trans (IsIntegerRestriction.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((kroneckerPi_const_intRestriction S).kr (kroneckerPi_const_intRestriction T))
  simp only [tensorProdFamily, pw, kr, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def count {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_count_mul {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, count ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [count]

theorem sum_count {j : ℕ} (ω : Fin j → ι) : ∑ i, count ω i = j := by
  simpa using sum_count_mul ω fun _ => 1

theorem exists_sort {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (count ω i) → X v, ∀ x,
      tensorProdFamily (X := fun _ => X) (fun l => B (ω l)) x = tensorProdFamily (fun i => pw (count ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [tensorProdFamily, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem tensorPow_ratRestriction_exp_l1 {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    IsBoundedDenomRestriction (Real.exp (l1 T * n)) (pw m T) (pw n T) := by
  refine (IsBoundedDenomRestriction.tensorPow_ratRestriction_of_le hT.1 hT.2 (abs_le_l1 T) h).mono ((pow_le_exp (l1_nonneg T) _).trans ?_)
  gcongr
  exacts [l1_nonneg T, Nat.sub_le _ _]

theorem SumRes.lanes {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), SumRes (K i * Real.exp (η * n)) (H ^ n) (pw n (B i)) (pw n (kr (pw (a i) S) (pw (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    SumRes ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (l1 S * α) * Real.exp (l1 T * β)))
      (tensorProdFamily (X := fun _ => X) fun l => B (ω l)) (kr (pw α S) (pw β T)) := by
  obtain ⟨g, hg⟩ := exists_sort ω B
  rw [← sum_count_mul] at hα hβ
  have key := (((SumRes.sumRestriction_kroneckerPi fun i => h i (count ω i)).trans_intRestriction (collect S T _ a c)).trans_boundedDenomRestriction
    ((tensorPow_ratRestriction_exp_l1 hS hα).kr (tensorPow_ratRestriction_exp_l1 hT hβ))).sub g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, sum_count] at key

end AbcFoundations.Gauge
