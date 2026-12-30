import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorHighPart

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm.AlgebraAtPrime (lowSum)
open AbcNumberFields.BinaryForm.AlgebraAtPrime.HighPart (UnivIncrementVar relWeight cofWeight univRel univCof univInc relMon univInc_isobaric
  weight_eq_deg deg_relMon dLe_mono dLe_prod ev_dLe)

namespace HighPart

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)}
  {w : WittVector p (O K (depOne r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def special (r : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (w : WittVector p (O K (depOne r m))) :
    MvPolynomial (UnivIncrementVar m) K →ₐ[K] O K (depOne r m) :=
  aeval (Sum.elim (fun v => (relPointOne p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem truncate_special (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (special p K m r ρ w : MvPolynomial (UnivIncrementVar m) K →+* O K (depOne r m)) (univInc p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] : Pt p (Fin 2) (O K (depOne r m))) l) := by
  fin_cases l
  · simp [Pt.map, univInc]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * univRel p K m j₀ * univCof p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * relPointOne p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittJetsTheory.truncate_eq_iff.2 fun j hj => ?_
    · simp [special]
    · simp only [univRel, special, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [univCof, special, hj]

theorem ev_inc_eq (I : Mon (constDepth 2 (m + 1))) :
    ev K (constDepth 2 (m + 1)) (![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] : Pt p (Fin 2) (O K (depOne r m)))
        (monomial I 1) =
      special p K m r ρ w (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)) := by
  rw [map_ev, ev_congr (fun l => (truncate_special l).symm)]

theorem special_monomial (d : UnivIncrementVar m →₀ ℕ) :
    special p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [special, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [relMon]

theorem cof_mem_dLe {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m))
    (d : UnivIncrementVar m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weightedDegreeLE p (depOne r m) K 1 (Γ * ((Finsupp.weight (cofWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine dLe_mono (le_of_eq ?_)
    (dLe_prod Finset.univ _ _ fun j _ => dLe_pow (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [cofWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end special

section assembly
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)} {w : WittVector p (O K (depOne r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_relMon_mem {d : UnivIncrementVar m →₀ ℕ} (h1 : 1 ≤ deg p 1 (relMon d)) (hk : deg p 1 (relMon d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) ∈ relIdealOne p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem term_mem {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m)) (I : Mon (constDepth 2 (m + 1)))
    (h1 : 1 ≤ deg p 1 I) (hID : deg p 1 I ≤ D') (hD' : D' ≤ k) {Q : O K (depOne r m)}
    (hQ : Q ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * (D' - deg p 1 I))) :
    Q * ev K (constDepth 2 (m + 1))
        (![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] : Pt p (Fin 2) (O K (depOne r m))) (monomial I 1) ∈
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 ((Λ + Γ) * D') := by
  have hrel := univInc_isobaric (K := K) (w := relWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hcof := univInc_isobaric (K := K) (w := cofWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [ev_inc_eq, (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (constDepth 2 (m + 1)) (univInc p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdeg : deg p 1 (relMon d) = deg p 1 I := by rw [deg_relMon, weight_eq_deg hrel I hd]
  have hcof' := cof_mem_dLe hw d
  rw [weight_eq_deg hcof I hd] at hcof'
  rw [hm, map_smul, special_monomial, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (relPointOne p K r m ρ) (monomial (relMon d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ev_relMon_mem (hdeg ▸ h1) (hdeg ▸ hID.trans hD'))
    (dLe_mono ?_ (dLe_mul hcof' hQ)))
  nlinarith [deg_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end assembly

end HighPart

open HighPart in
theorem highPart : HighPart := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [taylor x _ P (subset_refl _), lowSum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => deg p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ deg p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : deg p 1 I ≤ D'
  · exact term_mem hΛ hΓ hw I h1 hID hD'
      (ev_dLe (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (D_dLe I hP))
  · have hzero : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : deg p 1 a ≤ D' - deg p 1 I := D_dLe I hP ha
      rw [not_le] at hID
      linarith [deg_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzero, map_zero, zero_mul]
    exact zero_mem _

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
