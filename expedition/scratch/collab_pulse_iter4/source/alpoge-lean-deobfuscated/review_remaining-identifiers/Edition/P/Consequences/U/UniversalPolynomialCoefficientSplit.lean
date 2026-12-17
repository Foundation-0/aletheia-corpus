/- Reading edition
Rewrites a polynomial family using universal integer polynomials with coefficient
indeterminates, proving exact evaluation recovery, polynomial size bounds, coefficient
count bounds, and preservation of total logarithmic coefficient height.
-/

module
public import P.Consequences.C.CoefficientHeightAndCosetAlternative
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SpecializationStatement
open NumberField Height MvPolynomial ArithmeticCore.V.Vojta

variable {k : Type} [Field k] {r : ℕ} {κ : Type} [Fintype κ]

abbrev CoeffIndex (π : κ → MvPolynomial (Fin (r + 1)) k) : Type := Σ i, (π i).support

def coeffVal (π : κ → MvPolynomial (Fin (r + 1)) k) (j : CoeffIndex π) : k := (π j.1).coeff j.2

def universalPoly (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) : MvPolynomial (CoeffIndex π ⊕ Fin (r + 1)) ℤ :=
  ∑ α : (π i).support, X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) 1)

open scoped Classical in
private def expBox (n e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

private theorem card_expBox_le (n e : ℕ) : (expBox n e).card ≤ (e + 1) ^ (n + 1) := by
  classical
  unfold expBox
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

private theorem support_card_le_pow_of_total_degree_le3 {p : MvPolynomial (Fin (r + 1)) k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ (r + 1) := by
  classical
  have hsub : p.support ⊆ expBox r d := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun l => ?_, by simp⟩
    have h := ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hp
    rw [Finset.mem_range]
    omega
  exact (Finset.card_le_card hsub).trans (card_expBox_le r d)

theorem aeval_universalPoly (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) (L : Type) [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval (Sum.elim (fun j => algebraMap k L (coeffVal π j)) x) (universalPoly π i) = aeval x (π i) := by
  classical
  unfold universalPoly
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one,
    one_mul, coeffVal]
  conv_rhs => rw [(π i).as_sum]
  rw [map_sum]
  simp only [aeval_monomial]
  exact Finset.sum_coe_sort (π i).support
    (fun α => algebraMap k L ((π i).coeff α) * α.prod fun n e => x n ^ e)

theorem bounded_universalPoly (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d)
    (i : κ) : Bounded2 ((d + 2) ^ (r + 2)) (universalPoly π i) := by
  classical
  have hSupportBound : ∀ α ∈ (Finset.univ : Finset (π i).support), Bounded2 (1 + d)
      (X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) :
        MvPolynomial (CoeffIndex π ⊕ Fin (r + 1)) ℤ) := by
    intro α _
    have hm : Bounded2 d (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]
        exact (le_totalDegree α.2).trans (hd i)
      · rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        simpa using Nat.one_le_two_pow
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := polynomial_bound_properties2 (CoeffIndex π ⊕ Fin (r + 1)) (CoeffIndex π ⊕ Fin (r + 1))
      1 d (X (Sum.inl ⟨i, α⟩)) (rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)))
    obtain ⟨-, -, -, -, -, -, -, -, -, hDegBound, -⟩ := polynomial_bound_properties2 (Fin (r + 1)) (CoeffIndex π ⊕ Fin (r + 1)) d d
      (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) 0
    exact hmul (hX _) (hDegBound hm Sum.inr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := polynomial_bound_properties2 (CoeffIndex π ⊕ Fin (r + 1)) (π i).support
    (1 + d) 0 0 0
  have h := (hsum Finset.univ _ hSupportBound).1
  rw [Finset.card_univ, Fintype.card_coe] at h
  have hle : 1 + d + (π i).support.card ≤ (d + 2) ^ (r + 2) := by
    have hc := support_card_le_pow_of_total_degree_le3 (hd i)
    have hA : (d + 1) ^ (r + 1) ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hA1 : 1 ≤ (d + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  exact ⟨h.1.trans hle, h.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

theorem card_coeffIndex_le (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d) :
    Fintype.card (CoeffIndex π) ≤ Fintype.card κ * (d + 1) ^ (r + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (π i).support ≤ ∑ _i : κ, (d + 1) ^ (r + 1) :=
        Finset.sum_le_sum fun i _ => by rw [Fintype.card_coe]; exact support_card_le_pow_of_total_degree_le3 (hd i)
    _ = Fintype.card κ * (d + 1) ^ (r + 1) := by simp

theorem sum_logHeight_coeffVal [NumberField k] (π : κ → MvPolynomial (Fin (r + 1)) k) :
    ∑ j, logHeight₁ (coeffVal π j) = ∑ i, coeffHeight2 (π i) := by
  unfold coeffVal coeffHeight2
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (π i).support (fun α => logHeight₁ ((π i).coeff α))

end ArithmeticResults.LogCotangent2.SpecializationStatement
