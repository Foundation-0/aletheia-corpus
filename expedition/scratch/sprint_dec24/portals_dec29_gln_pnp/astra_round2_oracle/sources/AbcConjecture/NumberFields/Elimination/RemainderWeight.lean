import AbcConjecture.NumberFields.Elimination.Algebra

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma exists_add_of_mem_support_coeff_mul {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma totalWeightLe_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : TotalWeightLe w u F y) (hF' : TotalWeightLe w u F' y) : TotalWeightLe w u (F + F') y := by
  classical
  intro β i m hm
  have hadd : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [hadd] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma totalWeightLe_neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : TotalWeightLe w u F y) : TotalWeightLe w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma totalWeightLe_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    TotalWeightLe w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def HasRemainder (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ TotalWeightLe w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma hasRemainder_zero : HasRemainder w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma HasRemainder.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasRemainder w u a G y F) (hF' : HasRemainder w u a G y F') : HasRemainder w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hFR, hRy⟩ := hF
  obtain ⟨R', hR', hFR', hRy'⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, totalWeightLe_add hRy hRy'⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem hFR hFR'

private lemma HasRemainder.neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasRemainder w u a G y F) : HasRemainder w u a G y (-F) := by
  obtain ⟨R, hR, hFR, hRy⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, totalWeightLe_neg hRy⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem hFR

private lemma HasRemainder.of_sub_mem {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : HasRemainder w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : HasRemainder w u a G y F := by
  obtain ⟨R, hR, hFR, hRy⟩ := hF'
  refine ⟨R, hR, ?_, hRy⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hFR

private lemma hasRemainder_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, HasRemainder w u a G y (F i)) : HasRemainder w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => HasRemainder.add) hasRemainder_zero hF

private lemma hasRemainder_monomial {g : ℕ} (hG : MonicSystem u a g G) (hGg : ∀ v, TotalWeightLe w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → HasRemainder w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c hβn hc
  by_cases hbox : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, totalWeightLe_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hbox
  push Not at hbox
  obtain ⟨v, hv⟩ := hbox
  obtain ⟨hav, hlow⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv)).symm
  have hwβ : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : HasRemainder w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine hasRemainder_sum _ _ fun γ hγ => ?_
    have hγg := hlow γ hγ
    have hne : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at hγg
      exact lt_irrefl _ hγg
    have hHγ : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, hne]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← hβn, map_add, hwβ]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := exists_add_of_mem_support_coeff_mul hm
    have h₁ := hc j m₁ hm₁
    have h₂ := hGg v γ k m₂ (hHγ ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.neg.of_sub_mem ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem remainderWeight : RemainderWeight := by
  intro σ φ K _ _ w u a g y G F hG hGg hF
  classical
  rw [as_sum F]
  exact hasRemainder_sum _ _ fun β _ => hasRemainder_monomial hG hGg _ β _ rfl fun i m hm => hF β i m hm

end AbcNumberFields.Elimination
