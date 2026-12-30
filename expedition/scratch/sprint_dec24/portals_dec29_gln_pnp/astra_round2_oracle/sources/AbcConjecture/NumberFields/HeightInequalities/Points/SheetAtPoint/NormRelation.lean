import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.NormsAndSpanning

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

variable {F : Type} [Field F] {γ : Type} [Fintype γ] {s : ℕ}

private def absSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem absSum_eq_of_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    absSum P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem absSum_add {σ : Type} (P Q : MvPolynomial σ ℤ) : absSum (P + Q) ≤ absSum P + absSum Q := by
  classical
  rw [absSum_eq_of_subset (P + Q) support_add, absSum_eq_of_subset P Finset.subset_union_left,
    absSum_eq_of_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem absSum_sum {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    absSum (∑ i ∈ S, P i) ≤ ∑ i ∈ S, absSum (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [absSum]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (absSum_add _ _).trans (Nat.add_le_add_left ih _)

private theorem absSum_monomial {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : absSum (monomial n a) ≤ a.natAbs := by
  classical
  rw [absSum_eq_of_subset _ support_monomial_subset]
  simp

private def paramPart (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def coordPart (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem paramPart_degree_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((paramPart m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [paramPart]

private theorem coordPart_degree_le (m : γ ⊕ Fin s →₀ ℕ) :
    ((coordPart m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [coordPart]

private def specialise (c : γ → F) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem evalAt_eq_aeval {A : Type} [CommRing A] [Algebra F A] (c : γ → F) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : evalAt (algebraMap F A ∘ c) x p = aeval x (specialise c p) := by
  have h : evalAt (algebraMap F A ∘ c) x = (aeval x).toRingHom.comp (specialise c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evalAt, specialise]
    · rintro (k | i) <;> simp [evalAt, specialise]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem evalAt_eq_eval (c : γ → F) (t : Fin s → F) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt c t p = eval t (specialise c p) := by
  simpa [coe_aeval_eq_eval] using evalAt_eq_aeval c t p

private theorem specialise_monomial (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    specialise c (monomial m a) = monomial (coordPart m) (aeval c (monomial (paramPart m) a)) := by
  rw [specialise, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [paramPart, coordPart, map_prod, map_pow, mul_assoc]

private theorem specialise_eq_sum (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    specialise c q = ∑ m ∈ q.support, monomial (coordPart m) (aeval c (monomial (paramPart m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [specialise_monomial]

open Classical in
private def coeffPoly (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if coordPart m = α then monomial (paramPart m) (q.coeff m) else 0

private theorem coeff_specialise (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (specialise c q).coeff α = aeval c (coeffPoly q α) := by
  classical
  rw [specialise_eq_sum, coeffPoly, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem totalDegree_specialise_le (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (specialise c q).totalDegree ≤ q.totalDegree := by
  rw [specialise_eq_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((coordPart_degree_le m).trans (le_totalDegree hm))

private theorem bounded_coeffPoly {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded e q) (α : Fin s →₀ ℕ) :
    Bounded e (coeffPoly q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((paramPart_degree_le m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (absSum_sum _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact absSum_monomial _ _
    · simp [absSum]

omit [Fintype γ] in
private theorem evalRoot_eq_zero_of_coeff {c : γ → F} {t : Fin s → F} (ϑ : F)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, evalAt c t (p.coeff k) = 0) : evalRoot c t ϑ p = 0 := by
  simp [evalRoot, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem evalAt_eq_zero_of_generic {K : Type} [Field K] [Algebra F K] {c : γ → F} {T : Fin s → K}
    (hT : AlgebraicIndependent F T) (t : Fin s → F) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : evalAt (algebraMap F K ∘ c) T p = 0) : evalAt c t p = 0 := by
  rw [evalAt_eq_aeval] at hp
  rw [evalAt_eq_eval, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem mul_one_add_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem normRelationOf : NormRelationOf := by
  intro _ a G hG hinv hquot F γ _ _ _ s g W f c H K _ _ T Θ t ϑ hγ hWm hW hf hH hc hT hWΘ hmin hfΘ hWϑ
  obtain ⟨q, b', hq, -, hq0, hqb⟩ := hinv g K γ (Fin s) (algebraMap F K ∘ c) T Θ W f hWm hW hf hWΘ hmin hfΘ
  by_cases hfϑ : evalRoot c t ϑ f = 0
  swap
  · exact Or.inr hfϑ
  left
  set R := Polynomial.C q - b' * f with hR
  have hmod := Polynomial.modByMonic_add_div R W
  have hRΘ : evalRoot (algebraMap F K ∘ c) T Θ R = 0 := by
    simp only [evalRoot, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have hmodΘ : evalRoot (algebraMap F K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← hmod] at hRΘ
    simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hRΘ hWΘ ⊢
    rwa [hWΘ, zero_mul, add_zero] at hRΘ
  have hcoef := hmin (R %ₘ W) (Polynomial.degree_modByMonic_lt R hWm) hmodΘ
  have hmodϑ : evalRoot c t ϑ (R %ₘ W) = 0 :=
    evalRoot_eq_zero_of_coeff ϑ fun k => evalAt_eq_zero_of_generic hT t (hcoef k)
  have hqt : evalAt c t q = 0 := by
    have hRϑ : evalRoot c t ϑ R = 0 := by
      rw [← hmod]
      simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hmodϑ hWϑ ⊢
      rw [hmodϑ, hWϑ, zero_mul, add_zero]
    simp only [evalRoot, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hRϑ hfϑ
    rwa [hfϑ, mul_zero, sub_zero] at hRϑ
  have hself : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (mul_one_add_le_of_fair hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((hself g).trans (hself (G g))) 1)) (mul_one_add_le_of_fair hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have hBR : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨specialise c q, fun h0 => hq0 ?_, ?_, fun α => ?_, ?_⟩
  · rw [evalAt_eq_aeval, h0, map_zero]
  · exact (totalDegree_specialise_le c q).trans (hq.1.trans ((hself _).trans (hself _)))
  · have hQ : QuotOfSize (G g) c (aeval c (coeffPoly q α)) :=
      ⟨coeffPoly q α, 1, bounded_coeffPoly hq α, by simp [Bounded, Nat.one_le_two_pow], by simp, by simp⟩
    rw [coeff_specialise]
    refine (hquot (G g) F γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right hBR (by linarith)
  · rw [← evalAt_eq_eval]
    exact hqt

end AbcNumberFields.Extra.Points.ComponentAtPointOf
