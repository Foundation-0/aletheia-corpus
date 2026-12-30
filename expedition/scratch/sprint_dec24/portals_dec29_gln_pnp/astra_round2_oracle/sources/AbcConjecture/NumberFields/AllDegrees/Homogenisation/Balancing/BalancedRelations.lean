import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.HypothesesStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations MvPolynomial NumberField UniformInequality

namespace Slow

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg₃ (x : 𝓞 F) : 0 ≤ lh x :=
  Real.log_nonneg (le_max_left _ _)

theorem logHouse_zero_eq_zero₂ : lh (0 : 𝓞 F) = 0 := by
  simp [lh, house]

theorem logHouse_neg_one : lh (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [lh, h]

theorem coeff_rename_cases {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem slowOver_rename {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hJ : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : SlowOver k Q J P) :
    SlowOver (balancedDegreeBound k) Q' (2 * J) (rename (Sum.inl : ι → BalancedLetter ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold balancedDegreeBound
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * lh x ≤ J → (Q' : ℝ) * lh x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * lh x ≤ Q * lh x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (logHouse_nonneg₃ x)
      linarith
    rcases coeff_rename_cases Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, logHouse_zero_eq_zero₂]; linarith

theorem coeff_balance_cases {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have hXX : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, hXX, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end Slow

open Slow in
theorem balanceSlow : BalanceSlow := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hJ hρ hm i
  rcases i with i | j
  · refine ⟨slowOver_rename hk hQ hJ (ρ i) (hρ i).1, ?_⟩
    simp only [balancedRelation, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [balancedRelation, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold balancedDegreeBound; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold balancedDegreeBound; nlinarith
    · simp only [balancedRelation, Sum.elim_inr]
      rcases coeff_balance_cases (m j) (x := (Sum.inl (u j) : BalancedLetter ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, logHouse_neg_one]; linarith
      · rw [h, logHouse_zero_eq_zero₂]; linarith
    · simp [balancedRelation, balancedLetterPoint, (hm j).1]

end AbcNumberFields.DegreeFree.Homog.Balance
