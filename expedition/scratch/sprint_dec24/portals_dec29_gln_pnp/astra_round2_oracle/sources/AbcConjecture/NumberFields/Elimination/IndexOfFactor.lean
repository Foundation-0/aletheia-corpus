import AbcConjecture.NumberFields.Elimination.Statement

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def taylorMod (q : Ideal (O K (constDepth r n))) :
    O K (constDepth r n) →+* MvPolynomial (Var (constDepth r n)) (O K (constDepth r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (cop p (constDepth r n) K).toRingHom

private theorem mem_support_taylorMod (q : Ideal (O K (constDepth r n))) (F : O K (constDepth r n)) (I : Mon (constDepth r n)) :
    I ∈ (taylorMod p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def HasLowDeriv (q : Ideal (O K (constDepth r n))) (F : O K (constDepth r n)) : Prop :=
  ∃ I ∈ (taylorMod p K q F).support, ∃ a ∈ F.support, deg p 1 I ≤ deg p 1 a / p

theorem indexOfFactorOf : IndexOfFactorOf := by
  intro ext p _ K _ r n q R θ hq hR hdeg hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : Var (constDepth r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * dv p v
  have hw : ∀ a : Mon (constDepth r n), deg p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : O K (constDepth r n), x ≠ 0 → x ∣ R → HasLowDeriv p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hCq : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_support_taylorMod q _ 0).2 ?_, 0, ?_, by simp [deg]⟩
      · have hcop : cop p (constDepth r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (cop p (constDepth r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hfa hdiv
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hdiv)
      obtain ⟨a₁, ha₁, hbad⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdiv)
      unfold IndexGt at hbad
      push Not at hbad
      obtain ⟨I₁, hle₁, hI₁⟩ := hbad
      rw [← mem_support_taylorMod] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hc'le⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : deg p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hdeg) ha
  have hθ : deg p 1 I ≤ θ := by
    calc deg p 1 I ≤ deg p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_support_taylorMod q R I).1 hI (hind I hθ)

end AbcNumberFields.Elimination
