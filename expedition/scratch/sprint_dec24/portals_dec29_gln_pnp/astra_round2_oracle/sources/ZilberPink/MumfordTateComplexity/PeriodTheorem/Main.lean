import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

namespace MumfordTateComplexity
open Matrix

private lemma omegaForm_intVecCast_eq_cast {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    om E (zv a) (zv b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [om, zv, dotProduct, mulVec, Matrix.map_apply]

private lemma dual_fr_two {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (fr 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← omegaForm_intVecCast_eq_cast]
  have h1 : fr 2 a = (1 / 2 : ℝ) • zv a := by
    ext i; simp [fr, zv]; ring
  have h2 : zv (2 • b') = (2 : ℝ) • zv b' := by
    ext i; simp [zv]
  rw [h1, h2]
  simp only [om, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem period_theorem_of_inputs : A1 → C2 → C3 → C4 → C5 → PeriodTheoremStatement := by
  intro hA1 hC2 hC3 hC4 hC5 ι _ _
  obtain ⟨c, hc⟩ := hC3 (Fintype.card ι)
  refine ⟨c, ?_⟩
  intro E J θ k _ η L N' ω W hθ hdom hN' hNL h2L hω hω0 hgal hW
  have hzv : zv ω ≠ 0 := by
    intro h
    apply hω0
    funext i
    simpa [zv] using congrFun h i
  have hs : 0 < nsq E J (zv ω) := hθ.pol.pos _ hzv
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (nsq E J (zv ω)) hdom.nonneg hs
  have hdep : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * Tr E (y i) θ x = 0 := by
    intro y hy
    exact hC4 ι E J _ (fun i => Tr E (y i) θ) L N' ω W hN' hNL
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.hol) hW
      (hC2 ι E J θ k η L N' M ω y hθ hdom hN' hNL hω hω0 hgal hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, hδ0, hδr, hδ⟩ :=
    hC5 ι E θ L W _ hθ.pol.skew ⟨fr 2 a, dual_fr_two E L h2L a, ha⟩ hdep
  refine ⟨δ, hδ0, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end MumfordTateComplexity
