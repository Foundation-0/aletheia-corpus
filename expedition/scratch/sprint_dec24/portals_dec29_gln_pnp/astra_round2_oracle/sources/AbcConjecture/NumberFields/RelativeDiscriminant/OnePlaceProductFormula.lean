import AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.OnePlace

noncomputable section
namespace AbcNumberFields.Relative
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.Rational (specialize Killable Family HasForm)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded)
open Fintype (card)

namespace MasterPowerOf

theorem add_two_pow_four_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem four_mul_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := add_two_pow_four_le_of_fair hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem mul_mul_add_one_le {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end MasterPowerOf

open MasterPowerOf AbcNumberFields.V.EffectiveHeightInequalities.Gate.MasterOWithOf in
theorem masterPowerOf : MasterPowerOf := by
  intro hL a G G' hstep killable bound stages γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := hstep.1
  have hmono := hG.1
  have hdeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hdeg' : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := killable n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', hEk, hk'⟩ := hkill k κ A
  set gs : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ gs := by omega
  obtain ⟨ρ, hρ, hmain⟩ := stages γ α β σ den num e u n (max k k') A A κ E gs Q r hσ hn hsize
    (bounded_mono hden (by omega)) (fun l => bounded_mono (hnum l) (by omega)) hr
  have h1 := four_mul_le_of_polyDominating hG g
  have h2 := four_mul_le_of_polyDominating hG (G g)
  have h3 := four_mul_le_of_polyDominating hG (G (G g))
  have h4 := four_mul_le_of_polyDominating hG (G (G (G g)))
  have h5 := four_mul_le_of_polyDominating hG (G (G (G (G g))))
  have h6 := four_mul_le_of_polyDominating hG (G (G (G (G (G g)))))
  have h7 := four_mul_le_of_polyDominating hG (G (G (G (G (G (G g))))))
  have h8 := four_mul_le_of_polyDominating hG (G (G (G (G (G (G (G g)))))))
  have h9 := four_mul_le_of_polyDominating hG (G (G (G (G (G (G (G (G g))))))))
  have ht2 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hA3 : A ≤ G (G (G g)) := (mul_mul_add_one_le (by omega) ht2).trans (add_two_pow_four_le_of_fair hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hEk5 : E + k' ≤ G (G (G (G (G g)))) := hEk.trans (hmono hsum)
  have hgs6 : gs ≤ G (G (G (G (G (G g))))) := by omega
  have hG7 : G gs ≤ G' g := by
    refine (hmono hgs6).trans (le_trans ?_ (hstep.2 g))
    have e9 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [e9]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G gs := by positivity
  have hρ0 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG7) hρ0.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hfam
  have hJ : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.loss)) hρ0.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (UniformInequality.logHouse_nonneg₆ (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmain F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (DegreeFree.Vojta.VojtaExplicitBounds.MasterWithOf.systemPoint_mono hL hP (le_max_left _ _) hG7 hJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hpM hden'
    exact killable_mono (hk' p (JetTheory.Kb p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdeg _ _) (fun l => hdeg' l _ _) hden' hτ
      (hfam p s (lt_of_le_of_lt (le_max_left _ _) hp) hpM)) (le_max_right _ _)

end AbcNumberFields.Relative
