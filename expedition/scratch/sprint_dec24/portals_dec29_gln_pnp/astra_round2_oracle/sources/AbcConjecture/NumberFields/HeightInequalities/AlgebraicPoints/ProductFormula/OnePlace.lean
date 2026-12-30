import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels
import AbcConjecture.NumberFields.HeightInequalities.Effective.ProductFormula.OnePlace

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.V.Rational (specialize Killable Family HasForm)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate.MasterOWithOf (killable_mono bounded_mono)
open Fintype (card)

namespace MasterWithOf

theorem systemPoint_mono (hL : ScaleLossLaws) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : SystemPoint den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (hJ : 0 ≤ J) : SystemPoint den num k' B' ρ J c z τ M where
  loss := ((hL F).2 B').2.2 B hB |>.trans h.loss
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  den_ne := h.den_ne
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJ)⟩

end MasterWithOf

open MasterWithOf in
theorem masterWithOf : MasterWithOf := by
  intro hL G G' hG killable bound stages γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have hdeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hdeg' : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, htk⟩ := killable n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', hEk, hk'⟩ := htk k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, hmain⟩ := stages γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (bounded_mono hden hgg) (fun l => bounded_mono (hnum l) hgg) hr'
  have hρ0 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have hGg : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have hk1 : k ≤ G^[0] g := by simp; omega
    have hκ1 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.add_le hn1 h0
    have ht2 : t ≤ G^[2] g := ht.trans (hG.1.apply_le hng)
    have hkt : k * t ≤ G^[3] g := hG.1.mul_le (hG.1.up hk1 (by norm_num)) ht2
    have hone : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have hkt1 : k * t + 1 ≤ G^[4] g := hG.1.add_le hkt hone
    have ha5 : a ≤ G^[5] g := hG.1.mul_le (hG.1.up hk1 (by norm_num)) hkt1
    have hsum1 : n + g + k ≤ G^[2] g := hG.1.add_le (hG.1.up hng (by norm_num)) (hG.1.up hk1 (by norm_num))
    have hsum2 : n + g + k + κ ≤ G^[3] g := hG.1.add_le hsum1 (hG.1.up hκ1 (by norm_num))
    have hsum3 : n + g + k + κ + a ≤ G^[6] g := hG.1.add_le (hG.1.up hsum2 (by norm_num)) ha5
    have hGs : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.apply_le hsum3
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.add_two_le g; omega) (by norm_num)
    have h2a : 2 * a ≤ G^[6] g := hG.1.mul_le htwo ha5
    have hg2a : g + 2 * a ≤ G^[7] g := hG.1.add_le (hG.1.up h0 (by norm_num)) h2a
    have hg7 : g' ≤ G^[8] g := hG.1.add_le hg2a hGs
    exact hG.le (hG.1.apply_le hg7) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hGg) hρ0.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm hfam => ?_⟩
  have hJ : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.loss)) hρ0.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (logHouse_nonneg₆ (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmain F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (systemPoint_mono hL hP (le_max_left _ _) hGg hJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hpM hden'
    exact killable_mono (hk' p (JetTheory.Kb p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdeg _ _) (fun l => hdeg' l _ _) hden' hτ
      (hfam p s (lt_of_le_of_lt (le_max_left _ _) hp) hpM)) (le_max_right _ _)

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
