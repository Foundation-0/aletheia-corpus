module
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.RationalFunctions
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open Fintype (card)

namespace MasterOWithOf

theorem dLe_one_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weightedDegreeLE p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightedDegreeLE p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_dLe.2 fun b hb => (mem_dLe.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem null₀_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (O K fun _ : ι => n)) (h : k ≤ k') : null₀ p K n k r ≤ null₀ p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (dLe_one_mono h))

theorem killable_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : Killable p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    Killable p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hHh, hH⟩ := h
  refine ⟨𝒳, h1.trans (dLe_one_mono hk), h2, fun Q hQ => ?_, H, hH0, hHh,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (null₀_mono _ hk) _) (dLe_one_mono hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, dLe_one_mono hk hB, SetLike.le_def.1 (mul_le_mul' (null₀_mono _ hk) (dLe_one_mono hk)) hB'⟩

theorem integralPoint_mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : IntegralPoint den num k ρ J c z τ M) (hk : k ≤ k') (hJ : 0 ≤ J) :
    IntegralPoint den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  den_ne := h.den_ne
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJ)⟩

theorem bounded_mono {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem logHouse_integer_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ lh x :=
  Real.log_nonneg (le_max_left _ _)

theorem one_le_one_add_log_discr (F : Type) [Field F] [NumberField F] : 1 ≤ lD F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold lD
  linarith

end MasterOWithOf

open MasterOWithOf in
theorem masterOWithOf : MasterOWithOf := by
  intro G G' hG killable bound stages γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have hdeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hdeg' : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, htk⟩ := killable n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hEk, hk'⟩ := htk k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, hmain⟩ := stages γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (bounded_mono hden hgg) (fun l => bounded_mono (hnum l) hgg) hr'
  have hρ0 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have hGg : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have hk1 : k ≤ G^[0] g := by simp; omega
    have hd1 : d ≤ G^[0] g := by simp; omega
    have hκ1 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.add_le hn1 h0
    have ht2 : t ≤ G^[2] g := ht.trans (hG.1.apply_le hng)
    have hdk : d * k ≤ G^[1] g := hG.1.mul_le hd1 hk1
    have hdkt : d * k * t ≤ G^[3] g := hG.1.mul_le (hG.1.up hdk (by norm_num)) ht2
    have hone : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have hdkt1 : d * k * t + 1 ≤ G^[4] g := hG.1.add_le hdkt hone
    have ha5 : a ≤ G^[5] g := hG.1.mul_le (hG.1.up hk1 (by norm_num)) hdkt1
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
    fun F _ _ hd J γ' c z τ M hP hγ hnorm hfam => ?_⟩
  have hJ : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_one_add_log_discr F).trans hP.discr)) hρ0.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (logHouse_integer_nonneg (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmain F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (integralPoint_mono hP (le_max_left _ _) hJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hpM s hden'
    exact killable_mono (hk' p (JetTheory.Kb p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdeg _ _) (fun l => hdeg' l _ _) hden' hτ
      (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hpM s)) (le_max_right _ _)

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
