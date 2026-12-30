module

public import AbcConjecture.Foundations.JetTheory.Jets
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers
import AbcConjecture.Foundations.JetTheory.Lifts.Induction
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

private theorem isRat_lift_mono {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in adm,
    s.er a ≤ s.er a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_error_pos_antitone, ev_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem SmallLifts.mono {j a a' c c' : ℕ} (h : SmallLifts d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : SmallLifts d n C₀ j a' c' := by
  filter_upwards [h, isRat_lift_mono ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem Three.mono {j a c c' : ℕ} (h : Three d n C₀ j a c) (hc : c ≤ c') : Three d n C₀ j a c' := by
  filter_upwards [h, isRat_lift_mono (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem SizedLifts.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SizedLifts d n C₀ C₁ j a c) (hc : c ≤ c') : SizedLifts d n C₀ C₁ j a c' := by
  filter_upwards [h, isRat_lift_mono (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem smallLifts_all (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, SmallLifts d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, smallLifts_zero hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := g_five hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := g_four hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := g_three hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := g_two hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨c₅, k₅⟩ := h₅ c₄
    exact ⟨c₅, k₅ (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem sizedLifts_all (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, SizedLifts d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, sizedLifts_zero hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := g_T hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := smallLifts_all hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem sizedLifts_unif (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in adm, ∀ j : Fin n,
    ∀ (𝒮 : Fam A n C₀ s) (z : ℝ), 10 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J →
      AtSize d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.er 5) (s.slope * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => sizedLifts_all hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end AbcFoundations.JetTheory
