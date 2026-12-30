module

public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
import AbcConjecture.Foundations.Tiling.ModularFrames.Shift

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Framed (r : HeightedRankFunction E E) : Prop where
  shifts : r.Shifts
  convCol : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ ξ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • ξ', (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨ξ', β'⟩ a) m : ℝ) ^ θ
  convRow : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.one ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace Framed
variable {r : HeightedRankFunction E E} (h : Framed r) (ρ : LengthRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem flip : Framed r.flip where
  shifts := h.shifts.flip
  convCol b a m ξ ξ' β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.neg ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.neg (Tag.neg ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.convRow (Tag.neg ∘ a) (Tag.neg ∘ b) m.transpose ξ ξ' (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [TwoSided.flip_N, e]
    exact this
  convRow b a m ξ ξ' β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.neg ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.neg (Tag.neg ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.convCol (Tag.neg ∘ a) (Tag.neg ∘ b) m.transpose ξ ξ' (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [TwoSided.flip_N, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, TwoSided.one, TwoSided.flip_N, Matrix.transpose_one]
    simp only [TwoSided.one, Function.comp_def, Tag.neg, neg_zero]

theorem one_eq (ξ ζ : E) (c d : ℝ) : r.one ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.shifts.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.shifts.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [TwoSided.one, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem easyCol (ξ ξ' : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • ξ', (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨ξ', c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨ξ', c'⟩]
  have hN : r.ones b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.ones b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.ones b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.convCol b a (fun _ _ => 1) ξ ξ' c c' θ hθ
  rw [ModularFrames.ones_col ρ, ModularFrames.ones_col ρ, ← Real.rpow_add' (ModularFrames.ones_nonneg r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_high_low, ← ρ.rel_high_low, ModularFrames.high_elim] at hrel
  rw [← ModularFrames.high_pair]
  exact (ModularFrames.relLat ρ.M).le_of_rel_sup_le hrel ((ρ.rel_high_low _ _).trans_ne ENNReal.ofReal_ne_top)

theorem easyRow (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.ones (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.ones (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.ones (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.convRow b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [ModularFrames.ones_row ρ, ModularFrames.ones_row ρ, ← Real.rpow_add' (ModularFrames.ones_nonneg r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_high_low, ← ρ.rel_high_low, ModularFrames.low_elim] at hrel
  rw [← ModularFrames.low_pair]
  exact (ModularFrames.relLat ρ.M).dual.le_of_rel_sup_le (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.rel_high_low a b).trans_ne ENNReal.ofReal_ne_top)

private def realizationLatticeFrame : ModularFrames.LFrame E (ρ.Sub Unit) where
  __ := ModularFrames.relLat ρ.M
  U := ρ.U
  K := ρ.K
  monoU := ρ.monoU
  monoK := ρ.monoK
  pair ξ ζ c d := (ρ.rel_one _ _).trans (by rw [h.one_eq])
  easyCol ξ ξ' c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.easyCol ρ ξ ξ' c c' hθ b
  easyRow ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.easyRow ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := ModularFrames.rel_high_up h.shifts ρ c (fun _ : Unit => u) b
    simp only [LengthRealization.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    ModularFrames.rel_meet_eq (ModularFrames.pull_up h.shifts c) ρ (ρ.pull (ModularFrames.upHom E c) (ModularFrames.upHom E c)) u₀ u₁ u k b i hi

private def dualFrame : ModularFrames.LFrame E (ρ.Sub Unit)ᵒᵈ where
  __ := (ModularFrames.relLat ρ.M).dual
  U t := OrderDual.toDual (ρ.K t.neg)
  K t := OrderDual.toDual (ρ.U t.neg)
  monoU _ _ h := ρ.monoK ⟨h.1.symm, neg_le_neg h.2⟩
  monoK _ _ h := ρ.monoU ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_one _ _).trans (by rw [Tag.neg, Tag.neg, h.one_eq, norm_sub_rev]; congr 2; ring)
  easyCol ξ ξ' c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.easyRow ρ ξ ξ' (-c) (-c') hθ (Tag.neg ∘ b)).trans (ρ.monoK ⟨rfl, by simp only [Tag.neg]; linarith⟩)
  easyRow ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.easyCol ρ ζ ζ' (-d) (-d') hθ (Tag.neg ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := ModularFrames.rel_low_up h.shifts ρ (-c) (Tag.neg ∘ b) (fun _ : Unit => u.neg)
    simp only [LengthRealization.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← ModularFrames.neg_up] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := ModularFrames.rel_join_eq (ModularFrames.pull_up h.shifts (-c)) ρ (ρ.pull (ModularFrames.upHom E (-c)) (ModularFrames.upHom E (-c)))
      u₀.neg u₁.neg u.neg k.neg (Tag.neg ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, ModularFrames.neg_up]
    exact this

theorem hardCol (ξ ξ' : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨ξ', c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨ξ', c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • ξ', (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.realizationLatticeFrame ρ).hard ξ ξ' c c' hθ ⟨_, _, b, rfl⟩

theorem splitCol (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.realizationLatticeFrame ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem splitRow (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : ModularFrames.IsLow (h.dualFrame ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.neg ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.dualFrame ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end Framed
end AbcFoundations.Tiling
