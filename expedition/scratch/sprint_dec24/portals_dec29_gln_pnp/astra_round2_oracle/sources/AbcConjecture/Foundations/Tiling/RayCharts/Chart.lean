module

public import AbcConjecture.Foundations.Tiling.GaussianLevels
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion
import AbcConjecture.Foundations.Tiling.Realization
import AbcConjecture.Foundations.Tiling.ModularFrames.Shift
import AbcConjecture.Foundations.Tiling.GaussianLevels.Level

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.RayCharts

variable {C R J : Type}

def onRays (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem onRays_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : onRays p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem low_unit [Preorder C] [Preorder R] {r : TwoSided C R} (ρ : LengthRealization r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [LengthRealization.low]

theorem cut_pull {r : HeightedRankFunction C R} (ρ : LengthRealization r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (onRays pc) (onRays pr)).cut ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.cut ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have members : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have glb := ρ.isGLB_cut ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [members] at glb
  exact (LengthRealization.isGLB_cut _ _ _ _ _).unique glb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def frameRay (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure Chart (r : HeightedRankFunction C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : HeightedRankFunction E E) (ξ : J → E) :
    Prop where
  framed : Framed r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (onRays pr ∘ b) (onRays pc ∘ a) m =
      r'.N (onRays (frameRay ξ) ∘ b) (onRays (frameRay ξ) ∘ a) m

variable {r : HeightedRankFunction C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : HeightedRankFunction E E} {ξ : J → E}

def Same (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : LengthRealization r) (ρ' : LengthRealization r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  LengthRealization.RealizationWordCorrespondence (ρ.pull (onRays pc) (onRays pr)) (ρ'.pull (onRays (frameRay ξ)) (onRays (frameRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace Chart
variable (h : Chart r pc pr c₀ r₀ r' ξ)
include h

theorem one_eq (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.one ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.framed.one_eq _ _ c d)

theorem twoCol (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      twoVal ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (onRays _), onRays_apply, frameRay, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.framed.twoCol _ β β')

theorem twoRow (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      twoVal ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (onRays _), onRays_apply, frameRay, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.framed.twoRow _ β β')

variable (j₀ : J) (ρ : LengthRealization r) (ρ' : LengthRealization r')

theorem rel_eq {j₀ : J} {ρ : LengthRealization r} {ρ' : LengthRealization r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : Same pc pr ξ j₀ ρ ρ' A A') (hB : Same pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := LengthRealization.RealizationWordCorrespondence.rel_eq (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem same_word {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    Same pc pr ξ j₀ ρ ρ' (ρ.high (onRays pc ∘ a) ⊓ ρ.low (onRays pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (onRays (frameRay ξ) ∘ a) ⊓ ρ'.low (onRays (frameRay ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := ModularFrames.corr_high_inf_low_sup_low (ρ.pull (onRays pc) (onRays pr)) (ρ'.pull (onRays (frameRay ξ)) (onRays (frameRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low_unit, low_unit] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem same_K : Same pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [LengthRealization.high] using h.same_word j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem same_U (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    Same pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [LengthRealization.high, LengthRealization.low, onRays_apply, frameRay] using
    h.same_word j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem same_rowStep (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    Same pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [LengthRealization.high, LengthRealization.low, onRays_apply, frameRay, h.hc] using
    h.same_word j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem same_cut (j : J) (c b : ℝ) :
    Same pc pr ξ j₀ ρ ρ' (ρ.cut ⟨r₀, 0⟩ (pc j) c b) (ρ'.part (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (onRays pc) (onRays pr)).realizationWordCorrespondence_cut (ρ'.pull (onRays (frameRay ξ)) (onRays (frameRay ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : frameRay ξ j = ray 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [cut_pull, cut_pull, h.hr, e, frameRay, zero_smul] at cut

theorem same_sup {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, Same pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    Same pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.same_K j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact LengthRealization.RealizationWordCorrespondence.sup (hA b) ih

theorem rel_cut (j : J) (c b : ℝ) : ρ.M.rel (ρ.cut ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianTail ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.exists_windowRealization
  rw [h.rel_eq (h.same_cut j ρ ρ' j c b) (h.same_K j ρ ρ'), h.framed.rel_part_height, h.framed.rel_part,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem rel_cut_inf (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.cut ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.cut ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (normalCorner p q s a b) := by
  obtain ⟨ρ'⟩ := r'.exists_windowRealization
  exact (h.rel_eq (LengthRealization.RealizationWordCorrespondence.inf (h.same_cut j ρ ρ' j 0 a) (h.same_cut j ρ ρ' j' 0 b)) (h.same_K j ρ ρ')).trans
    (h.framed.rel_part_inf ρ' _ _ hp hq hs a b)

theorem cut_span (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.cut ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.exists_windowRealization
  obtain ⟨B, hB⟩ := h.framed.part_span ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.rel_mono_left (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.rel_eq (h.same_U j ρ ρ' j hy.le c) (h.same_sup j ρ ρ' _ fun b => h.same_cut j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (GaussianLevels.rel_sup_le_add _ _ _).trans ?_
  rw [ρ'.M.rel_of_le le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← GaussianLevels.part_smul ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem near_cut (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.Near atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.cut ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.exists_windowRealization
  have near := PreLen.Near.sup_le (h.framed.part_near ρ' (ξ j) c hb)
    (.of_le (.of_forall fun _ => GaussianLevels.K_le_part ρ' (ξ j) b ⟨0, c⟩))
  refine near.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.rel_eq (h.same_rowStep j ρ ρ' j hy c _) (h.same_cut j ρ ρ' j c b)).symm

end Chart
end AbcFoundations.Tiling.RayCharts
