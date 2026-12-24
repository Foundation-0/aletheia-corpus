/- Reading edition
Studies rank realizations agreeing with Euclidean Gaussian models along rays, proving
comparable subobjects have equal relations and computing cut-out relations through
Gaussian tail probabilities and exponential formulas.
-/

module

public import P.Auxiliary.G.GaussianTensorRankFormulasPart2
public import P.Auxiliary.A.AsymptoticRelationalDefect
import P.Auxiliary.O.OrderedRankRealizationExistsPart2
import P.Auxiliary.R.RankRealizationRelativeMeasure
import P.Auxiliary.C.CoordinateTailFiltrationGaussian
import P.Auxiliary.C.CutOutWeightInfimum

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianRayModels

variable {C R J : Type}

def taggedPathMap (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem tagged_path_map_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    taggedPathMap p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem cut_out_in_weight_pull_path {r : TaggedMatrixRank C R} (ρ : RankRealization r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (taggedPathMap pc) (taggedPathMap pr)).cut2 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.cut2 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).isGLB_ray_cut _ _ c b).unique ?_
  convert ρ.isGLB_ray_cut ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A => exists_congr fun y =>
    and_congr_right fun hy => ?_))
  simp [RankRealization.pull, tagged_path_map_apply, Real.coe_toNNReal y hy]
  exact Iff.rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linearRay (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure GaussianRayAgreement (r : TaggedMatrixRank C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : TaggedMatrixRank E E)
    (ξ : J → E) :
    Prop where
  limitData3 : IsGaussianRank r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (taggedPathMap pr ∘ b) (taggedPathMap pc ∘ a) m =
      r'.N (taggedPathMap (linearRay ξ) ∘ b) (taggedPathMap (linearRay ξ) ∘ a) m

variable {r : TaggedMatrixRank C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : TaggedMatrixRank E E} {ξ : J → E}

def MutuallyComparable (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : RankRealization r) (ρ' : RankRealization r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  RankRealization.CorrespondingSubmodules (ρ.pull (taggedPathMap pc) (taggedPathMap pr)) (ρ'.pull (taggedPathMap (linearRay ξ)) (taggedPathMap (linearRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace GaussianRayAgreement
variable (h : GaussianRayAgreement r pc pr c₀ r₀ r' ξ)
include h

theorem one_eq_exp (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.one2 ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.limitData3.one_eq_exp (y • ξ j) (y' • ξ j') c d)

theorem pairEval_col (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMax ‖y • ξ j‖ β β' := by
  have e := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, tagged_path_map_apply, linearRay, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.limitData3.pairEval_col (y • ξ j) β β')

theorem pairEval_row (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMax ‖y • ξ j‖ β β' := by
  have e := h.agree (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, tagged_path_map_apply, linearRay, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.limitData3.pairEval_row (y • ξ j) β β')

variable (j₀ : J) (ρ : RankRealization r) (ρ' : RankRealization r')

theorem rel_eq_of_mem_graphClosure {j₀ : J} {ρ : RankRealization r} {ρ' : RankRealization r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : MutuallyComparable pc pr ξ j₀ ρ ρ' A A') (hB : MutuallyComparable pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [RankRealization.pull] using (RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1)
    (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem corresponding_high_inf_low_sup_base {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.high (taggedPathMap pc ∘ a) ⊓ ρ.low (taggedPathMap pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (taggedPathMap (linearRay ξ) ∘ a) ⊓ ρ'.low (taggedPathMap (linearRay ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  rw [show ρ.K ⟨r₀, 0⟩ = (ρ.pull (taggedPathMap pc) (taggedPathMap pr)).low fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [NormRealization.low_unit_eq2, RankRealization.pull, tagged_path_map_apply, h.hr],
    show ρ'.K ⟨0, 0⟩ = (ρ'.pull (taggedPathMap (linearRay ξ)) (taggedPathMap (linearRay ξ))).low
      fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [NormRealization.low_unit_eq2, RankRealization.pull, tagged_path_map_apply, linearRay]]
  exact SubmoduleEstimates.compare_high_inf_low_sup_base _ _ _ a b

theorem corresponding_base : MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [RankRealization.high, RankRealization.low] using
    h.corresponding_high_inf_low_sup_base j₀ ρ ρ' Empty.elim Empty.elim

theorem corresponding_U_sup_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.corresponding_high_inf_low_sup_base j₀ ρ ρ' (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩)
    Empty.elim
  simp [RankRealization.high, RankRealization.low] at e
  exact e

theorem corresponding_U_inf_K_sup_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.corresponding_high_inf_low_sup_base j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), d⟩)
  simp [RankRealization.high, RankRealization.low] at e
  nth_rw 1 [← h.hc j, ← zero_smul ℝ (ξ j)]
  exact e

theorem corresponding_cut_coordinate (j : J) (c b : ℝ) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ'.coordinateSubmodule (ξ j) b ⟨0, c⟩) := by
  have e := RankRealization.ray_cuts_correspond (ρ.pull (taggedPathMap pc) (taggedPathMap pr))
    (ρ'.pull (taggedPathMap (linearRay ξ)) (taggedPathMap (linearRay ξ))) ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal))
    c b
  rw [cut_out_in_weight_pull_path, cut_out_in_weight_pull_path, h.hr] at e
  have hAtZeroEq : upperRay 0 (ξ j) = linearRay ξ j := funext fun y => zero_add _
  simpa [MutuallyComparable, linearRay, RankRealization.coordinateSubmodule, hAtZeroEq] using e

theorem corresponding_finset_sup_base {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, MutuallyComparable pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    MutuallyComparable pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa using h.corresponding_base j₀ ρ ρ'
  | cons b B _ ih =>
    simp only [Finset.sup_cons, sup_assoc]
    exact RankRealization.CorrespondingSubmodules.sup (hA b) ih

theorem rel_cut_eq (j : J) (c b : ℝ) : ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianTail ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  rw [h.rel_eq_of_mem_graphClosure (h.corresponding_cut_coordinate j ρ ρ' j c b) (h.corresponding_base j ρ ρ'), h.limitData3.rel_cut_base_scale,
    h.limitData3.coordinate_rel_eq_gaussian_tail, ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem rel_cut_inf_eq (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2)
    (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (gaussianQuadrant p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  exact (h.rel_eq_of_mem_graphClosure (RankRealization.CorrespondingSubmodules.inf (h.corresponding_cut_coordinate j ρ ρ' j 0 a) (h.corresponding_cut_coordinate j ρ ρ' j' 0 b))
    (h.corresponding_base j ρ ρ')).trans (h.limitData3.inf_rel_eq_gaussian_quadrant ρ' _ _ hp hq hs a b)

theorem exists_finite_cut_cover (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.cut2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  obtain ⟨B, hB⟩ := h.limitData3.exists_finite_cut_sup_approx ρ' (y • ξ j) c hε
  have e : ((fun b => ρ'.coordinateSubmodule (ξ j) b ⟨0, c + y * b⟩) ∘ (· / y)) =
      fun b => ρ'.coordinateSubmodule (y • ξ j) b ⟨0, c + b⟩ := funext fun b => by
    rw [Function.comp_apply, mul_div_cancel₀ b hy.ne', ← IntervalModel2.coordinate_pos_smul ρ' (ξ j) hy,
      mul_div_cancel₀ b hy.ne']
  refine ⟨B.image (· / y), (ρ.M.rel_mono_left le_sup_left _).trans ((h.rel_eq_of_mem_graphClosure
    (h.corresponding_U_sup_base j ρ ρ' j hy.le c) (h.corresponding_finset_sup_base j ρ ρ' (B.image (· / y))
    fun b => h.corresponding_cut_coordinate j ρ ρ' j (c + y * b) b)).le.trans ?_)⟩
  rw [Finset.sup_image, e]
  exact (IntervalModel2.rel_sup_le_add2 _ _ _).trans
    (by rwa [ρ'.M.rel_eq_zero_of_le le_sup_right, add_zero])

theorem controlled_approx_cut_of_lt (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.ControlledApprox atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_associated_structure
  refine .of_eventually_le_tendsto_zero (h.limitData3.tendsto_rel_higher_slope_cut ρ' (ξ j) c hb) ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact (h.rel_eq_of_mem_graphClosure (h.corresponding_U_inf_K_sup_base j ρ ρ' j hy c _) (h.corresponding_cut_coordinate j ρ ρ' j c b)).le.trans
    ((IntervalModel2.rel_sup_le_add2 _ _ _).trans
      (by rw [ρ'.M.rel_eq_zero_of_le (IntervalModel2.base_le_coordinate ρ' _ _ _), add_zero]))

end GaussianRayAgreement
end AuxiliaryTheory.PlanarValuation.GaussianRayModels
