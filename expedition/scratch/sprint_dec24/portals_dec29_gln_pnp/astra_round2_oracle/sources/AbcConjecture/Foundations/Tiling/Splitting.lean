module

public import AbcConjecture.Foundations.Tiling.ThetaPoints
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ray (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev LengthRealization.part {r : HeightedRankFunction E E} (ρ : LengthRealization r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.cut ⟨0, 0⟩ (ray a.c e) a.h b

namespace LengthRealization
variable {r : HeightedRankFunction E E} (ρ : LengthRealization r)

private theorem part_le (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.part e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.isGLB_cut _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem le_part {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.part e b a :=
  (ρ.isGLB_cut _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem ker_le_part (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.part e b a :=
  ρ.le_part fun _ _ => le_sup_right

private theorem part_le_zero (e : E) (b : ℝ) (a : Tag E) : ρ.part e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.part_le e b a le_rfl

private theorem part_le_one (e : E) (b : ℝ) (a : Tag E) :
    ρ.part e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.part_le e b a zero_le_one

private theorem part_anti (e : E) (a : Tag E) : Antitone fun b => ρ.part e b a :=
  fun _ _ hb => ρ.cut_mono _ _ le_rfl hb

private theorem rel_part_ne_top (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.part e b a) (ρ.part e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.rel_mono (ρ.part_le_zero e b a) (ρ.ker_le_part e b' a))
  rw [ρ.M.rel_sup_left, ρ.rel_one]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem low_unit (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem le_high {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end LengthRealization

namespace Framed
variable {r : HeightedRankFunction E E} (h : Framed r) (ρ : LengthRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem rel_pair (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.rel_one, h.one_eq]

private theorem near_pair {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.Near l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [PreLen.Near, h.rel_pair ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem near_members (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.Near atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨ray a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .le_finsetInf fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = ray a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, ray]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.hardCol ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.low_unit] at hC
  have hK : ρ.M.Near atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨ray a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .of_le ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.monoK ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.sup_le hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem part_sup (e : E) (b : ℝ) (a : Tag E) : ρ.part e b a ⊔ ρ.part (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.part_le_zero _ _ _) (ρ.part_le_zero _ _ _))
    (sup_le (ρ.M.le_of_forall_rel_le fun ε hε => ?_) (le_sup_of_le_left (ρ.ker_le_part _ _ _)))
  obtain ⟨Y, hY, hYε⟩ := ρ.cut_approx ⟨0, 0⟩ (ray a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, hZ, hZε⟩ := ρ.cut_approx ⟨0, 0⟩ (ray a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have hYZ := ((h.near_members ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).sup
    (h.near_members ρ (-e) (-b) a hx fun y hy =>
      ⟨hZ y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.low_unit, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.splitCol ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.rel_mono_left (ρ.M.le_of_near hYZ) _).trans ((ρ.M.rel_sup_sup_le _ _ _ _).trans ?_)
  exact (add_le_add hYε hZε).trans_eq (ENNReal.add_halves ε)

private theorem near_row (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.Near atTop (fun _ => ρ.part e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.Near atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.near_pair ρ ?_
    have hlin : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine hlin.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((PreLen.Near.of_le (.of_forall hS)).le_inf hK).sup (.of_le (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.part_le e b a hy) (.of_forall fun _ => le_rfl)

private theorem near_indep (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.Near atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.part e b (a i)) ⊓
      univ.sup fun k => ρ.part (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.Near atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .of_le (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.le_high (s y) none)))
  have hP := h₀.sup_le (.finsetSup_le (s := univ) fun i _ =>
    h.near_row ρ e hm (a i) fun y => ρ.le_high (s y) (some (.inl i)))
  have hQ := PreLen.Near.finsetSup_le (s := univ) fun k _ =>
    h.near_row ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.le_high (s y) (some (.inr k))
  refine (hP.inf hQ).trans (.of_le (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.splitRow ρ 0 (y • e) 0 (y * m) (s y)

theorem part_indep (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.part e b (a i)) ⊓ (univ.sup fun k => ρ.part (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.le_of_near ((h.near_indep ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem part_inf_le (e : E) (b : ℝ) (a a' : Tag E) : ρ.part e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.part e b a' := by
  refine (ρ.cut_left h.shifts _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.le_of_forall_rel_le fun ε hε => ?_
  obtain ⟨u, v, hu, huv, hv, hε'⟩ :=
    ρ.M.exists_thin_step (ρ.part_anti e a') hb₀ (ρ.rel_part_ne_top e a' b₀ b) hε
  have hind : (ρ.part e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.part e v a') ⊓ ρ.part (-e) (-u) a' ≤ ρ.part e v a' := by
    have := h.part_indep ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.part_anti e a hv)) _)).trans this).trans
      (ρ.ker_le_part _ _ _)
  refine (ρ.M.rel_anti_right _ (ρ.part_anti e a' (hu.trans huv.le))).trans
    ((ρ.M.rel_le_of_split (inf_le_right.trans (h.part_sup ρ e u a').ge) (ρ.part_anti e a' huv.le)).trans ?_)
  rwa [ρ.M.rel_of_le hind, add_zero]

theorem part_add (ξ η : E) (c a b : ℝ) :
    ρ.part ξ a ⟨0, c⟩ ⊓ ρ.part η b ⟨0, c⟩ ≤ ρ.part (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.le_part fun y hy => ?_
  calc ρ.part ξ a ⟨0, c⟩ ⊓ ρ.part η b ⟨0, c⟩
      ≤ ρ.part η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.part_le ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.part η b ⟨0 + y • ξ, c - y * a⟩ := h.part_inf_le ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.part_le η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem part_near (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.part e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, hv, hε'⟩ := ρ.M.exists_thin_step (ρ.part_anti e ⟨0, c⟩) hb
    (ρ.rel_part_ne_top e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, hmv⟩ := exists_between huv
  have hind := h.near_indep ρ e hmv hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.monoK ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (hmv.le.trans hv) hy₀)⟩
  refine (ρ.M.rel_mono (inf_le_inf_left _ hK) (ρ.part_anti e _ (hu.trans huv.le))).trans
    ((ρ.M.rel_le_of_split ((inf_le_left.trans le_sup_left).trans (h.part_sup ρ e u ⟨0, c⟩).ge)
      (ρ.part_anti e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.rel_anti_right _ (ρ.ker_le_part _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem rel_part_height (e : E) (b c : ℝ) : ρ.M.rel (ρ.part e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.part e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have hcut : ρ'.cut ⟨0, 0⟩ (ray 0 e) 0 b = ρ.part e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have hglb := ρ.isGLB_cut ⟨0, 0⟩ (ray 0 e) c b
    simp only [hy] at hglb
    exact (ρ'.isGLB_cut _ _ _ _).unique hglb
  have hker := LengthRealization.RealizationWordCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [cols, univ_eq_empty, sup_empty, bot_inf_eq, PP.Sub.map_bot, bot_sup_eq, PP.Sub.pow_unit,
    LengthRealization.low_unit] at hker
  have hrel := LengthRealization.RealizationWordCorrespondence.rel_eq (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.shifts.col b a m c)) (ρ.realizationWordCorrespondence_cut ρ' ⟨0, 0⟩ (ray 0 e) 0 b) hker
  rw [hcut] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem part_le_step (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.part e b ⟨e, c - δ⟩ ≤ ρ.part e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.part e b ⟨0, c + b⟩ := by
  have hcell : ρ.part (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.part e b ⟨e, c - δ⟩ ≤ ρ.part e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.part_inf_le ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.part_le_one (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.part_anti e _ (le_add_of_nonneg_right hδ)), h.part_sup ρ]
  exact le_inf (ρ.part_le_zero _ _ _) le_rfl

private theorem part_le_steps (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.part e b ⟨e, c - δ⟩ ≤ ρ.part e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.part e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.part_le_step ρ e c _ δ hδ) _)

private theorem near_tail (e : E) (a : Tag E) :
    ρ.M.Near atTop (fun b : ℝ => ρ.part e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.Near atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.near_pair ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.sup_le (.of_le (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.part_le_one e b a)
    (.of_forall fun _ => le_rfl)

private theorem near_lower (ξ : E) (c : ℝ) :
    ρ.M.Near (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .of_rel_le ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.monoU ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have hadd := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.rel_sup_left, ρ.M.rel_sup_left, h.rel_pair, h.rel_pair] at hadd
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, hadd, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.rel_mono_left le_sup_left _

theorem part_span (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.part e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have hε₃ : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, hδε, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.near_lower ρ e c) _ hε₃).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.near_tail ρ (-e) ⟨e, c - δ⟩) _ hε₃).exists
  have hgrid : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (hgrid.eventually (ENNReal.tendsto_nhds_zero.1 (h.near_tail ρ e ⟨e, c - δ⟩) _ hε₃)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.part e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.part e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.part (-e) b ⟨e, c - δ⟩) := by
    rw [← h.part_sup ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.part_le_steps ρ e c (-b) δ (le_of_lt hδ) n) _
  have htails := (ρ.M.rel_sup_sup_le _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at htails
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.rel_triangle _ _ _).trans (add_le_add hδε ((ρ.M.rel_mono_left hcover _).trans ?_))
        refine (ρ.M.rel_sup_sup_le _ _ _ _).trans ?_
        rwa [ρ.M.rel_self, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end Framed
end AbcFoundations.Tiling
