import PCurvature.Hull.Infinity.Atoms
import PCurvature.Hull.Infinity.Defs
import GaussianModel.MaassForms.Reduction.ValuationRanks.Lattices

noncomputable section
namespace PCurvatureTheory.Hull.Infinity
open GaussianFoundations GaussianFoundations.Places Filter Topology GaussianVarieties Setting Ground NumberField RankTwoForms.Planes
open Arakelov.Places (Over powers)
open Maass.Reduction.ValuationRanks.Valuations (pol OverConsts exists_proj pol_one_sub rk_comp_le_left rk_comp_le_right smul_comp comp_smul smul_mem)
open Fintype (card)
variable [Ground] {F ι κ μ Λ : Type} [Field F] [NumberField F] [Algebra F Qbar] [Finite ι] [Finite κ] [Finite μ] [Fintype Λ] {v : L.Place}
  {o : Over none v} {w : InfinitePlace F} {x : Λ → τ → F} {e : Λ → ℝ} {s t θ : ℝ}

local notation "ρ" => meanRk (algebraMap F Qbar) w

abbrev coeff (x : τ → F) : Maass.Adic.Scalars L := scal fun i => algebraMap F Qbar (x i)

variable (w x e) in
structure Graded : Prop where
  adm (l) : Adm fun i => algebraMap F Qbar (x l i)
  unrelated (k) : Unrelated w (e k) fun l : {l // e l = e k} => x l

theorem sum_comp (a : Λ → L.Map κ μ) (b : L.Map ι κ) : (∑ l, a l).comp b = ∑ l, (a l).comp b := by ext1; simp
theorem comp_sum (a : L.Map κ μ) (b : Λ → L.Map ι κ) : a.comp (∑ l, b l) = ∑ l, a.comp (b l) := by ext1; simp

omit [NumberField F] in
variable (F) in
theorem overConsts : OverConsts (KF F).toClass := .of_le (Arakelov.Places.constants_le_numberField _)

variable (Λ) in
def loss (n : ℕ) : ℝ := 2 ^ n * (8 * card Λ ^ 2 * (card Λ + 1) + 1)

omit [Ground] in
variable (Λ) in
theorem loss_pos (n) : 0 < loss Λ n := by unfold loss; positivity

namespace Graded
variable (h : Graded w x e)
include h

theorem smul_le (l) (a : L.Map ι κ) (le : t ≤ e l + s) : ρ t (coeff (x l) • a) ≤ ρ s a :=
  meanRk_smul _ w (h.adm l) ((h.unrelated l).le ⟨l, rfl⟩) a le

theorem base (typ : Typical w o) (pos : 0 < θ) {B : Λ → L.Map ι κ} (m : ∀ l, (KF F).HasMap (B l)) (int : ∀ l, (powers o).r (t - e l) (B l) ≤ 0)
    (lt : t < s) (sum : ρ s (∑ l, coeff (x l) • B l) ≤ θ) (k) : ∃ u > t, ρ (u - e k) (B k) ≤ loss Λ 0 * θ := by
  choose C const zero d gt near using fun l => typ.leading (m l) (int l) pos
  obtain ⟨u, tu, us, ud⟩ := ((gt_mem_nhds lt).and (eventually_all.2 fun l => gt_mem_nhds (sub_lt_iff_lt_add.1 (gt l)))).exists_gt
  have total : ρ u (∑ l, coeff (x l) • C l) ≤ (card Λ + 1) * θ := by
    rw [show ∑ l, coeff (x l) • C l = ∑ l, coeff (x l) • B l + -∑ l, coeff (x l) • (B l - C l) by simp [smul_sub]]
    grw [meanRk_add, meanRk_neg, meanRk_mono _ w _ us.le, sum, meanRk_sum,
      Finset.sum_le_sum fun l _ => (h.smul_le l _ (by linarith [ud l])).trans (near l)]
    simp [add_mul, add_comm]
  have rank : rk (C k).range ≤ 8 * card Λ ^ 2 * ((card Λ + 1) * θ) := by
    obtain ne | rfl := ne_or_eq t (e k)
    · simp [zero k (sub_ne_zero.2 ne)]; positivity
    refine ((h.unrelated k).rk_le _ (h.adm ·) (C := (C ·)) (const ·) tu ⟨k, rfl⟩).trans ?_
    rw [← Fintype.sum_subtype_add_sum_subtype (e · = e k), Fintype.sum_eq_zero (α := {l // ¬e l = e k}) _
      fun l => by rw [zero l (sub_ne_zero.2 (Ne.symm l.2)), smul_zero], add_zero] at total
    grw [total, Fintype.card_subtype_le]
  refine ⟨u, tu, ?_⟩
  grw [meanRk_le_add_rk _ w _ _ (B k - C k), sub_sub_cancel, rank, meanRk_mono _ w _ (sub_le_iff_le_add.2 (ud k).le), near]
  unfold loss; linarith

theorem split (typ : Typical w o) (pos : 0 < θ) (S : Finset Λ) {B : Λ → L.Map ι κ} (m : ∀ l, (KF F).HasMap (B l))
    (int : ∀ l ∉ S, (powers o).r (t - e l) (B l) ≤ 0) (lt : t < s) (sum : ρ s (∑ l, coeff (x l) • B l) ≤ θ) (k) :
    ∃ u > t, ρ (u - e k) (B k) ≤ loss Λ S.card * θ := by
  classical
  induction S using Finset.induction generalizing ι t s k with
  | empty => exact h.base typ pos m (by simpa using int) lt sum k
  | insert j S new ih =>
  have next {ι' : Type} [Finite ι'] {q : L.Map ι' ι} (d) (mq : (KF F).HasMap q) (rq : (powers o).r d q ≤ 0)
      (rj : (powers o).r (t + d - e j) ((B j).comp q) ≤ 0) (k) : ∃ u > t + d, ρ (u - e k) ((B k).comp q) ≤ loss Λ S.card * θ := by
    refine ih (s := (t + s) / 2 + d) (fun l => (m l).comp mq) (fun l out => ?_) (by linarith) ?_ k
    · obtain rfl | ne := eq_or_ne l j
      · exact rj
      grw [add_sub_right_comm, (powers o).r_comp, int l (by simp [*]), rq, add_zero]
    · simp only [← smul_comp, ← sum_comp]
      grw [meanRk_comp _ w (s := s) (t := (t - s) / 2 + d) _ _ (by linarith), sum, typ.le mq (t := d) (by linarith), rq, add_zero]
  obtain ⟨c, mc, smith⟩ := (powers o).exists_smith (overConsts F) (m j) (t - e j)
  obtain ⟨u', gt, rank⟩ := next _ mc smith.r_inv ((powers o).r_of_nonpos smith.target (by linarith)).le j
  rw [meanRk_proj _ w (by simp [smith.inv]) (by linarith)] at rank
  obtain ⟨u, gt, le⟩ := next 0 (.sub .one (mc.comp (m j))) ((powers o).r_of_nonpos (pol_one_sub smith.source) le_rfl).le
    (by simpa using smith.rest) k
  refine ⟨u, by linarith, ?_⟩
  grw [meanRk_le_add_rk _ w _ _ ((B k).comp (1 - c.comp (B j))), le,
    show B k - (B k).comp (1 - c.comp (B j)) = (((B k).comp c).comp ((B j).comp c)).comp (B j) by ext1; simp [smith.inv],
    rk_comp_le_left, rk_comp_le_right, rank, Finset.card_insert_of_notMem new]
  simp only [loss, pow_succ (2 : ℝ)]; linarith

theorem deep {A : Λ → L.Map ι κ} {T : L.Map ι μ} {X} (mA : ∀ l, (KF F).HasMap (A l)) (mT : (KF F).HasMap T) (mX : KF F X) (pos : 0 < θ) (lt : t < s)
    (sum : Deep (algebraMap F Qbar) w s θ (∑ l, coeff (x l) • A l) T X) (k) :
    Deep (algebraMap F Qbar) w t (loss Λ (card Λ) * (2 * θ)) (coeff (x k) • A k) T X := by
  obtain ⟨v, o, typ⟩ := exists_typical w
  obtain ⟨B, C, hB, hC, mem⟩ := sum
  obtain ⟨p, mp, proj⟩ := exists_proj v (overConsts F) mX
  obtain ⟨d, d0, rfl⟩ : ∃ d > 0, s = t + 3 * d := ⟨(s - t) / 3, by linarith, by ring⟩
  have int {ι κ : Type} [Finite ι] [Finite κ] {q : L.Map ι κ} (m : (KF F).HasMap q) (i : pol (val v) q ≤ 0) : ρ (-d) q ≤ 0 :=
    (typ.le m (neg_neg_of_pos d0)).trans ((powers o).r_of_nonpos i le_rfl).le
  have middle {ι ι' : Type} [Finite ι] [Finite ι'] {B : L.Map ι κ} {q : L.Map ι' ι} (b : ρ (t + 3 * d) B ≤ θ) (i : ρ (-d) q ≤ 0) :
      ρ (t + d) (((1 - p).comp B).comp q) ≤ θ := by
    grw [meanRk_comp _ w (s := t + 2 * d) (t := -d) _ _ (by linarith), meanRk_comp _ w (s := -d) (t := t + 3 * d) _ _ (by linarith), b, i,
      int (.sub .one mp) (pol_one_sub proj.pol)]
    simp
  have part {ι' : Type} [Finite ι'] {q : L.Map ι' ι} (m : (KF F).HasMap q) (i : pol (val v) q ≤ 0) (j : pol (val v) (T.comp q) ≤ 0) :
      ρ t (coeff (x k) • ((1 - p).comp (A k)).comp q) ≤ loss Λ (card Λ) * (2 * θ) := by
    have eq : ((1 - p).comp (∑ l, coeff (x l) • A l)).comp q = ((1 - p).comp B).comp q + ((1 - p).comp C).comp (T.comp q) := by
      ext1 y
      have zero {z} (m : z ∈ X) : (1 - p) z = 0 := by simp [proj.fix m]
      have := zero (mem (q y))
      rwa [map_sub, map_sub, sub_sub, sub_eq_zero] at this
    simp only [comp_sum, sum_comp, comp_smul, smul_comp] at eq
    obtain ⟨u, gt, le⟩ := h.split (θ := 2 * θ) typ (by linarith) .univ (fun l => ((Class.HasMap.one.sub mp).comp (mA l)).comp m) (by simp)
      (lt_add_of_pos_right t d0) (by grw [eq, meanRk_add, middle hB (int m i), middle hC (int (mT.comp m) j), two_mul]) k
    exact (h.smul_le k _ (by linarith)).trans le
  obtain ⟨c, mc, smith⟩ := (powers o).exists_smith (overConsts F) mT 0
  refine ⟨_, _, part (.sub .one (mc.comp mT)) (pol_one_sub smith.source) (((powers o).r_at_zero _).ge.trans smith.rest),
    part mc (by simpa [(powers o).r_at_zero] using smith.r_inv) smith.target, fun y => ?_⟩
  have inside {ι' : Type} [Finite ι'] (q : L.Map ι' ι) : coeff (x k) • ((1 - p).comp (A k)).comp q = ((1 - p).comp (coeff (x k) • A k)).comp q := by simp
  rw [inside, inside]
  generalize coeff (x k) • A k = a
  convert proj.mem (a y) using 1
  simp; abel

end Graded
end PCurvatureTheory.Hull.Infinity
