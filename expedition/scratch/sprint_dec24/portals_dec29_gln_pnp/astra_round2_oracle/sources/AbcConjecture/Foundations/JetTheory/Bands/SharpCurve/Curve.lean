module

public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.Degrees

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Sharp
open HCone Hadamard HarderNarasimhan Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {G B L Z : Member a} {w η : StrongCurve₂ p M}

structure IsSharp (L G : Member a) (η : StrongCurve₂ p M) : Prop where
  fin : η.HasFiniteCurveDegree
  nrm_sq : nrm η ^ 2 = ipL G G / 2
  full : ∀ s, CurveFiltration.con (rat p s) (G.leg s) η = ipL G G / 2
  con : ∀ s, CurveFiltration.con (rat p s) (L.leg s) η = ipL L G / 2
  dg : η.dg = ipL L G

namespace IsSharp

theorem frame (h : IsSharp L G η) {s t u} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    Frame η (rat p s) (rat p t) (rat p u) (L.leg s) (L.leg t) (G.leg u) where
  ab := (rat p).injective.ne hst
  ac := (rat p).injective.ne hsu
  bc := (rat p).injective.ne htu
  opp := L.leg_opp hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [nrm_leg_sq, h.nrm_sq, h.full, two_mul]

theorem fib (h : IsSharp L G η) (s) : η.fib (rat p s) = G.leg s :=
  fib_eq_of_con (by rw [nrm_leg_sq, h.nrm_sq, h.full, two_mul])

theorem con_eq (h : IsSharp L G η) (hZ : Compat Z L) (s) :
    CurveFiltration.con (rat p s) (Z.leg s) η = ipL L G / 2 - MemberDifferenceFunctional Z L G := by
  obtain ⟨t, u, hst, hsu, htu⟩ := exists_two s
  rw [(h.frame hst hsu htu).con_eq (par_leg hZ hst), h.con, NW_eq_neg_inner_leg Z L G hst hsu htu]
  ring

theorem deg_eq (h : IsSharp L G η) (hZ : Compat Z L) :
    deg Z η = (p - 1) * ipL L G / 2 - (p + 1) * MemberDifferenceFunctional Z L G := by
  simp only [Sharp.deg_eq, h.con_eq hZ, sum_nodes, h.dg]
  ring
end IsSharp

theorem contacts_eq {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, hsu, htu⟩ := exists_two s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, hsu]), Finset.sum_pair htu, Finset.sum_sub_distrib, sum_nodes] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := exists_two (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, sum_nodes] at h h₃
  exact ⟨h₁, by linarith⟩

theorem exists_w (hL : L.Unstable) : ∃ w : StrongCurve₂ p M, IsSharp L L w ∧ ((p : ℝ≥0) - 1) • w = curve L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : StrongCurve₂ p M := ((p : ℝ≥0) - 1)⁻¹ • curve L with hw
  have hS : L.S = (p - 1) * nrm (L.leg OnePoint.infty) := hL
  have hfin : w.HasFiniteCurveDegree := (isHarderNarasimhan_memberCurve L).fin.smul _
  have hnrm : nrm w ^ 2 = ipL L L / 2 := by
    rw [hw, nrm_smul, nrm_curve, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', nrm_leg_sq]
  have hdeg : deg L w = (p - 1) * (ipL L L / 2) := by
    have h₁ : deg L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * deg L (curve L) := CurveFiltration.Deg_smul _ _ _ _
    rw [h₁, deg_curve, hS, mul_pow, nrm_leg_sq, NNReal.coe_inv, hm']
    field_simp
  rw [deg_eq] at hdeg
  obtain ⟨h₁, h₂⟩ := contacts_eq (x := fun s => CurveFiltration.con (rat p s) (L.leg s) w) (n := ipL L L / 2) (D := w.dg)
    (fun s => by
      have := two_con_le (rat p s) (L.leg s) w
      rw [nrm_leg_sq, hnrm] at this
      linarith)
    (fun s t hst => con_add_con_le ((rat p).injective.ne hst) (L.leg_opp hst) hfin) hdeg.ge
  exact ⟨w, ⟨hfin, hnrm, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : IsSharp L L w) (h : IsSum G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem memberInner_of_sum : ipL L G = ipL G G + ipL B G ∧ ipL L B = ipL B G + ipL B B ∧ ipL L L = ipL L G + ipL L B := by
  have hG := h.ipL G.compatible_self h.1.symm
  have hB := h.ipL h.1 B.compatible_self
  have hL := h.ipL (h.compat G.compatible_self h.1.symm).symm (h.compat h.1 B.compatible_self).symm
  exact ⟨hG, by rw [hB, memberInner_symm G], by rw [hL, memberInner_symm G, memberInner_symm B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem leg_eq_box {c e} (hce : c ≠ e) : G.leg c = L.leg c ⊞₂ B.leg e := by
  rw [h.leg, Par.cancel (B.leg_opp hce) (par_leg h.1 hce)]

include hw

theorem inner_curve_const_leg (e) : ip w (CurveFiltration.cst _ (B.leg e)) = -ipL L B / 2 := by
  have hB : Compat L B := h.compat h.1 B.compatible_self
  obtain ⟨t, u, het, heu, htu⟩ := exists_two e
  rw [(hw.frame het heu htu).inner_const_of_frame (par_leg hB.symm het), inner_leg_leg_eq_neg_half hB heu.symm]

theorem nrm_w_box (e) : nrm (w ⊞₂ CurveFiltration.cst _ (B.leg e)) ^ 2 = ipL G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := memberInner_of_sum h
  rw [nrm_box_sq, hw.nrm_sq, ← coneInner_self, CurveFiltration.inner_const₂, inner_leg_leg_same B.compatible_self, inner_curve_const_leg hw h]
  linarith

theorem frame_w_box {s e c} (hse : s ≠ e) (hsc : s ≠ c) (hec : e ≠ c) :
    Frame (w ⊞₂ CurveFiltration.cst _ (B.leg e)) (rat p s) (rat p e) (rat p c) (L.leg s) (L.leg e) (G.leg c) := by
  obtain ⟨h₁, h₂, h₃⟩ := memberInner_of_sum h
  have hB : Compat L B := h.compat h.1 B.compatible_self
  have hfin : CurveFiltration.HasFiniteCurveDegree (w ⊞₂ CurveFiltration.cst _ (B.leg e)) := hw.fin.box (finDg_cst _)
  have hdeg := three_box ((rat p).injective.ne hse) ((rat p).injective.ne hsc) ((rat p).injective.ne hec)
    (L.leg s) (L.leg e) (G.leg c) (B.leg e) hw.fin
  rw [hw.con, hw.con, hw.dg, inner_leg_leg_eq_neg_half hB hse, inner_leg_leg_same hB, inner_leg_leg_eq_neg_half h.1 hec.symm, memberInner_symm G B] at hdeg
  have hcon := CurveFiltration.con_box w (rat p c) (L.leg c) (B.leg e)
  rw [← leg_eq_box h hec.symm, hw.con, coneInner_comm, inner_curve_const_leg hw h] at hcon
  have htwo := con_add_con_le ((rat p).injective.ne hse) (L.leg_opp hse) hfin
  have hle := two_con_le (rat p c) (G.leg c) (w ⊞₂ CurveFiltration.cst _ (B.leg e))
  rw [nrm_leg_sq, nrm_w_box hw h] at hle
  refine ⟨(rat p).injective.ne hse, (rat p).injective.ne hsc, (rat p).injective.ne hec, L.leg_opp hse, hfin, ?_, ?_⟩
  · linarith
  · rw [nrm_leg_sq, nrm_w_box hw h]
    linarith

theorem le_inner_curve_box_const_leg (e) : ipL L G / 2 ≤ ip w (w ⊞₂ CurveFiltration.cst _ (B.leg e)) := by
  obtain ⟨-, -, h₃⟩ := memberInner_of_sum h
  have h₄ := coneInner_box_superadditive w w (CurveFiltration.cst _ (B.leg e))
  rw [coneInner_self, hw.nrm_sq, inner_curve_const_leg hw h] at h₄
  linarith

theorem w_box_eq (s e) : w ⊞₂ CurveFiltration.cst _ (B.leg s) = w ⊞₂ CurveFiltration.cst _ (B.leg e) := by
  by_cases hse : s = e
  · rw [hse]
  obtain ⟨h₁, h₂, h₃⟩ := memberInner_of_sum h
  have hB : Compat L B := h.compat h.1 B.compatible_self
  obtain ⟨c, hsc, hec⟩ := exists_third s e
  have h₄ := (frame_w_box hw h hse hsc hec).inner_const_of_frame (par_leg hB.symm hse)
  rw [inner_leg_leg_eq_neg_half h.1 hsc.symm, memberInner_symm G B] at h₄
  have h₅ := coneInner_box_superadditive (w ⊞₂ CurveFiltration.cst _ (B.leg e)) w (CurveFiltration.cst _ (B.leg s))
  have h₆ := le_inner_curve_box_const_leg hw h e
  rw [coneInner_comm] at h₆
  refine (eq_of_norm_sq_add_le_two_inner ?_).symm
  rw [nrm_w_box hw h, nrm_w_box hw h]
  linarith

theorem isSharp_w_box (e) : IsSharp L G (w ⊞₂ CurveFiltration.cst _ (B.leg e)) := by
  have hG : Compat L G := h.compat G.compatible_self h.1.symm
  have hfin : CurveFiltration.HasFiniteCurveDegree (w ⊞₂ CurveFiltration.cst _ (B.leg e)) := hw.fin.box (finDg_cst _)
  have hfull : ∀ s, CurveFiltration.con (rat p s) (G.leg s) (w ⊞₂ CurveFiltration.cst _ (B.leg e)) = ipL G G / 2 := fun s => by
    obtain ⟨t, u, hst, hsu, htu⟩ := exists_two s
    have h₁ := (frame_w_box hw h htu hst.symm hsu.symm).full
    have h₂ := two_con_le (rat p s) (G.leg s) (w ⊞₂ CurveFiltration.cst _ (B.leg u))
    rw [nrm_leg_sq, nrm_w_box hw h, w_box_eq hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, CurveFiltration.con (rat p s) (L.leg s) (w ⊞₂ CurveFiltration.cst _ (B.leg e)) = ipL L G / 2 := fun s => by
    have h₁ := CurveFiltration.con_le_fib (w ⊞₂ CurveFiltration.cst _ (B.leg e)) (rat p s) (L.leg s)
    rw [fib_eq_of_con (z := G.leg s) (by rw [nrm_leg_sq, nrm_w_box hw h, hfull, two_mul]), inner_leg_leg_same hG] at h₁
    have h₂ := CurveFiltration.con_ray_err w (w ⊞₂ CurveFiltration.cst _ (B.leg e)) (rat p s) 0 (L.leg s)
    have h₃ : dist (0 : M.F) (L.leg s) ^ 2 = ipL L L / 2 := by rw [dist_comm]; exact nrm_leg_sq L s
    rw [h₃, hw.nrm_sq, hw.con, CurveFiltration.con_zero_left, CurveFiltration.con_zero_left] at h₂
    rw [show ipL L L / 2 + ipL L L / 2 - 2 * (ipL L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [le_inner_curve_box_const_leg hw h e]
  refine ⟨hfin, nrm_w_box hw h e, hfull, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, heu, htu⟩ := exists_two e
    have h₁ := (frame_w_box hw h het.symm htu heu).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := exists_third e e
    have h₁ := con_add_con_le ((rat p).injective.ne het) (L.leg_opp het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end AbcFoundations.JetTheory.Sharp
