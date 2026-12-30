module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties
public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.GradedFamily
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.OrthogonalLabels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {a₂ : Act (FinitaryGL p) N}
open Member FlatFamily
namespace Fib
variable {X G : Member a} (Φ : Fib X 0)
theorem nrm_H₀_sq : nrm Φ.H₀ ^ 2 = X.theta := by
  rw [theta, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem KeptBy.keepsAt (h : Φ.KeptBy G 0) {i : ℕ} (hi : i ≤ 2) : G.KeepsAt i Φ.H₀ :=
  keepsAt_of_defect (h i hi)
private theorem keepsAt {i : ℕ} (hi : i ≤ 2) : X.KeepsAt i Φ.H₀ := keepsAt_of_defect (Φ.kept i hi)
theorem KeptBy.keeps_b (h : Φ.KeptBy G 0) :
    G.KeepsAt 0 Φ.b ∧ ∀ v ψ, FinForm p ψ → ψ v ≠ 0 → Fil.Keeps (G.F (upV shE v)) (G.H (upF shE ψ)) Φ.b ∧
      ip Φ.b (G.F (upV shE v)) = 0 ∧ ip Φ.b (G.H (upF shE ψ)) = 0 :=
  ⟨keeps_b_zero Φ (h.keepsAt Φ (by norm_num)), fun _ _ hψ hv =>
    ⟨keeps_b_up Φ (h.keepsAt Φ le_rfl) hψ hv, inner_barycenter_up_eq_zero Φ (h.keepsAt Φ le_rfl) hψ hv⟩⟩
theorem keeps_H₀ (h : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : FinForm p ψ) (h0 : ψ (e p 0) = 0)
    (hv : ψ v ≠ 0) : Fil.Keeps (G.F (upV shE v)) (G.H (upF shE ψ)) Φ.H₀ ∧ ip Φ.H₀ (G.H (upF shE ψ)) = 0 :=
  keeps_H_far Φ (keepsAt_of_defect h) (e_ne_zero 0) hψ h0 hv
theorem keeps_b_far {ε : ℝ} (Φ : Fib X ε) (hc : Compat X G) (h : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.KeepsAt (i + 1) Φ.b ∧ G.KeepsAt (i + 1) Φ.bl := by
  have hb := keeps_b_succ Φ (keepsAt_of_defect h) i
  have ho := opp_at G (i + 1)
  exact ⟨hb, ho.keeps_box hb (ho.keeps_smul (hc.keepsAt_h G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem V_keeps {z : M.F} (h₀ : X.KeepsAt 0 z) (h₁ : X.KeepsAt 1 z) :
    Fil.Keeps X.V X.V' z ∧ ip z X.V = ip z (X.f 0) + ip z (X.f 1) := by
  have hf := keepsAt_f X (i := 1) (j := 0) one_ne_zero
  have hh := X.compatible_self.keepsAt_h X (i := 1) (j := 0) zero_ne_one
  exact ⟨(opp_at X 1).box_keeps (opp_at X 0) hf hh h₁ h₀, (opp_at X 1).inner_box_of_keeps hf h₁⟩
private theorem inner_f_zero_add_inner_f_one : ip Φ.H₀ (X.f 0) + ip Φ.H₀ (X.f 1) = (p + 1) * nrm (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.ipV)
theorem keeps_V : Fil.Keeps X.V X.V' Φ.H₀ ∧ ip Φ.H₀ X.V = (p + 1) * nrm (X.f 0) ^ 2 :=
  (V_keeps (Φ.keepsAt zero_le_two) (Φ.keepsAt one_le_two)).imp_right fun h => h.trans Φ.inner_f_zero_add_inner_f_one
theorem inner_fiber_f_one : ip Φ.H₀ (X.f 1) = (p + 1) * nrm (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.inner_f_zero_add_inner_f_one]
theorem inner_b_f_zero_eq : ip Φ.b (X.f 0) = (p + 1) * nrm (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [inner_barycenter_f_zero Φ (Φ.keepsAt zero_le_two), g]
  ring
private theorem l_keeps_b : X.KeepsAt 0 Φ.b := keeps_b_zero Φ (Φ.keepsAt zero_le_two)
private theorem inner_b_h_zero_eq : ip Φ.b (X.h 0) = -((p + 1) * nrm (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(opp_at X 0).inner_eq_neg_inner Φ.l_keeps_b, inner_b_f_zero_eq]
theorem bl_box_smul_eq_b : Φ.bl ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((opp_at X 0).symm.smul _).box_cancel ((opp_at X 0).symm.smul_keeps Φ.l_keeps_b.symm _)
theorem nrm_b_sq : nrm Φ.b ^ 2 = (p + 1) ^ 2 * nrm (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + nrm Φ.bl ^ 2 := by
  rw [bl, nrm_box_sq, nrm_smul, coneInner_smul_right, inner_b_h_zero_eq, (opp_at X 0).nrm_eq]
  push_cast
  ring
theorem inner_sig_bl_eq_norm_sq : ip Φ.sig Φ.bl = nrm Φ.bl ^ 2 := by
  have l := opp_at X 0
  have V := X.opp_V
  have hh := X.compatible_self.keepsAt_h X (i := 1) (j := 0) zero_ne_one
  obtain ⟨Vb, ipVb⟩ := V_keeps Φ.l_keeps_b (keeps_b_succ Φ (Φ.keepsAt le_rfl) 0)
  obtain ⟨Vl, ipVl⟩ := V_keeps l.keeps_right hh
  have lV : X.KeepsAt 0 X.V' := l.keeps_box l.keeps_right (X.compatible_self.keepsAt_h X one_ne_zero)
  have lsig : X.KeepsAt 0 Φ.sig := l.keeps_box (Φ.keepsAt zero_le_two) (l.keeps_smul lV _)
  have h₁ : ip (X.h 0) (X.f 1) = 0 := by
    rw [coneInner_comm, X.compatible_self.inner_line_hyperplane (finForm_eStar 0) (e_ne_zero 1)]
    simp
  have h₂ : ip (X.h 0) (X.f 0) = -nrm (X.f 0) ^ 2 := (coneInner_comm _ _).trans (opp_nrm l).2.1
  have h₃ : ip (X.h 0) Φ.H₀ = ip Φ.b (X.h 0) := by
    rw [coneInner_comm, l.inner_eq_neg_inner (Φ.keepsAt zero_le_two), l.inner_eq_neg_inner Φ.l_keeps_b, inner_barycenter_f_zero Φ (Φ.keepsAt zero_le_two)]
  have sig_b : ip Φ.b Φ.sig = nrm Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * ip Φ.b (X.h 0) := by
    rw [sig, V.symm.inner_box_smul_of_keeps Φ.keeps_V.1.symm Vb.symm, V.inner_eq_neg_inner Vb, ipVb, (inner_barycenter_succ_eq_zero Φ (Φ.keepsAt le_rfl) 0).1,
      coneInner_comm, inner_fiber_barycenter Φ (e_ne_zero 0), l.inner_eq_neg_inner Φ.l_keeps_b]
    push_cast
    ring
  have sig_l : ip (X.h 0) Φ.sig = ip Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * nrm (X.f 0) ^ 2 := by
    rw [sig, V.symm.inner_box_smul_of_keeps Φ.keeps_V.1.symm Vl.symm, V.inner_eq_neg_inner Vl, ipVl, h₁, h₂, h₃]
    push_cast
    ring
  have bl_sq := Φ.nrm_b_sq
  rw [bl, l.symm.inner_box_smul_of_keeps Φ.l_keeps_b.symm lsig.symm, coneInner_comm, sig_b, coneInner_comm Φ.sig, sig_l, inner_b_h_zero_eq, ← bl]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem nrm_sig_sq : nrm Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : nrm X.V' ^ 2 = 2 * nrm (X.f 0) ^ 2 := by
    rw [X.opp_V.nrm_eq, Member.V, nrm_box_sq, X.inner_F_F_eq_zero, X.nrm_F (e_ne_zero 1)]
    ring
  rw [sig, nrm_box_sq, nrm_H₀_sq, theta_eq hM, nrm_smul, mul_pow, hV, coneInner_smul_right, X.opp_V.inner_eq_neg_inner Φ.keeps_V.1,
    Φ.keeps_V.2]
  push_cast
  ring
section Gr
variable {a' : Act (FinitaryGL p) N} {c : EDegen (a.comp (reidx p shE)) a'} {b' : N.F}
  (hc : FiniteLengthSystem.IsGrAlong c.toDegen Φ.b b')
include hc
private theorem le_harderNarasimhanNorm_gradedDifference_sq : (p ^ 2 + 1) * nrm (CenteredGradedFiber Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * nrm Φ.bl ^ 2) ≤
    sR (fun s => CenteredGradedFiber Φ c b' (vecAt s)) ^ 2 := by
  have h₁ := Φ.plane.trans_eq (add_zero _)
  have h₂ := sR_labels_le Φ hc hM (Φ.keepsAt zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (nrm Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * nrm (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * ip Φ.b (X.f 0)) =
      (p + 1) ^ 2 * nrm Φ.b ^ 2 + p ^ 2 * nrm (X.f 0) ^ 2 - 2 * p * (p + 1) * ip Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, inner_b_f_zero_eq, nrm_b_sq] at h₂
  rw [theta_eq hM] at h₁
  rw [norm_gradedDifference_sq Φ hc (e_ne_zero 0), nrm_H₀_sq, theta_eq hM, nrm_b_sq]
  linarith
private theorem le_norm_planeBarycenter_sq_add_inner (hb' : ∀ g, a'.fil g b' = b') :
    X.S ^ 2 / 2 ≤ nrm Φ.bl ^ 2 + ip (CenteredGradedFiber Φ c b' (e p 0)) (CenteredGradedFiber Φ c b' (e p 1)) := by
  have h₁ := Φ.le_harderNarasimhanNorm_gradedDifference_sq hM hc
  have h₂ := sR_sq_le_of_pair ((degen_mass c.toDegen).trans hM) (fun s => CenteredGradedFiber Φ c b' (vecAt s))
    (fun s => norm_gradedDifference_sq Φ hc (vecAt_ne_zero s)) fun _ _ h => inner_Pl_nodes_eq Φ hb' h
  rw [norm_gradedDifference_sq Φ hc (e_ne_zero 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end Gr
theorem le_norm_planeBarycenter_sq : X.S ^ 2 / 2 ≤ nrm Φ.bl ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := exists_equivariant_grAlong ⟨M, a.comp (reidx p shE), hM⟩ Φ.b Φ.b_fixed
  linarith [Φ.le_norm_planeBarycenter_sq_add_inner hM hc hb', inner_Pl_nonpos Φ hc hb']
theorem exists_half (hb : nrm Φ.bl ^ 2 ≤ X.S ^ 2 / 2) {a' : Act (FinitaryGL p) N} (c : EDegen (a.comp (reidx p shE)) a')
    {b' : N.F} (hc : FiniteLengthSystem.IsGrAlong c.toDegen Φ.b b') (hb' : ∀ g, a'.fil g b' = b') :
    ∃ Q : Half a', (∀ v, Q.F v = c.fil (Φ.H v) ⊞₂ b') ∧ Q.Far ∧
      (p ^ 2 + 1) * nrm (Q.F (e p 0)) ^ 2 ≤ sR (fun s => Q.F (vecAt s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.fil (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : Member a, Φ.KeptBy G 0 → ∃ G' : Member a', c.Carries (G.res shE) G' ∧ Q.KeptBy G' := by
  have hbl : nrm Φ.bl ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.le_norm_planeBarycenter_sq hM)
  have orth : ip (CenteredGradedFiber Φ c b' (e p 0)) (CenteredGradedFiber Φ c b' (e p 1)) = 0 :=
    le_antisymm (inner_Pl_nonpos Φ hc hb') (by linarith [Φ.le_norm_planeBarycenter_sq_add_inner hM hc hb'])
  have star : (p ^ 2 + 1) * nrm (CenteredGradedFiber Φ c b' (e p 0)) ^ 2 ≤ sR (fun s => CenteredGradedFiber Φ c b' (vecAt s)) ^ 2 := by
    have := Φ.le_harderNarasimhanNorm_gradedDifference_sq hM hc
    rw [hbl] at this
    linarith
  have flat : CenteredGradedFiber Φ c b' (e p 0 + e p 1) ⊞₂ CenteredGradedFiber Φ c b' (e p 1) = CenteredGradedFiber Φ c b' (e p 0) ⊞₂ CenteredGradedFiber Φ c b' (e p 1) := by
    have := flat_of_star (fun s => CenteredGradedFiber Φ c b' (vecAt s))
      (fun s => (norm_gradedDifference_sq Φ hc (vecAt_ne_zero s)).trans (norm_gradedDifference_sq Φ hc (e_ne_zero 0)).symm)
      (fun _ _ h => (inner_Pl_nodes_eq Φ hb' h).trans orth) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [vecAt, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [box_comm, this, box_comm]
  refine ⟨⟨CenteredGradedFiber Φ c b', fun g _ => fil_Pl_eq Φ hb' g, fun r v hr => by rw [CenteredGradedFiber, Φ.H_smul r v hr, CenteredGradedFiber], mean_gradedDifference Φ hc, orth,
    flat⟩, fun _ => rfl, fun _ => inner_gradedDifference_nonpos_of_swap_fixed Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have far : X.KeepsAt 2 Φ.H₀ := Φ.keepsAt le_rfl
    have h₁ := (keeps_gradedDifference_and_inner_eq Φ hc (opp_at X 1) (keeps_b_succ Φ far 0) (Φ.keepsAt one_le_two)).2
    rw [(inner_barycenter_succ_eq_zero Φ far 0).1, inner_fiber_f_one] at h₁
    change dist (CenteredGradedFiber Φ c b' (e p 0)) _ ^ 2 = _
    rw [EDegen.fil, dist_sq_eq, nrm_smul, coneInner_smul_right, h₁, norm_gradedDifference_sq Φ hc (e_ne_zero 0), nrm_H₀_sq, theta_eq hM,
      nrm_b_sq, hbl, degen_nrm, X.nrm_F (e_ne_zero 1)]
    push_cast
    ring
  ·
    have far : G.KeepsAt 2 Φ.H₀ := hG.keepsAt Φ le_rfl
    have kb := keeps_b_succ Φ far 0
    have kH : G.KeepsAt 1 (Φ.H (e p 1)) := by
      simpa using (keeps_H_far Φ far (v := e p 0) (e_ne_zero 1) (finForm_eStar 0) (by simp) (by simp)).1
    have hk : c.Keeps (G.res shE) := by
      rw [EDegen.Keeps, res_f, res_h]
      exact (grAlong_opp hc (opp_at G 1) kb).1
    have car := carries_map c hk
    refine ⟨_, car, ?_⟩
    rw [Half.KeptBy, KeepsAt, KeepsAt, car.1, car.2, res_f, res_h]
    exact ⟨(keeps_gradedDifference_and_inner_eq Φ hc (opp_at G 1) kb (hG.keepsAt Φ one_le_two)).1, (keeps_gradedDifference_and_inner_eq Φ hc (opp_at G 1) kb kH).1⟩
end Fib
theorem isP_of_theta_of_dist_le [IsAlgClosed K] (hM : M.mass = 1) {X P : Member a} (hc : Compat X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * nrm (P.f 0) ^ 2 ≤ P.theta)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : IsUnstablePart X P := by
  have hu := unstable_of_theta hM hs
  refine ⟨hc, hu, le_antisymm (S_le_gap hM X hu) ((sq_le_sq₀ dist_nonneg (nrm_nonneg _)).1 ?_)⟩
  rw [dist_sq_eq, nrm_smul, coneInner_smul_right, coneInner_comm] at hd
  push_cast at hd
  change gap X P ^ 2 ≤ X.S ^ 2
  rw [gap_sq hc]
  linarith

end AbcFoundations.JetTheory
