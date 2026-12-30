module

public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OnObject
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open Member FlatFamily

theorem degen_box_level {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N} (d : EDegen a b) {x x' z : M.F}
    (h : Fil.Opp (d.fil x) (d.fil x')) (hz : Fil.Keeps x x' z) (t : ℝ≥0) :
    d.fil (z ⊞₂ t • x) = d.fil z ⊞₂ t • d.fil x := by
  simp only [EDegen.fil]
  rw [degen_box, degen_smul]
  rw [degen_smul, coneInner_smul_right, coneInner_smul_right, (degen_keeps d.toDegen h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure Link (σ : BandedDegeneration K p) (l : ℝ≥0) (Φ : Fib (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  noAtom : NoAtom p σ.B.m l
  bl : σ.S.d.fil Φ.bl = σ.B.lev (BoundedBorelProfile.const l).omM (BoundedBorelProfile.const l).omP 0
  bq : σ.S.d.fil u = σ.B.lev (BoundedBorelProfile.const l).omP (BoundedBorelProfile.const l).omM 0
  fixed : ∀ g, σ.S.src.a.fil (reidx p shE g) u = u
  kept : σ.X.KeepsAt 0 u
def negB {σ : BandedDegeneration K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace Link
variable {σ : BandedDegeneration K p} {l : ℝ≥0} {Φ : Fib (l • σ.X) 0} {u : σ.S.src.M.F} (h : Link σ l Φ u)
include h
theorem opp_tgt : Fil.Opp (σ.S.d.fil Φ.bl) (σ.S.d.fil u) := by
  rw [h.bl, h.bq]
  exact σ.B.lev_opp _ _ 0
theorem l_keeps_u : (l • σ.X).KeepsAt 0 u := (opp_at σ.X 0).smul_keeps h.kept l
omit h in
theorem smul_keepsAt_planeBarycenter (Φ : Fib (l • σ.X) 0) : (l • σ.X).KeepsAt 0 Φ.bl :=
  (opp_at _ 0).keeps_box (Fib.KeptBy.keeps_b Φ Φ.kept).1 ((opp_at _ 0).keeps_smul (opp_at _ 0).keeps_right _)
theorem negB_fixed (g : FinitaryGL p) : σ.S.src.a.fil (reidx p shE g) (negB l u) = negB l u := by
  rw [negB, act_box, FlatFamily.act_smul, h.fixed, sh_h_zero]
theorem opp_b_tgt : Fil.Opp (σ.S.d.fil Φ.b) (σ.S.d.fil (negB l u)) := by
  have o : Fil.Opp (σ.S.d.fil ((l • σ.X).f 0)) (σ.S.d.fil ((l • σ.X).h 0)) := (σ.has_smul l).car.keeps
  rw [← Φ.bl_box_smul_eq_b, negB, degen_box_level _ o (smul_keepsAt_planeBarycenter Φ), degen_box_level _ o.symm h.l_keeps_u.symm]
  exact (o.smul _).box h.opp_tgt (o.smul_keeps (degen_keeps _ o (smul_keepsAt_planeBarycenter Φ)).1 _)
    (o.smul_keeps (degen_keeps _ o h.l_keeps_u).1 _)
theorem opp_b : Fil.Opp Φ.b (negB l u) := opp_of_degen σ.S.d.toDegen h.opp_b_tgt
theorem barycenter_keeps_profile (δ : BoundedBorelProfile) : Fil.Keeps (σ.S.d.fil Φ.b) (σ.S.d.fil (negB l u)) ((σ.B.prof δ).f 1) := by
  have o := opp_at (σ.B.prof δ) 1
  have car := (σ.has_smul l).car
  have kf : ∀ γ, (σ.B.prof δ).KeepsAt 1 ((σ.B.prof γ).f 0) := fun γ =>
    (σ.B.compat γ δ).keepsF (finForm_eStar 1) (by simp) (e_ne_zero 0) (.inl (by simp))
  have kh : ∀ γ, (σ.B.prof δ).KeepsAt 1 ((σ.B.prof γ).h 0) := fun γ => (σ.B.compat γ δ).keepsAt_h _ zero_ne_one
  refine (keeps_symm h.opp_b_tgt o ?_ ?_).1
  · rw [← Φ.bl_box_smul_eq_b, degen_box_level _ car.keeps (smul_keepsAt_planeBarycenter Φ), h.bl, ← car.1]
    exact o.keeps_box (o.keeps_box (kf _) (kh _)) (o.keeps_smul (kf _) _)
  · rw [negB, degen_box_level _ car.keeps.symm h.l_keeps_u.symm, h.bq, ← car.2]
    exact o.keeps_box (o.keeps_box (kf _) (kh _)) (o.keeps_smul (kh _) _)
theorem b_keeps_member {G : Member σ.S.src.a} (hc : Compat σ.X G) (hG : Φ.KeptBy G 0) (hu : G.KeepsAt 1 u) :
    Fil.Keeps Φ.b (negB l u) (G.f 1) ∧ Fil.Keeps Φ.b (negB l u) (G.h 1) := by
  have hc' : Compat (l • σ.X) G := by simpa only [Member.one_smul] using hc.smul l 1
  have o := opp_at G 1
  exact keeps_symm h.opp_b o (Φ.keeps_b_far hc' (hG 2 le_rfl) 0).1
    (o.keeps_box hu (o.keeps_smul (hc'.keepsAt_h G zero_ne_one) _))
theorem b_keeps_of_pos {z : σ.S.src.M.F} (hf : ip z ((l • σ.X).f 0) = 0) (hh : ip z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ ip z Φ.bl) (h₂ : 0 ≤ ip z u) : Fil.Keeps Φ.b (negB l u) z ∧ 0 ≤ ip z (negB l u) := by
  have h₃ := coneInner_box_superadditive z Φ.bl ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := coneInner_box_superadditive z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.bl_box_smul_eq_b, coneInner_smul_right, hf, mul_zero, add_zero] at h₃
  rw [coneInner_smul_right, hh, mul_zero, add_zero] at h₄
  exact ⟨h.opp_b.keeps_of_le (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem d_line {T : Stage K (FinitaryGL p)} (E : Ext (σ.S.res (reidx p shE)) T)
    {c : EDegen (σ.S.src.a.comp (reidx p shE)) T.src.a} (hc : FiniteLengthSystem.IsGrAlong c.toDegen Φ.b (E.i.fil (negB l u)))
    (hd : ∀ x, ip (σ.S.d.fil x) (σ.S.d.fil Φ.b) ≤ ip x Φ.b →
      Fil.Keeps (σ.S.d.fil Φ.b) (σ.S.d.fil (negB l u)) (σ.S.d.fil x) → T.d.fil (c.fil x) = E.i'.fil (σ.S.d.fil x)) :
    T.d.fil (c.fil Φ.H₀ ⊞₂ E.i.fil (negB l u)) = E.i'.fil ((σ.B.prof (BoundedBorelProfile.const l).ceil).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.fibre_eq h.noAtom Φ
  have o := h.opp_b_tgt
  have kP := h.barycenter_keeps_profile (BoundedBorelProfile.const l).ceil
  have kH : Fil.Keeps (σ.S.d.fil Φ.b) (σ.S.d.fil (negB l u)) (σ.S.d.fil Φ.H₀) :=
    split ▸ o.keeps_box o.keeps_left kP
  have e₁ := hd _ prod.le kH
  have e₂ : T.d.fil (E.i.fil (negB l u)) = E.i'.fil (σ.S.d.fil (negB l u)) := E.comm _
  have coh : ip (T.d.fil (c.fil Φ.H₀)) (T.d.fil (E.i.fil (negB l u))) = ip (c.fil Φ.H₀) (E.i.fil (negB l u)) := by
    rw [e₁, e₂, EquivariantHom.fil, EquivariantHom.fil, inner_mapFiltration₂, o.inner_eq_neg_inner kH, prod]
    exact ((hc.opp.inner_eq_neg_inner (hc.keeps _)).trans (congrArg _ (hc.ip_eq _))).symm
  refine (degen_box T.d.toDegen coh.le).trans ?_
  change T.d.fil _ ⊞₂ T.d.fil _ = _
  rw [e₁, e₂, EquivariantHom.fil, EquivariantHom.fil, ← mapFiltration_box₂, split, box_comm (σ.S.d.fil Φ.b), o.box_cancel kP]
  rfl

theorem exists_half : ∃ (T : Stage K (FinitaryGL p)) (E : Ext (σ.S.res (reidx p shE)) T) (Q : Half T.src.a),
    (∀ v ≠ 0, T.d.fil (Q.F v) = E.i'.fil ((σ.B.prof (BoundedBorelProfile.const l).ceil).F (upV shE v))) ∧
    (p ^ 2 + 1) * nrm (Q.F (e p 0)) ^ 2 ≤ sR (fun s => Q.F (vecAt s)) ^ 2 ∧
    (∀ G, Compat σ.X G → Φ.KeptBy G 0 → G.KeepsAt 1 u → Q.KeptBy ((G.res shE).mapH E.i)) ∧
    ∀ z, ip z ((l • σ.X).f 0) = 0 → ip z ((l • σ.X).h 0) = 0 → 0 ≤ ip z Φ.H₀ → 0 ≤ ip z Φ.bl → 0 ≤ ip z u →
      0 ≤ ip (E.i.fil z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, same, hd⟩ :=
    exists_inAlong (σ.S.res (reidx p shE)) Φ.b (negB l u) h.opp_b_tgt Φ.b_fixed h.negB_fixed
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.exists_half σ.S.src.one (σ.fibre_eq h.noAtom Φ).1.le c hc fun g => by
    rw [← E.i.fil_act, Act.comp_fil, h.negB_fixed]
  refine ⟨T, E, Q, fun v hv => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_move hv
    rw [← Q.F_g g _ (e_ne_zero 0), T.d.fil_act, hQ, h.d_line E hc hd, ← E.i'.fil_act, Act.comp_fil, sh_f _ g 0]
  · obtain ⟨G', car, kept⟩ := hG G hK
    obtain ⟨kf, kh⟩ := h.b_keeps_member hc' hK hu
    have ef : c.fil ((G.res shE).f 0) = E.i.fil ((G.res shE).f 0) := same _ (by rwa [res_f])
    have eh : c.fil ((G.res shE).h 0) = E.i.fil ((G.res shE).h 0) := same _ (by rwa [res_h])
    rwa [Half.KeptBy, KeepsAt, KeepsAt, car.1, car.2, ef, eh] at kept
  · obtain ⟨kz, h₃⟩ := h.b_keeps_of_pos hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (coneInner_box_superadditive _ _ _)
    · rw [← same z kz]
      exact h₀.trans (inner_le_inner_degen c.toDegen _ _)
    · rwa [EquivariantHom.fil, EquivariantHom.fil, inner_mapFiltration₂]
end Link

end AbcFoundations.JetTheory.OnObject
