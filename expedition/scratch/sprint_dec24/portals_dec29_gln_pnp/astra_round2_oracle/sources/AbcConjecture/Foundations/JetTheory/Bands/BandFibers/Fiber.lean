module

public import AbcConjecture.Foundations.JetTheory.Bands.BandFibers.ProfileLevels
public import AbcConjecture.Foundations.JetTheory.Bands.Plane
public import AbcConjecture.Foundations.JetTheory.Bands.Descent
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.PreservingGradings
import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.ShiftedLabels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.BandFibers
open HCone Hadamard Member FlatFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N} {d : EDegen a b} {X Y : Member a}
  {X' : Member b} (Φ : Fib Y 0) {B : BandSystem X'} {γ : BoundedBorelProfile (p := p)}

theorem fil_eq_box_smul_of_carries {Y' : Member b} (hY : d.Carries Y Y') :
    d.fil Φ.bl = d.fil Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := degen_keeps d.toDegen hY.keeps (Fib.KeptBy.keeps_b Φ Φ.kept).1
  rw [hY.2, Fib.bl, EDegen.fil, EDegen.fil, EDegen.fil, degen_box, degen_smul]
  rw [degen_smul, coneInner_smul_right, coneInner_smul_right, h.2.2]
theorem fil_sig {Y' : Member b} (hY : d.Carries Y Y') :
    d.fil Φ.sig = d.fil Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := V_carries hY
  have opp : Fil.Opp (d.fil Y.V) (d.fil Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.opp_V
  have h := degen_keeps d.toDegen opp Φ.keeps_V.1
  rw [← h₂, Fib.sig, EDegen.fil, EDegen.fil, EDegen.fil, degen_box, degen_smul]
  rw [degen_smul, coneInner_smul_right, coneInner_smul_right, h.2.2]

variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1)
include hN in
theorem perp_b (hX : d.Carries X X') (hK : Φ.KeptBy X 0) (B : BandSystem X') (i : ℕ) :
    Perp B (i + 1) (d.fil Φ.b) := fun δ => by
  have far := fun t => (B.res hN shE).keeps hN ((d.fil Φ.b).step t) (fun v φ hφ hv => by
    have opp := opp_up X' hφ hv
    change Fil.KeepsSub (X'.F (upV shE v)) (X'.H (upF shE φ)) _
    rw [hX.F (up_ne_zero shE (ne_zero_of_form hv)), hX.H (hφ.upF shE)] at opp ⊢
    exact (degen_keeps d.toDegen opp ((hK.keeps_b Φ).2 v φ hφ hv).1).1 t) δ (e p i) (eStar p i)
    (finForm_eStar i) (by simp)
  simp only [B.res_profile_eq_res, res_f, res_h, succEmbedding_apply] at far
  exact ⟨fun t => by rw [Fil.KeepsSub, (far t).1, (far t).2, add_zero],
    Squeeze.inner_eq_zero_of_steps (fun t => (far t).1) (mean_F _ (e_ne_zero _))⟩

include hM in
theorem fil_H₀ {P : N.F} (h0 : ip (d.fil Φ.b) P = 0) (h₁ : nrm P ^ 2 ≤ ip (d.fil Φ.H₀) P)
    (h₂ : nrm P ^ 2 = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    nrm Φ.bl ^ 2 = Y.S ^ 2 / 2 ∧ d.fil Φ.H₀ = d.fil Φ.b ⊞₂ P ∧ ip (d.fil Φ.H₀) (d.fil Φ.b) = ip Φ.H₀ Φ.b := by
  have hH : nrm (d.fil Φ.H₀) ^ 2 = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [EDegen.fil, degen_nrm, Φ.nrm_H₀_sq, theta_eq hM]
  have hw : nrm (d.fil Φ.b ⊞₂ P) ^ 2 = nrm Φ.b ^ 2 + nrm P ^ 2 := by
    rw [nrm_box_sq, h0, EDegen.fil, degen_nrm, mul_zero, add_zero]
  have hb : ip Φ.H₀ Φ.b = nrm Φ.b ^ 2 := inner_fiber_barycenter Φ (e_ne_zero 0)
  have h₃ : ip Φ.H₀ Φ.b ≤ ip (d.fil Φ.H₀) (d.fil Φ.b) := inner_le_inner_degen _ _ _
  have h₄ := coneInner_box_superadditive (d.fil Φ.H₀) (d.fil Φ.b) P
  have h₅ := Φ.nrm_b_sq
  have h₆ := Φ.le_norm_planeBarycenter_sq hM
  have eq : d.fil Φ.H₀ = d.fil Φ.b ⊞₂ P := eq_of_norm_sq_le_inner₃ (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, coneInner_self] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem regroup {u : N.F} (h₁ : Perp B 1 u) :
    u ⊞₂ (B.prof γ.ceil).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.prof γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.prof γ).h 0 ⊞₂ B.lev γ.omP γ.omM 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (perp_h B γ zero_ne_one).smul t
  have o := (opp_at (B.prof γ) 1).symm
  have oP := opp_at (B.prof γ.ceil) 1
  have kP := o.smul_keeps (keepsAt_f' (B.compat γ.ceil γ) 1 1).symm t
  have keeps : ∀ {v}, Perp B 1 v → _ := fun h => o.smul_keeps (h γ).1.symm t
  rw [← ceil_box, V', smul_box, ← (o.smul t).box_assoc ((o.smul t).keeps_box (keeps h₁) kP) (keeps hl),
    ← (o.smul t).box_assoc (keeps (h₁.box hl)) kP, box_comm _ (t • (B.prof γ).h 0),
    ← oP.box_assoc (hl _).1 (h₁ _).1, box_comm (t • (B.prof γ).h 0)]

include hM hN in
theorem fibre_eq (hX : d.Carries X X') (hK : Φ.KeptBy X 0) (hγ : d.Carries Y (B.prof γ))
    (h₁ : nrm ((B.prof γ.ceil).f 1) ^ 2 ≤ ip (d.fil Φ.H₀) ((B.prof γ.ceil).f 1))
    (h₂ : nrm ((B.prof γ.ceil).f 1) ^ 2 = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    nrm Φ.bl ^ 2 = Y.S ^ 2 / 2 ∧ d.fil Φ.H₀ = d.fil Φ.b ⊞₂ (B.prof γ.ceil).f 1 ∧
      ip (d.fil Φ.H₀) (d.fil Φ.b) = ip Φ.H₀ Φ.b ∧ d.fil Φ.sig = d.fil Φ.bl ⊞₂ B.lev γ.omP γ.omM 1 ∧
      ∀ δ i, 1 ≤ i → (B.prof δ).KeepsAt i (d.fil Φ.bl) ∧ ip (d.fil Φ.bl) ((B.prof δ).f i) = 0 := by
  have hb := perp_b Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := fil_H₀ Φ hM (hb 0 γ.ceil).2 h₁ h₂
  have e₄ := fil_eq_box_smul_of_carries Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [fil_sig Φ hγ, e₂, e₄, regroup (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((perp_h B γ (Nat.succ_ne_zero i).symm).smul _) δ

end AbcFoundations.JetTheory.BandFibers
