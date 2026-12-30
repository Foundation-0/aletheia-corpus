module

public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze
public import AbcConjecture.Foundations.JetTheory.Bands.FiberComparisons
public import AbcConjecture.Foundations.JetTheory.Bands.UltrapowerLimits
import AbcConjecture.Foundations.JetTheory.Bands.BandFibers.CommutingMembers
import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.ProfileBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open Member BandFibers FlatFamily
theorem exists_link (S : Stage K (FinitaryGL p)) {X : Member S.src.a} {X' : Member S.tgt.a} (hX : S.d.Carries X X')
    (z : S.tgt.M.F) (hz : Fil.Keeps X'.V X'.V' z) :
    ∃ (T : Stage K (FinitaryGL p)) (E : Ext S T) (Φ : Fib (X.mapH E.i) 0) (Ψ : Fib (X.mapH E.i).dual 0), Φ.Good E.i ∧
      ip (T.d.fil (T.src.a.fil (finitarySwap p 0 1) Ψ.sig)) (E.i'.fil z) ≤ ip (T.d.fil Φ.sig) (E.i'.fil z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    exists_fib_offset S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_stageUltrapower (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨tΦ, eΦ⟩, -, pos', var'⟩ := Fib.exists_lim E hε Φ
  obtain ⟨Ψ₁, -, ⟨tΨ, eΨ⟩, -⟩ := Fib.exists_lim (E.res (tau p)) (X := X.dual) hε Ψ
  obtain ⟨Ψ', eΨ', -⟩ := exists_cast (mapEquivariant_dual E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', Ψ', ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have tΨ' : Tight (Ultrafilter.of atTop) fun n => S.src.a.fil (finitarySwap p 0 1) (Ψ n).sig :=
    tΨ.of_law fun n => by rw [Act.fil, FiniteLengthSystem.mapFiltration₂, Fil.law_mapVal]
  have lim : ∀ {x : ℕ → S.src.M.F}, Tight (Ultrafilter.of atTop) x → Tendsto (fun n => ip (S.d.fil (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (ip (T.d.fil (E.U.lim x)) (E.i'.fil z))) := fun hx => by
    rw [E.d_lim hx, E.i'_fil]
    exact E.U'.tendsto_inner_ultralimit (fun _ => S.tgt.one) (hx.of_law fun n => degen_law _ _) (Tight.const z)
  have h := le_of_tendsto_of_tendsto' ((lim tΨ').sub hε) (lim tΦ) le
  rwa [sub_zero, ← E.act_lim _ tΨ, ← eΦ, ← show Ψ'.sig = E.U.lim _ from eΨ'.trans eΨ] at h
namespace BandedDegeneration
variable (σ : BandedDegeneration K p)
theorem S_sq {Y γ} (h : σ.Has Y γ) : Y.S ^ 2 = γ.profileDefectIntegral σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := exists_link σ.S h.car 0
    (((σ.B.prof γ).opp_V.keeps_iff _).2 (by rw [coneInner_zero_left, coneInner_zero_left, add_zero]))
  have h₁ := (σ.push E).squeeze (h.push E) Φ
    (defect_of_keepsAt (keepsAt_two (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [S_mapEquivariant σ.S.src.one, BandSystem.map_m] at h₁
private theorem fil_bl_eq_lev_const {l : ℝ≥0} (hl : NoAtom p σ.B.m l) (Φ : Fib (l • σ.X) 0) (Ψ : Fib (l • σ.dual.X) 0)
    (h : ip (σ.S.d.fil (σ.S.src.a.fil (finitarySwap p 0 1) Ψ.sig)) (σ.B.lev (BoundedBorelProfile.const l).omM (BoundedBorelProfile.const l).omP 0) ≤
      ip (σ.S.d.fil Φ.sig) (σ.B.lev (BoundedBorelProfile.const l).omM (BoundedBorelProfile.const l).omP 0)) :
    σ.S.d.fil Φ.bl = σ.B.lev (BoundedBorelProfile.const l).omM (BoundedBorelProfile.const l).omP 0 := by
  set γ : BoundedBorelProfile (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.fibre_eq hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.dual.fibre_eq (by rwa [BandSystem.dual_m]) Ψ
  have flip : ∀ δ δ', σ.dual.B.lev δ δ' 1 = σ.B.lev δ' δ 1 := fun δ δ' => by
    rw [BandSystem.lev, BandSystem.dual_profile_eq_dual, BandSystem.dual_profile_eq_dual, dual_f, dual_h, box_comm, BandSystem.lev]
  have h₁ : ip (σ.S.d.fil Ψ.bl) (σ.B.lev γ.omM γ.omP 1) = 0 :=
    flip _ _ ▸ (Perp.lev (fun δ => k₂ δ 1 le_rfl) γ.omP γ.omM).2
  have h₂ : nrm (σ.B.lev γ.omM γ.omP 0) ^ 2 ≤
      ip (σ.S.d.fil (σ.S.src.a.fil (finitarySwap p 0 1) Ψ.sig)) (σ.B.lev γ.omM γ.omP 0) := by
    rw [σ.S.d.fil_act, ← act_lev, inner_act_act, act_nrm, show σ.S.d.fil Ψ.sig = _ from e₂, flip, coneInner_comm, ← coneInner_self]
    exact (zero_add _).ge.trans ((add_le_add_left ((coneInner_comm _ _).trans h₁).ge _).trans (coneInner_box_superadditive _ _ _))
  obtain ⟨k₃, h₃⟩ := (perp_lev σ.B γ.omM γ.omP zero_ne_one).lev γ.omP γ.omM
  rw [e₁, coneInner_comm (_ ⊞₂ _), (σ.B.lev_opp _ _ 1).inner_box_of_keeps (Perp.lev (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    coneInner_comm _ (σ.S.d.fil Φ.bl)] at h
  refine eq_of_norm_sq_le_inner₃ (le_of_eq ?_) (h₂.trans h)
  rw [EDegen.fil, degen_nrm, n₁, σ.S_sq (σ.has_smul l), ← (σ.B.lev_opp _ _ 0).nrm_eq,
    σ.B.norm_lev_defect_sq σ.S.tgt.one]
theorem exists_fib_lev {l : ℝ≥0} (hl : NoAtom p σ.B.m l) :
    ∃ (T : Stage K (FinitaryGL p)) (E : Ext σ.S T) (Φ : Fib ((l • σ.X).mapH E.i) 0), Φ.Good E.i ∧
      T.d.fil Φ.bl = (σ.push E).B.lev (BoundedBorelProfile.const l).omM (BoundedBorelProfile.const l).omP 0 := by
  set γ : BoundedBorelProfile (p := p) := .const l
  have keep := fun δ => (σ.B.compat δ γ).V_keeps_leg
  have hz : Fil.Keeps (σ.B.prof γ).V (σ.B.prof γ).V' (σ.B.lev γ.omM γ.omP 0) := (σ.B.prof γ).opp_V.keeps_box
    (by simpa only [Squeeze.vecAt_zero] using (keep γ.omM (0 : ZMod p)).2.1) (keep γ.omP OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := exists_link σ.S (σ.has_smul l).car _ hz
  obtain ⟨Φ', sΦ, bΦ⟩ := exists_cast (mapEquivariant_smul E.i l σ.X) Φ
  obtain ⟨Ψ', sΨ, -⟩ := exists_cast ((congrArg Member.dual (mapEquivariant_smul E.i l σ.X)).trans (smul_dual l _)) Ψ
  have lev : (σ.push E).B.lev γ.omM γ.omP 0 = E.i'.fil (σ.B.lev γ.omM γ.omP 0) := by
    rw [BandSystem.lev, BandSystem.map_profile_eq_mapH, BandSystem.map_profile_eq_mapH]
    exact (mapFiltration_box₂ _ _ _ _).symm
  refine ⟨T, E, Φ, good, bΦ ▸ (σ.push E).fil_bl_eq_lev_const (by rwa [BandSystem.map_m]) Φ' Ψ' ?_⟩
  rwa [lev, sΦ, sΨ]
private theorem exists_near {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.Has G γ) {C : ℝ≥0} (hG : MemberLe G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, IsSum (l • σ.X) (ε • G) Y₁ ∧ IsSum (ε • G) Y₂ (l • σ.X) ∧
      σ.Has Y₁ ((BoundedBorelProfile.const l).add (γ.smul ε)) ∧ σ.Has Y₂ ((BoundedBorelProfile.const l).tsub (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := Squeeze.exists_bound γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : Compat (ε • G) σ.X := by simpa only [Member.one_smul] using h.compat.symm.smul ε 1
  have cX := (σ.has_smul l).compat.symm
  have c := h.compat.smul l ε
  have carG : σ.S.d.Carries (ε • G) (σ.B.prof (γ.smul ε)) := (h.car.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [Member.smul_smul] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (le_smul σ.X h₁) c.symm
  exact ⟨_, Y₂, isSum_box c, s₂, ⟨((isSum_box c).compat cX cG).symm,
      (σ.has_smul l).car.sum carG (isSum_box c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.compat_of_isSum_right cG cX).symm,
    carG.diff (σ.has_smul l).car s₂ (Squeeze.isSum_of_Ico σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem keptBy {l : ℝ≥0} (hl : NoAtom p σ.B.m l) {G γ} (h : σ.Has G γ) {C : ℝ≥0} (hG : MemberLe G (C • σ.X))
    {N : FiniteLengthSystem.{0} K} {a' : Act (FinitaryGL p) N} (i : EquivariantHom σ.S.src.a a') (Φ : Fib ((l • σ.X).mapH i) 0) (hΦ : Φ.Good i) :
    Φ.KeptBy (G.mapH i) 0 := by
  have := σ.B.fin
  have hN : N.mass = 1 := (degen_mass i.degen.toDegen).trans σ.S.src.one
  have c : Compat (G.mapH i) ((l • σ.X).mapH i) :=
    (compat_mapEquivariant_iff i).2 (by simpa only [Member.one_smul] using h.compat.symm.smul 1 l)
  have h₀ : defect ((G.mapH i).f 0) ((G.mapH i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (nonpos_of_second_diff (D := 4 * ((p + 1) * nrm ((G.mapH i).f 0)) ^ 2)
      (profileDefectIntegral_second_diff σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.exists_near hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := second_diff_le hN (isSum_mapEquivariant s₁ i) (isSum_mapEquivariant s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [S_mapEquivariant σ.S.src.one, S_mapEquivariant σ.S.src.one, S_mapEquivariant σ.S.src.one, σ.S_sq h₁, σ.S_sq h₂, σ.S_sq (σ.has_smul l),
      mapEquivariant_smul i ε, defect, f, Member.h, smul_F, smul_H, coneInner_smul_right, coneInner_smul_right, nrm_smul] at le
    rw [defect]
    linarith
  have hV : Fil.Keeps (G.mapH i).V (G.mapH i).V' Φ.H₀ :=
    V_keeps c ((V_and_opposite_mapEquivariant G i).1 ▸ hΦ.1 _) ((V_and_opposite_mapEquivariant G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact defect_of_keepsAt (keepsAt_one ((opp_at _ 0).keeps_of_le (neg_nonpos.1 h₀)) hV)
  · exact defect_of_keepsAt (keepsAt_two c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end BandedDegeneration

end AbcFoundations.JetTheory
