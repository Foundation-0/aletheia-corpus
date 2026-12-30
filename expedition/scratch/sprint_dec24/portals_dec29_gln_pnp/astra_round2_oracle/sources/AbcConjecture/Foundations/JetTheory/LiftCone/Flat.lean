module

public import AbcConjecture.Foundations.JetTheory.InvariantMember
public import AbcConjecture.Foundations.JetTheory.LiftCone.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard BandLaw LiftCone
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

section Profiles
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem IsBoundedBorelProfile.integrable (hγ : IsBoundedBorelProfile p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem IsBoundedBorelProfile.integral_sub_sq (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, IsBoundedBorelProfile p a → IsBoundedBorelProfile p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end Profiles

namespace Bands
variable {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
theorem F_zero {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_smul (IsBoundedBorelProfile.const 0) 0 hd
include hγ hγ'
theorem dist_band_sq_eq_integral {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_sub_sq B.m_supp hγ', dist_sq_eq, ← coneInner_self, ← coneInner_self, B.inner_lineBand_lineBand hγ hγ hd, B.inner_lineBand_lineBand hγ' hγ' hd,
    B.inner_lineBand_lineBand hγ hγ' hd]
private theorem F_assoc {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : FinForm p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.F_add hγ hγ' ne']
  refine (HCone.Par.assoc (B.opp hγ' hφ h₁) ?_ ?_).symm
  · rw [HCone.Par, B.inner_F_F_eq_zero_of_linearIndependent hγ hγ' hd, B.inner_F_H_eq_zero₂ hγ hγ' hφ ne h₀, add_zero]
  · rw [HCone.Par, B.inner_lineBand_lineBand hγ hγ' ne', B.inner_lineBand_hyperplaneBand hγ hγ' hφ h₁, add_neg_cancel]
end Bands

theorem LiftCone.indep_single_add (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : Vec p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem Bands.flat_le {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.sub hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p), Finsupp.single 1 1] := indep_single zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : Vec p), Finsupp.single 1 1] := by
    simpa using indep_single_add (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.m_supp] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, FinForm p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.F_congr hγ' (hγ.add hδ) split (by simp), B.F_assoc hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.F_assoc hγ hδ i₀ (fin 0) (by simp) (by simp), B.flatF hγ i₀]

namespace InvMember
variable [W.IsDense] (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {g : FinitaryGLZModPow p j}
def Perp (g : FinitaryGLZModPow p j) (y : O.T.N.F) : Prop :=
  ∀ i, HCone.Par (O.G' (fr g i)) (O.Gop g i) y ∧ ip (O.G' (fr g i)) y = 0
omit [W.IsDense] in
theorem gr_smul (c : ℝ≥0) (u : W.M.F) : O.gr (c • u) = c • O.gr u := O.T.gr_smul c u
include h hG
section FrameConeClosure
variable {u u' : W.M.F} (hu : u ∈ FrameConeClosure G g) (hu' : u' ∈ FrameConeClosure G g)
include hu hu'
theorem gr_box : O.gr (u ⊞₂ u') = O.gr u ⊞₂ O.gr u' := (gr_frameConeClosure h hG O.T hu hu').2.1
theorem inner_gr_gr : ip (O.gr u) (O.gr u') = ip u u' := (gr_frameConeClosure h hG O.T hu hu').2.2
theorem gr_dist : dist (O.gr u) (O.gr u') = dist u u' := (gr_frameConeClosure h hG O.T hu hu').1
theorem eq_of_gr (e : O.gr u = O.gr u') : u = u' := by
  rw [← dist_eq_zero, ← O.gr_dist h hG hu hu', e, dist_self]
end FrameConeClosure

omit O in
theorem inner_up_self {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    ip (G.up (j + 1) L) (G.up (j + 1) L) = j * wd η := by
  rw [coneInner_self, hG.nrm_sq h (hL.comp (balanced_red j.le_succ))]
omit O in
theorem inFrameCone_up (g : FinitaryGLZModPow p j) (i : ℕ) : InFrameCone G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (fE (fr g i))) :=
  have up := hG.read_up h j.le_succ
  inFrameCone_single h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using inner_up_self h hG hL
omit O in
theorem inFrameCone_varFiltration (g : FinitaryGLZModPow p j) (i : ℕ) : InFrameCone G g (Finsupp.single i (1 : ℝ≥0)) (FZ W (fE (fr g i))) :=
  inFrameCone_single h hG g i equivariant_varFiltration (by simpa using varFiltration_le_self) fun L hL => by
    simpa using (hG.read_up h j.le_succ).2.2.2.2.1 L hL
theorem inner_invMember_frame_self (g : FinitaryGLZModPow p j) (i : ℕ) : ip (O.G' (fr g i)) (O.G' (fr g i)) = j * wd η := by
  rw [O.inner_gr_gr h hG (inFrameCone_up h hG g i).mem (inFrameCone_up h hG g i).mem, inner_up_self h hG (uniform_form_frame g i)]

theorem perp_F (g : FinitaryGLZModPow p j) {γ} (hγ : IsBoundedBorelProfile p γ) {d} (hd : d ≠ 0) : O.Perp g (O.Z.F γ d) := fun i =>
  ⟨((O.opp_G h hG g i).1.keeps_iff _).1 (O.keeps_G h hG hγ g i hd).1,
    ((O.keptAll_G h hG (reduceVecModP_fr_ne g i)).orthogonal_and_keeps_profiles hγ).1 d hd⟩
theorem cone_perp (g : FinitaryGLZModPow p j) : IsCone {y | O.Perp g y} where
  zero i := ⟨par_zero _ _, coneInner_zero_right _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [coneInner_smul_right, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨HCone.Par.box (O.opp_G h hG g i).1 (hx i).1 (hy i).1, by
    rw [HCone.Par.inner_box_left_of_parallel (O.opp_G h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem prod_perp {y y' : O.T.N.F} (hy : O.Perp g y) (hy' : O.Perp g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (fr g 0) ⊞₂ b • O.G' (fr g 1)
    let x' := a' • O.G' (fr g 0) ⊞₂ b' • O.G' (fr g 1)
    ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (prod_cones (flat_pair _ _).isCone (O.cone_perp h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨opp, off⟩ := O.opp_G h hG g 1
  have kept := (opp.keeps_iff _).1 (off _ ((hG.read_up h j.le_succ).1.eqv.off_frBlk g one_ne_zero)).1
  rw [coneInner_comm, HCone.Par.inner_box_of_parallel (opp_smul opp b) ((HCone.Par.smul kept a).smul_left b) ((hy 1).1.smul_left b),
    coneInner_smul_right, coneInner_smul_right, coneInner_comm y, coneInner_comm y, (hy 0).2, (hy 1).2]
  simp
theorem prod_line {y y' : O.T.N.F} (hy : O.Perp g y) (hy' : O.Perp g y') (a a' : ℝ≥0) :
    ip (a • O.G' (fr g 0) ⊞₂ y) (a' • O.G' (fr g 0) ⊞₂ y') = a * a' * (j * wd η) + ip y y' ∧
    (a • O.G' (fr g 0) ⊞₂ y) ⊞₂ (a' • O.G' (fr g 0) ⊞₂ y') = (a + a') • O.G' (fr g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [coneInner_smul_smul, O.inner_invMember_frame_self h hG, smul_box_smul] using O.prod_perp h hG hy hy' a 0 a' 0
theorem prod_plane {y y' : O.T.N.F} (hy : O.Perp g y) (hy' : O.Perp g y') (a b : ℝ≥0) :
    (a • O.G' (fr g 0) ⊞₂ y) ⊞₂ (b • O.G' (fr g 1) ⊞₂ y') =
      (a • O.G' (fr g 0) ⊞₂ b • O.G' (fr g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.prod_perp h hG hy hy' a 0 0 b).2
end InvMember

end AbcFoundations.JetTheory
