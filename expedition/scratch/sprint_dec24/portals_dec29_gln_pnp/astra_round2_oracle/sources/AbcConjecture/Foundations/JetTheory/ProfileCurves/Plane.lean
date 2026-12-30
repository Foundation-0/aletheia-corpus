module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness
public import AbcConjecture.Foundations.Preliminaries.ConeSums.Center

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.ProfileCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}

section Curves
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem invFun_rat (v : OnePoint (ZMod p)) : Function.invFun (rat (K := Kb p) p) (rat p v) = v :=
  Function.leftInverse_invFun (rat p).injective v
theorem planeFiber_congr (h : ∀ v ∈ N, z v = z' v) : hR p N z s = hR p N z' s :=
  hInf_congr p _ _ _ _ (Finset.forall_mem_map.2 fun v hv => by simpa using h v hv)
theorem lipschitz_dist_planeFiber_le_sum : dist (hR p N z s) (hR p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (hInf_lip p _ _ _ _).trans_eq (by simp)
theorem strongFiber_zero_labels : hR p N (fun _ => (0 : M.F)) s = 0 := hInf_zero p _ _
theorem norm_strongFiber_eq (s') : nrm (hR p N z s) = nrm (hR p N z s') := hInf_nrm p _ _ _ _
variable {n n' : M.F} (hn : Fil.Opp n n') (hk : ∀ v ∈ N, Par n n' (z v))
include hn hk
theorem par_planeFiber : Par n n' (hR p N z s) :=
  (hn.keeps_iff _).1 (hInf_keeps p _ _ _ hn (Finset.forall_mem_map.2 fun v hv => by
    simpa using (hn.keeps_iff _).2 (hk v hv)))
theorem planeFiber_box_level (c : ℝ≥0) : hR p N (fun v => z v ⊞₂ c • n) s = hR p N z s ⊞₂ (N.card * c) • n := by
  have := hInf_keep p (N.map (rat p)) (fun v => z (Function.invFun (rat p) v)) (rat p s) hn
    (Finset.forall_mem_map.2 fun v hv => by simpa using (hn.keeps_iff _).2 (hk v hv)) fun _ => c
  simpa [hR] using this
end Curves

section Lines
variable {s t : OnePoint (ZMod p)}
theorem formAt_self (s : OnePoint (ZMod p)) : formAt s (vecAt s) = 0 := formAt_vecAt.2 rfl
theorem formAt_ne (h : s ≠ t) : formAt s (vecAt t) ≠ 0 := mt formAt_vecAt.1 h
theorem indep_vecAt (h : s ≠ t) : LinearIndependent (ZMod p) ![vecAt s, vecAt t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (formAt s) e
    have h₂ := congrArg (formAt t) e
    simp only [map_add, _root_.map_smul, formAt_self, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (formAt_ne h.symm), (mul_eq_zero.1 h₁).resolve_right (formAt_ne h)⟩
theorem indep_formAt (h : s ≠ t) : LinearIndependent (ZMod p) ![formAt s, formAt t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (vecAt s)
    have h₂ := LinearMap.congr_fun e (vecAt t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, formAt_self, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (formAt_ne h), (mul_eq_zero.1 h₁).resolve_right (formAt_ne h.symm)⟩
end Lines

variable (B : Bands p M)
abbrev lin (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (vecAt s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (formAt s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (eStar p 0) ⊞₂ B.H γ (eStar p 1)
def leg (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (lin B γ s ⊞₂ hyp B γ s)
abbrev inM (x : B.M₀.F) : M.F := FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) x
include B in
theorem mass_one : M.mass = 1 := by
  rw [← B.mass, FiniteLengthSystem.mass, FiniteLengthSystem.mass, ← B.lg Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem F_eq (d) : B.F γ d = inM B ((B.B.prof ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem H_eq (φ) : B.H γ φ = inM B ((B.B.prof ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem V_eq : V B γ = inM B (B.B.prof ⟨γ, hγ⟩).V := by rw [V, F_eq B hγ, F_eq B hγ, ← mapFiltration_box₂]; rfl
theorem V'_eq : V' B γ = inM B (B.B.prof ⟨γ, hγ⟩).V' := by rw [V', H_eq B hγ, H_eq B hγ, ← mapFiltration_box₂]; rfl
theorem leg_eq (s) : leg B γ s = inM B ((B.B.prof ⟨γ, hγ⟩).leg s) := by
  rw [leg, lin, hyp, F_eq B hγ, H_eq B hγ, ← mapFiltration_box₂, ← mapFiltration_smul₃]; rfl
theorem opp_V : Fil.Opp (V B γ) (V' B γ) := by
  rw [V_eq B hγ, V'_eq B hγ]
  exact (opp_mapFiltration_iff _ _).2 (Member.opp_V _)
theorem opp_leg (h : s ≠ t) : Fil.Opp (leg B γ s) (leg B γ t) := by
  rw [leg_eq B hγ, leg_eq B hγ]
  exact (opp_mapFiltration_iff _ _).2 (Member.leg_opp _ h)
theorem leg_box_V (s) : leg B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = lin B γ s ∧
    leg B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [leg_eq B hγ, V_eq B hγ, V'_eq B hγ, lin, hyp, F_eq B hγ, H_eq B hγ, ← mapFiltration_smul₃, ← mapFiltration_smul₃, ← mapFiltration_box₂,
    ← mapFiltration_box₂, (Member.leg_box_V _ s).1, (Member.leg_box_V _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem par_V (s) : Par (V B γ) (V' B γ) (leg B γ' s) ∧ Par (V B γ) (V' B γ) (lin B γ' s) ∧
    Par (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.compat ⟨γ', hγ'⟩ ⟨γ, hγ⟩).V_keeps_leg s
  simp only [Par, ← (opp_V B hγ).keeps_iff]
  rw [V_eq B hγ, V'_eq B hγ, leg_eq B hγ', lin, hyp, F_eq B hγ', H_eq B hγ']
  exact ⟨(keeps_mapFiltration_iff _ _).2 h.1, (keeps_mapFiltration_iff _ _).2 h.2.1, (keeps_mapFiltration_iff _ _).2 h.2.2⟩
theorem V_pair (h : s ≠ t) : V B γ = lin B γ s ⊞₂ lin B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := opp_V B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (box_comm _ _).trans o
  have legs : leg B γ s ⊞₂ leg B γ t = 0 := opp_leg B hγ h
  have ks := (par_V B hγ hγ s).1
  have kt := (par_V B hγ hγ t).1
  rw [← (leg_box_V B hγ s).1, ← (leg_box_V B hγ t).1, ← (leg_box_V B hγ s).2, ← (leg_box_V B hγ t).2,
    rig_box _ _ _ (Par.inner_box_left_of_parallel o ks kt), rig_box _ _ _ (Par.inner_box_left_of_parallel o' ks.symm kt.symm), legs]
  norm_num

section Products
open Classical
include hγ'
theorem inner_lin_lin_eq_ite_integral (s t) :
    ip (lin B γ s) (lin B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.inner_lineBand_lineBand hγ hγ' (vecAt_ne_zero s), B.inner_F_F_eq_zero_of_linearIndependent hγ hγ' (indep_vecAt h)]
theorem inner_lin_hyp_eq_ite_neg_integral (s t) :
    ip (lin B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.inner_F_H_eq_zero₂ hγ hγ' (finForm_formAt t) (vecAt_ne_zero s) (formAt_vecAt.2 h.symm),
    B.inner_lineBand_hyperplaneBand hγ hγ' (finForm_formAt t) (formAt_ne (Ne.symm h))]
theorem inner_hyp_hyp_eq_ite_integral (s t) :
    ip (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.inner_hyperplaneBand_hyperplaneBand hγ hγ' (finForm_formAt s),
    B.inner_H_H_eq_zero_of_linearIndependent hγ hγ' (finForm_formAt s) (finForm_formAt t) (indep_formAt h)]
theorem inner_lin_hyp_eq_zero_of_mul_eq_zero (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : ip (lin B γ s) (lin B γ' t) = 0 ∧
    ip (lin B γ s) (hyp B γ' t) = 0 ∧ ip (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [inner_lin_lin_eq_ite_integral B hγ hγ', inner_lin_hyp_eq_ite_neg_integral B hγ hγ', inner_hyp_hyp_eq_ite_integral B hγ hγ', this]
end Products

omit hγ in
def Pos (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ ip y (lin B γ s) ∧ 0 ≤ ip y (hyp B γ s)
variable {B} {y y' : M.F}
theorem pos_of_keptAll (h : B.KeptAll y) : Pos B γ y := fun s =>
  ⟨((h.orthogonal_and_keeps_profiles hγ).1 _ (vecAt_ne_zero s)).ge, ((h.orthogonal_and_keeps_profiles hγ).2.1 _ (finForm_formAt s)).ge⟩
include hγ' in
theorem pos_lin (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : Pos B γ' (lin B γ s) := fun t =>
  ⟨(inner_lin_hyp_eq_zero_of_mul_eq_zero B hγ hγ' h0 s t).1.ge, (inner_lin_hyp_eq_zero_of_mul_eq_zero B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem Pos.box (h : Pos B γ y) (h' : Pos B γ y') : Pos B γ (y ⊞₂ y') := fun s => by
  simp only [coneInner_comm (y ⊞₂ y')]
  exact ⟨inner_box_nonneg (coneInner_comm y _ ▸ (h s).1) (coneInner_comm y' _ ▸ (h' s).1),
    inner_box_nonneg (coneInner_comm y _ ▸ (h s).2) (coneInner_comm y' _ ▸ (h' s).2)⟩
theorem Pos.par_V (h : Pos B γ y) : Par (V B γ) (V' B γ) y := by
  have pair := V_pair B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine par_of_nonneg (opp_V B hγ) ?_ ?_
  · rw [pair.1]; exact inner_box_nonneg (h _).1 (h _).1
  · rw [pair.2]; exact inner_box_nonneg (h _).2 (h _).2
theorem Pos.par_lin (h : Pos B γ y) (hst : t ≠ s) : Par (lin B γ s) (hyp B γ t) y :=
  par_of_nonneg (B.opp hγ (finForm_formAt t) (formAt_ne hst)) (h s).1 (h t).2
theorem Pos.keeps_leg (h : Pos B γ y) (hst : s ≠ t) : Fil.Keeps (leg B γ s) (leg B γ t) y := by
  have pos : ∀ u, 0 ≤ ip y (leg B γ u) := fun u => by
    rw [leg, coneInner_smul_right]
    exact mul_nonneg (NNReal.coe_nonneg _) (inner_box_nonneg (h u).1 (h u).2)
  exact ((opp_leg B hγ hst).keeps_iff y).2 (par_of_nonneg (opp_leg B hγ hst) (pos s) (pos t))

theorem tripod {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    Tripod p fun v => leg B γ (Function.invFun (rat p) v) where
  opp s s' h := by simpa only [invFun_rat] using opp_leg B hγ h
  unstable₂ s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.unstable I ⟨γ, hγ⟩ (congrFun hI)).three B.mass T card s
    simp only [invFun_rat, leg_eq B hγ]
    rw [hInf_hom, ← three]
    congr 2
    ext v
    simp [T, rat]
theorem Pos.kept3_leg (h : Pos B γ y) : KeptByThreeGradings (fun v => leg B γ (Function.invFun (rat p) v)) y := by
  have h₀ : ((0 : Kb p) : OnePoint (Kb p)) = rat p (0 : ZMod p) := by simp [rat]
  have h₁ : ((1 : Kb p) : OnePoint (Kb p)) = rat p (1 : ZMod p) := by simp [rat]
  have h₂ : (OnePoint.infty : OnePoint (Kb p)) = rat p OnePoint.infty := by simp [rat]
  simp only [KeptByThreeGradings, h₀, h₁]
  rw [h₂]
  simp only [invFun_rat]
  exact ⟨h.keeps_leg hγ (by simp), h.keeps_leg hγ (by simp), h.keeps_leg hγ (by simp)⟩

omit hγ in
theorem box_level_comm {n n' : M.F} (hn : Fil.Opp n n') (hy : Par n n' y) (hy' : Par n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [box_comm _ y', box_comm y y', Par.assoc (opp_smul hn c) (hy'.smul_left c) (hy.smul_left c)]

theorem curve_of_constant_weight_band {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, Pos B γ (y v)) (s) :
    hR p N (fun v => ω • lin B γ v ⊞₂ y v) s =
      ((N.card * ω - deltaStar N ω) / 2) • V B γ ⊞₂ deltaStar N ω • lin B γ (phi N ω s) ⊞₂ hR p N y s := by
  have o := opp_V B hγ
  have kL := fun v => (par_V B hγ hγ v).1
  have ky := fun v hv => (hy v hv).par_V hγ
  have split : ∀ (c : ℝ≥0) v, c • lin B γ v = c • leg B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (leg_box_V B hγ v).1, smul_box, ← mul_smul, mul_one_div]
  have labels : ∀ v ∈ N, ω • lin B γ v ⊞₂ y v = ω • leg B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v hv => by
    rw [split, box_level_comm o ((kL v).smul ω) (ky v hv)]
  have S : hR p N (fun v => ω • leg B γ v ⊞₂ y v) s = deltaStar N ω • leg B γ (phi N ω s) ⊞₂ hR p N y s := by
    have := hInf_eq_of_tripod p (mass_one B) (tripod hγ hI) N (fun v => y (Function.invFun (rat p) v))
      (fun v hv => by simpa using (hy v hv).kept3_leg hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [invFun_rat, hR] using this
  have weights : deltaStar N ω / 2 + (N.card * ω - deltaStar N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using deltaStarWeighted_le N fun _ => ω), mul_div_assoc]
  rw [planeFiber_congr N s labels, planeFiber_box_level N s o fun v hv => Par.box o ((kL v).smul ω) (ky v hv), S,
    ← box_level_comm o ((kL _).smul _) (par_planeFiber N s o ky), split, box_comm (_ • V B γ), box_smul_smul, weights]

end AbcFoundations.JetTheory.ProfileCurves
