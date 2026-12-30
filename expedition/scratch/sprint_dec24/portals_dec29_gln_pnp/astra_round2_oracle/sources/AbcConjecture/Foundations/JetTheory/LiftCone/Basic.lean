module

public import AbcConjecture.Foundations.JetTheory.LiftCone.Defs
public import AbcConjecture.Foundations.JetTheory.LiftCone.Flat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

namespace LiftCone
variable [W.IsDense] {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
  {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L)
include hγ hL
theorem digitPoint_smul₂ (c : ℝ≥0) : dg D η l j (c * ϱ) (c • γ) L = c • dg D η l j ϱ γ L := by
  have prof := isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [dg, dg, ← (digitSum_add prof prof c hL).2.1]
  congr 1
  funext i μ
  simp only [levelDigitProfile, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem digitPoint_add₂ : dg D η l j (ϱ + ϱ') (γ + γ') L = dg D η l j ϱ γ L ⊞₂ dg D η l j ϱ' γ' L := by
  rw [dg, dg, dg, ← (digitSum_add (isBoundedBorelProfile_levelDigitProfile hγ) (isBoundedBorelProfile_levelDigitProfile hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [levelDigitProfile, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem dist_digitPoint_sq (h : Par p η l) :
    dist (dg D η l j ϱ γ L) (dg D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure₂ p := by
  have m := D.m_mass
  rw [D.m_log (by have := h.p7; omega)] at m
  have := m.1
  rw [hγ.integral_sub_sq m.2.1 hγ', dist_sq_eq, ← coneInner_self, ← coneInner_self, inner_digitPoint₂ h hγ hγ hL, inner_digitPoint₂ h hγ' hγ' hL,
    inner_digitPoint₂ h hγ hγ' hL]
  ring
end LiftCone

private theorem integral_sub_sq_congr {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [HCone X]
private theorem tendsto_inner_left (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => ip (x n) b) atTop (𝓝 (ip a b)) := by
  simpa only [Function.comp_def] using (continuous_coneInner.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendsto_box [Hadamard X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (continuous_box.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem near_of_tendsto {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, Near Ξ (x n) (y n)) : Near Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (dRay_nonneg _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := dRay_triangle Ξ a (x n) b
    have h₂ := dRay_triangle Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [dRay_le Ξ a (x n), dRay_le Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace InvMember
open BandLaw hiding digit_smul
open LiftCone
variable [W.IsDense] (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G)
include h hG
theorem lift_G : O.Lift 1 0 (G.up (j + 1)) where
  prof := IsBoundedBorelProfile.const 0
  isNormalPoint₂ := (hG.read_up h j.le_succ).1
  le := by simpa using (hG.read_up h j.le_succ).2.2.1
  innerGUp L hL := by simpa using inner_up_self h hG hL
  gr := by rw [O.Z.F_zero (by simp), one_smul, box_zero]
  near L hL := (hG.f_near h hL).2
theorem lift_f : O.Lift 1 1 (fOf G) where
  prof := IsBoundedBorelProfile.const 1
  isNormalPoint₂ := hG.f_normalPoint h
  le := by simpa using hG.f_le_F h
  innerGUp L hL := by simpa using (hG.inner_fOf_up_and_inner_Cp_up h hL).1
  gr := by rw [O.gr_f h hG (reduceVecModP_eA_ne 0), reduceVecModP_eA, one_smul]
  near L hL := (hG.f_near h hL).1
variable {O} {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : UniformVariablePoint W (j + 1)}
theorem Lift.gr_at (hq : O.Lift ϱ γ q) {a : AA p j} (ha : reduceVecModP a ≠ 0) :
    O.gr (q (fE a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceVecModP a) := by
  obtain ⟨g, rfl⟩ := exists_fr_zero ha
  have move : ∀ {x : UniformVariablePoint W (j + 1)}, Eqv x → O.T.b.fil g (O.gr (x (fE (eA 0)))) = O.gr (x (fE (fr g 0))) :=
    fun hx => by rw [O.T.b_fil, finitaryGLAction_fil, hx.rho_smul_apply_form g (reduceVecModP_eA_ne 0)]
  rw [← move hq.isNormalPoint₂.eqv, hq.gr, ← O.act_F h hG hq.prof g (reduceVecModP_eA_ne 0), reduceVecModP_eA, G',  G',
    ← move (O.lift_G h hG).isNormalPoint₂.eqv, Act.fil, mapFiltration_box₂, mapFiltration_smul₃]
  rfl
theorem Lift.inU (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (i : ℕ) : InFrameCone G g (Finsupp.single i ϱ) (q (fE (fr g i))) :=
  inFrameCone_single h hG g i hq.isNormalPoint₂.eqv hq.le hq.innerGUp
theorem Lift.inner_lift_eq (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') {L} (hL : Unif L) :
    ip (q L) (q' L) = ϱ * ϱ' * (j * wd η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure₂ p := by
  have d := reduceVecModP_fr_ne (1 : FinitaryGLZModPow p j) 0
  rw [hq.isNormalPoint₂.eqv.inner_eq_of_uniform hq'.isNormalPoint₂.eqv (uniform_of_reduceVecModP_ne_zero d) hL, ← O.inner_gr_gr h hG (hq.inU h hG 1 0).mem (hq'.inU h hG 1 0).mem,
    hq.gr_at h hG d, hq'.gr_at h hG d,
    (O.prod_line h hG (O.perp_F h hG 1 hq.prof d) (O.perp_F h hG 1 hq'.prof d) _ _).1,
    O.Z.inner_lineBand_lineBand hq.prof hq'.prof d, O.law h hG]
theorem Lift.dist_eq (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : Unif L) :
    dist (q L) (q' L) = dist (dg D η l j ϱ γ L) (dg D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, ← coneInner_self, ← coneInner_self, ← coneInner_self, ← coneInner_self,
    hq.inner_lift_eq h hG hq hL, hq'.inner_lift_eq h hG hq' hL, hq.inner_lift_eq h hG hq' hL, inner_digitPoint₂ h hq.prof hq.prof hL,
    inner_digitPoint₂ h hq'.prof hq'.prof hL, inner_digitPoint₂ h hq.prof hq'.prof hL]
theorem Lift.unique (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logMeasure₂ p] γ') {L} (hL : Unif L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_eq h hG hq' hL, ← sq_eq_zero_iff, dist_digitPoint_sq hq.prof hq'.prof hL h,
    integral_sub_sq_congr e]
theorem Lift.unit (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Unif L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : NameSampleSpace → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.isNormalPoint₂.eqv.comp (balanced_equiv _)
  have d := reduceVecModP_fr_ne (1 : FinitaryGLZModPow p j) 0
  obtain ⟨σ, rfl⟩ := (uniform_of_reduceVecModP_ne_zero d).conj hL
  refine (eqv σ _ (uniform_of_reduceVecModP_ne_zero d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.isNormalPoint₂.eqv σ _ (uniform_of_reduceVecModP_ne_zero d)))
  have hβ : dig p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (isUnit_iff_digit_zero_ne_zero _).1 β.isUnit
  have d' : reduceVecModP ((β : ZMod (p ^ (j + 1))) • fr (1 : FinitaryGLZModPow p j) 0) ≠ 0 := by
    rw [reduceVecModP_smul]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := exists_fr_zero d'
  have form : fE (fr g 0) = β.mulLeft ∘ fE (fr 1 0) := by rw [hg]; exact form_smul _ _ _
  have theta : Theta W ιE g (Finsupp.single 0 (ϱ : ℝ)) = Theta W ιE (1 : FinitaryGLZModPow p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [theta_one, theta_one, form]
    exact congrArg _ (varFiltration_congr (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (fr g 0) = O.G' (fr 1 0) := by
    rw [G', form]
    exact congrArg O.gr ((hG.read_up h j.le_succ).2.2.2.1 β _ (uniform_of_reduceVecModP_ne_zero d))
  beta_reduce
  rw [← form]
  refine O.eq_of_gr h hG ((hq.inU h hG g 0).congr h hG theta).mem (hq.inU h hG 1 0).mem ?_
  rw [hq.gr_at h hG (reduceVecModP_fr_ne g 0), hq.gr_at h hG d, unit, hg, reduceVecModP_smul, O.Z.F_unit hq.prof hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  prof := hq.prof.smul c
  isNormalPoint₂ := ⟨hq.isNormalPoint₂.eqv.smul c, fun E hE => (hq.isNormalPoint₂.inN E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  innerGUp L hL := by rw [coneInner_smul_left, hq.innerGUp L hL, NNReal.coe_mul, mul_assoc]
  gr := by rw [O.gr_smul, hq.gr, smul_box, mul_smul, O.Z.F_smul hq.prof c (by simp)]
  near L hL := by rw [digitPoint_smul₂ hq.prof hL, Near, dRay_smul, hq.near L hL, mul_zero]
private theorem Lift.near_box (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') {L} (hL : Unif L) :
    Near (ResidueFiltrationSum W (j + 1) L) (q L ⊞₂ q' L) (dg D η l j (ϱ + ϱ') (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.exists_is
  obtain ⟨opp, -, -, kept, -⟩ := xi_opp (D := D) hL hB
  rw [digitPoint_add₂ hq.prof hq'.prof hL]
  exact (near_inner_le_and_near_box opp (kept _ (isBoundedBorelProfile_levelDigitProfile hq.prof)) (kept _ (isBoundedBorelProfile_levelDigitProfile hq'.prof)) (hq.near L hL)
    (hq'.near L hL)).2 (by rw [hq.inner_lift_eq h hG hq' hL, ← dg, ← dg, inner_digitPoint₂ h hq.prof hq'.prof hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') : O.Lift (ϱ + ϱ') (γ + γ') fun E => q E ⊞₂ q' E := by
  have prof := hq.prof.add hq'.prof
  have eqv := hq.isNormalPoint₂.eqv.box hq'.isNormalPoint₂.eqv
  have inN : ∀ L, Unif L → InInvariantPolarCone (q L ⊞₂ q' L) := fun L hL => by
    simpa using (Near.dig hL (by have := h.p7; omega) (isBoundedBorelProfile_levelDigitProfile prof) (hq.near_box h hG hq' hL)).1 0
  have d := reduceVecModP_fr_ne (1 : FinitaryGLZModPow p j) 0
  have gr : O.gr (q (fE (fr 1 0)) ⊞₂ q' (fE (fr 1 0))) =
      (ϱ + ϱ') • O.G' (fr 1 0) ⊞₂ O.Z.F (γ + γ') (reduceVecModP (fr (1 : FinitaryGLZModPow p j) 0)) := by
    rw [O.gr_box h hG (hq.inU h hG 1 0).mem (hq'.inU h hG 1 0).mem, hq.gr_at h hG d, hq'.gr_at h hG d,
      (O.prod_line h hG (O.perp_F h hG 1 hq.prof d) (O.perp_F h hG 1 hq'.prof d) _ _).2,
      O.Z.F_add hq.prof hq'.prof d]
  refine ⟨prof, ⟨eqv, inN⟩, fun E E' hE => ?_, fun L hL => ?_, reduceVecModP_eA (p := p) (j := j) 0 ▸ gr,
    fun L hL => hq.near_box h hG hq' hL⟩
  ·
    have split : ∀ L, Unif (pair L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + ϱ') • FZ W E' =
        (q L ⊞₂ ϱ • FZ W E') ⊞₂ (q' L ⊞₂ ϱ' • FZ W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, Fix E' (c • FZ W E') := fun c => (cone_fix E').1.smul c _ (fix_varFiltration hL.snd.1)
      rw [(N_prod_var hL.indep (hq.isNormalPoint₂.inN L hL.fst) (hq'.isNormalPoint₂.inN L hL.fst) (inN L hL.fst) (hq.isNormalPoint₂.eqv.fix hL.fst)
        (hq'.isNormalPoint₂.eqv.fix hL.fst) (fix ϱ) (fix ϱ')).2.2, smul_box_smul]
    exact (split _ (hE.add_fun id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.inU h hG 1 0).box h hG (hq'.inU h hG 1 0)).mem
    have prod := (O.prod_line h hG (O.perp_F h hG 1 prof d) (O.cone_perp h hG 1).zero (ϱ + ϱ') 1).1
    rw [eqv.inner_eq_of_uniform (O.lift_G h hG).isNormalPoint₂.eqv (uniform_of_reduceVecModP_ne_zero d) hL, ← O.inner_gr_gr h hG mem (inFrameCone_up h hG 1 0).mem, gr]
    simpa using prod
theorem exists_lift_lim {γs : ℕ → ℝ → ℝ≥0} {qs : ℕ → UniformVariablePoint W (j + 1)} (hq : ∀ n, O.Lift ϱ (γs n) (qs n))
    (hγ : IsBoundedBorelProfile p γ) (e : Tendsto (fun n => ∫ μ, ((γs n μ : ℝ) - γ μ) ^ 2 ∂logMeasure₂ p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dgs : ∀ L, Unif L → Tendsto (fun n => dg D η l j ϱ (γs n) L) atTop (𝓝 (dg D η l j ϱ γ L)) :=
    fun L hL => tendsto_of_dist_sq e fun n => dist_digitPoint_sq (hq n).prof hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : UniformVariablePoint W (j + 1), ∀ L, Unif L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (dgs L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).dist_eq h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).isNormalPoint₂.eqv g E hE] using lim _ (hE.variableMap₃ g)
  · exact isClosed_inInvariantPolarCone.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).isNormalPoint₂.inN E hE)
  · refine tendsto_nhds_unique (tendsto_box (lim _ (hE.add_fun id).fst) tendsto_const_nhds) ?_
    exact (tendsto_box (lim E hE.fst) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendsto_inner_left (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).innerGUp L hL).symm
  · refine tendsto_nhds_unique (((degen_lip O.T.gr).continuous.tendsto _).comp (lim _ (uniform_form_basis 0))) ?_
    refine (tendsto_box tendsto_const_nhds (tendsto_of_dist_sq e fun n => ?_)).congr fun n => (hq n).gr.symm
    rw [O.Z.dist_band_sq_eq_integral (hq n).prof hγ (by simp), O.law h hG]
  · exact near_of_tendsto (lim L hL) (dgs L hL) fun n => (hq n).near L hL
theorem Lift.mass (hq : O.Lift ϱ γ q) {L} (hL : Unif L) :
    ip (FZ W L) (q L) = ϱ * (j * wd η) + ∫ μ, (γ μ : ℝ) ∂logMeasure₂ p := by
  have d := reduceVecModP_fr_ne (1 : FinitaryGLZModPow p j) 0
  have up := hG.read_up h j.le_succ
  have is := frBlk_is (1 : FinitaryGLZModPow p j) 0
  have low : ∀ u ∈ FrameConeClosure G 1, ϱ * ip u (G.up (j + 1) (fE (fr 1 0))) +
      ip (O.gr u) (O.Z.F γ (reduceVecModP (fr (1 : FinitaryGLZModPow p j) 0))) ≤ ip u (q (fE (fr 1 0))) := fun u hu => by
    rw [← O.inner_gr_gr h hG hu (hq.inU h hG 1 0).mem, ← O.inner_gr_gr h hG hu (inFrameCone_up h hG 1 0).mem, hq.gr_at h hG d,
      ← coneInner_smul_right]
    exact coneInner_box_superadditive _ _ _
  have top := low _ (inFrameCone_varFiltration h hG 1 0).mem
  have neg := low _ (theta_neg (W := W) (1 : FinitaryGLZModPow p j) 0 ▸ (inFrameCone_theta h hG 1 _).mem)
  have opp := (frBlk ιE (1 : FinitaryGLZModPow p j) 0).opp (W := W)
  have kept := (opp.keeps_iff _).1 (Blk.keeps_on ((up.1.eqv.fix (uniform_of_reduceVecModP_ne_zero d)).on is.ge))
  have le := opp.ip_add_ip_nonpos (q (fE (fr 1 0)))
  obtain ⟨m₁, m₂⟩ := O.mass h hG hq.prof 1 0 0
  have mG := up.2.2.2.2.1 _ (uniform_of_reduceVecModP_ne_zero d)
  rw [ite_eq_left rfl, O.law h hG] at m₁ m₂
  rw [is.top] at m₁ kept le
  rw [coneInner_comm (G.up _ _), coneInner_comm (G.up _ _), mG] at kept
  rw [coneInner_comm (q _), coneInner_comm (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right kept] at neg
  rw [equivariant_varFiltration.inner_eq_of_uniform hq.isNormalPoint₂.eqv (uniform_of_reduceVecModP_ne_zero d) hL]
  linarith
end InvMember

end AbcFoundations.JetTheory
