/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Tasks
public import OAI.NumberTheory.RankCircuits.XL.Modularity
public import OAI.NumberTheory.HeckeWeil.E1.Hadamard
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Atlas
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.EulerLog
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Zeta
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence

/-!
# Analytic input to packet energy

From the seed arithmetic, modularity and rational zeta inputs.
The completed function used here is a particular Mellin completion;
we use the Mellin description for growth.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

namespace Elliptic

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.XL.Classic
open Cadence

section Growth

open Real MeasureTheory

lemma growth_right (f : ℝ → ℂ) {d K : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K)
    (hf : ∀ᶠ x in atTop, ‖f x‖ ≤ K * exp (-d*x))
    (hn : mellin f 0 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re →
      ‖mellin f (s+1)‖ ≤ exp (C + ε * ‖s‖^2) := by
  have hx : ∀ᶠ x : ℝ in atTop, (log x)^2 / (4*ε) ≤ d/2*x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).bound
      (by positivity : 0 < 4*ε*(d/2)), eventually_ge_atTop 0] with x hx hx'
    norm_num [Real.norm_eq_abs, abs_of_nonneg hx'] at hx
    rw [div_le_iff₀ (by positivity)]
    linarith

  obtain ⟨X,hX⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (hf.and hx))
  have hXp := (hX X le_rfl).1
  let G (x : ℝ) := (x:ℂ)^(0-1:ℂ) • f x
  have hG : IntegrableOn G (Ioi 0) := by
    by_contra h
    exact hn (integral_undef h)
  let D := exp ((log X)^2 / (4*ε))
  let g (x : ℝ) := D * X * ‖G x‖ + K * exp (-(d/2)*x)
  have hg : IntegrableOn g (Ioi 0) :=
    (hG.norm.const_mul _).add ((integrableOn_exp_mul_Ioi
      (show -(d/2)<0 by linarith) _).const_mul _)
  have hD : 0 < D := exp_pos _
  refine ⟨∫ x in Ioi (0:ℝ), g x, fun s hs => ?_⟩
  rw [exp_add]
  have le_exp (a : ℝ) : a ≤ exp a := by linarith [add_one_le_exp a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp _) (exp_pos _).le)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mem_Ioi] at hx
  rw [norm_smul, add_sub_cancel_right,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, rpow_def_of_pos hx]

  have young (L : ℝ) :
      exp (L*s.re) ≤ exp (L^2/(4*ε)) * exp (ε*‖s‖^2) := by
    rw [← exp_add, exp_le_exp]
    have hle : ε*s.re^2 ≤ ε*‖s‖^2 := by gcongr; exact Complex.re_le_norm _
    refine le_trans ?_ (add_le_add le_rfl hle)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L - 2*ε*s.re)]
  unfold g
  rw [add_mul]
  rcases le_total x X with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hf' : ‖f x‖ ≤ X * ‖G x‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      simp [G, Complex.cpow_neg, abs_of_pos hx, hx.ne']
    have hey : exp (log x * s.re) ≤ D * exp (ε*‖s‖^2) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (log_le_log hx h) hs)).trans (young _)
    refine (mul_le_mul hey hf' (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨-,hb,hb'⟩ := hX x h
    have hey : exp (log x * s.re) ≤ exp (d/2*x) * exp (ε*‖s‖^2) :=
      (young _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb') (exp_pos _).le)
    refine (mul_le_mul hey hb (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show -(d/2)*x = d/2*x + -d*x by ring, exp_add]
    ring

lemma growth {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hn : completed f 0 ≠ 0)
    (hsym : ∀ s, ‖completed f (2-s)‖ = ‖completed f s‖) :
    _root_.OAI.NumberTheory.HeckeWeil.E1.SmallGrowth (fun s => completed f (s+1)) := by
  obtain ⟨c,hc,h⟩ := CuspFormClass.exp_decay_atImInfty' f
  have hN := NeZero.pos N
  have hd : 0 < √N := by positivity
  obtain ⟨K,hK,hb⟩ := (h.comp_tendsto (ray_top hd)).exists_pos
  have hf : ∀ᶠ x in atTop, ‖f (ray (√N) x)‖ ≤ K * exp (-(c / √N) * x) := by
    filter_upwards [eventually_gt_atTop 0, hb.bound] with x hx h
    simpa only [Function.comp_apply, ray_im hd hx, show -c * (x / √N) = -(c / √N) * x by ring,
      Real.norm_of_nonneg (exp_pos _).le] using h
  intro ε he
  obtain ⟨C,hC⟩ := growth_right _ (div_pos hc hd) hK.le hf hn he
  refine ⟨C, fun s => ?_⟩
  rcases le_total 0 s.re with hs|hs
  · exact hC s hs
  · rw [← hsym, show 2-(s+1) = -s+1 by ring, ← norm_neg s]
    exact hC (-s) (by simpa)

end Growth

lemma unique {E : WeierstrassCurve ℚ} {L Q : ℂ → ℂ}
    (hL : IsLFunction E L) (hQ : IsLFunction E Q) : L = Q := by
  have hu : L =ᶠ[𝓝 (2:ℂ)] Q := by
    filter_upwards [(DirSeries.half_open (3/2)).mem_nhds
      (show 3/2 < (2:ℂ).re by norm_num)] with s hs
    exact (hL.2 s hs).unique (hQ.2 s hs)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hL.1.analyticAt z)
    (fun z _ => hQ.1.analyticAt z) hu

open Complex

def factor (c z : ℂ) : ℂ := exp (c*z) * Gamma z

lemma factor_jet (c : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Zeta.Jet (factor c) (c + digamma z) z := by
  have hd := differentiableAt_Gamma z fun m e => by
    rw [e, neg_re, natCast_re] at hz
    exact (neg_nonpos.mpr (Nat.cast_nonneg m)).not_gt hz
  exact (Zeta.Jet.of_exp (((hasDerivAt_id' z).const_mul c).congr_deriv (mul_one _))).mul
    (Zeta.Jet.of_deriv hd.hasDerivAt (Gamma_ne_zero_of_re_pos hz))

/-- Reflection and nonvanishing on the right locate every zero of this Mellin
transform. Its gamma factor preserves the central order. -/
lemma complete {N : ℕ} [NeZero N] {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2}
    (hd : Differentiable ℂ (completed f)) {w : ℂ} (hw : w = 1 ∨ w = -1)
    (hf : ∀ s, completed f (2 - s) = w * completed f s)
    (hn : ∀ s : ℂ, 1 < s.re → plain f s ≠ 0)
    {a : ℕ} (ho : analyticOrderAt (plain f) 1 = (a : ℕ∞)) {T : Table}
    (ht : ∀ s : ℂ, 1/2 < s.re → plain f (s+1) ≠ 0 ∧ logDeriv (plain f) (s+1) = -T.tone s) :
    Completion T 0 a := by
  let c := -log ((2*Real.pi / Real.sqrt N : ℝ) : ℂ)
  have norm (z : ℂ) (hz : 0 < z.re) : completed f =ᶠ[𝓝 z] factor c * plain f := by
    filter_upwards [(DirSeries.half_open 0).mem_nhds hz] with s hs
    rw [Pi.mul_apply, plain_complete hs, factor, scale,
      cpow_def_of_ne_zero (Cadence.nz N), mul_neg, neg_mul]
  have right {z : ℂ} (h : 1 < z.re) : completed f z ≠ 0 := by
    have hz : 0 < z.re := by linarith
    rw [(norm z hz).self_of_nhds]
    exact mul_ne_zero (factor_jet c hz).nz (hn _ h)
  have zeros (z : ℂ) (h : completed f z = 0) : z.re = 1 := by
    rcases lt_trichotomy z.re 1 with hl|he|hr
    · exact (right (z := 2-z) (by simp; linarith) (by rw [hf, h, mul_zero])).elim
    · exact he
    · exact (right hr h).elim
  refine ⟨fun s => completed f (s+1), c.re, 1, 1, ⟨hd.comp (differentiable_id.add_const _),
    ⟨w, by rcases hw with rfl|rfl <;> simp, ?_⟩, ?_, ?_, ?_⟩,
    zero_lt_one, Or.inl rfl, fun s hs => ?_⟩
  · intro s
    rw [show -s+1 = 2-(s+1) by ring, hf]
  · exact fun s hs => by simpa using zeros (s+1) hs
  · refine growth f (fun h => by simpa using zeros 0 h) (fun s => ?_)
    rw [hf]
    rcases hw with rfl|rfl <;> simp
  · have hs : 0 < (1:ℂ).re := by simp
    have ha : AnalyticAt ℂ (factor c) 1 :=
      DifferentiableOn.analyticOnNhd (fun _ h => (factor_jet c h).hd.differentiableAt.differentiableWithinAt)
        (DirSeries.half_open 0) 1 hs
    change analyticOrderNatAt (completed f ∘ (fun s => s+1)) 0 = _
    rw [analyticOrderNatAt, analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp),
      zero_add, analyticOrderAt_congr (norm _ hs), analyticOrderAt_mul ha ((plain_diff hd).analyticAt 1),
      ha.analyticOrderAt_eq_zero.mpr (factor_jet c hs).nz, zero_add, ho, ENat.toNat_natCast]
  have hz : 0 < ((s:ℂ)+1).re := by simp; linarith [hs.gt_one]
  obtain ⟨hn',hd'⟩ := ht s (by simpa using (by linarith [hs.gt_one] : (1:ℝ)/2 < s))
  have hdx : logDeriv (fun s => completed f (s+1)) s = c + digamma ((s:ℂ)+1) - T.tone s := by
    have j := (factor_jet c hz).mul (Zeta.Jet.of_deriv (plain_diff hd _).hasDerivAt hn')
    rw [logDeriv_apply, deriv_comp_add_const, ← logDeriv_apply,
      (j.congr (norm _ hz)).logDeriv_eq, ← logDeriv_apply, hd', sub_eq_add_neg]
  rw [hdx, arch]
  simp

open OAI.NumberTheory.Transcendence.MixedTate.Modular UpperHalfPlane in
/-- One Mellin continuation identifies the Euler series and supplies the elliptic ramp bound. -/
public theorem continuation {A : Atlas} (ha : A.Strong) {E : WeierstrassCurve ℚ}
    (he : ∀ p : Nat.Primes,
      (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p) :
    ∃ L, IsLFunction E L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries A.tune s) ∧
    ((∀ s : ℂ, 1 < s.re → L s ≠ 0) → ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) →
      ∀ tr, tr =ᶠ[cofinite] A.trace → ∀ S : Set Nat.Primes, Sᶜ.Finite →
        Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2)) := by
  obtain ⟨N, hn⟩ := ha
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with hf|hf
    · exact ⟨-1, Or.inr rfl, by simpa using hf⟩
    · exact ⟨1, Or.inl rfl, by simpa using hf⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl|rfl <;> simp) hw'
  have hQ : IsLFunction E (plain f) := by
    refine ⟨plain_diff hd, fun s hσ => ?_⟩
    rw [plain_eq hs hσ]
    unfold OAI.NumberTheory.RankCircuits.HW.localFactor
    simp_rw [he]
    exact A.euler hσ
  refine ⟨_, hQ, fun _ hσ => plain_eq hs hσ, fun hr a ho tr heq S hS => ?_⟩
  obtain ⟨T,hb,ht⟩ := logarithm he hQ.2 heq
  simpa only [zero_mul, sub_zero] using coarse_ramps (complete hd hw hf hr ho ht) hb hS

theorem bound (hm : XL.Modularity) (har : Arithmetic)
    {W : Curve} {a : ℕ} (h : HasOrder W a)
    (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace W.tr) x + a * x^2 / 2) := by
  obtain ⟨E,hE,u,hu,L,hL,ho⟩ := h
  change IsLFunction E L at hL
  obtain ⟨A,ha,he⟩ := hm E hE
  obtain ⟨Q,hQ,_,ramp⟩ := continuation ha he
  obtain rfl := unique hL hQ
  exact ramp (har E hE L hL).1 a ho W.tr (eventually_trace u hu he) S hS

end Elliptic

public theorem provideAnalyticInput
    (hm : OAI.NumberTheory.RankCircuits.XL.Modularity) (har : OAI.NumberTheory.RankCircuits.Arithmetic)
    (rh : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ) :
    AnalyticInput where
  ramps h := ⟨Scalar.bound rh, Elliptic.bound hm har h⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
