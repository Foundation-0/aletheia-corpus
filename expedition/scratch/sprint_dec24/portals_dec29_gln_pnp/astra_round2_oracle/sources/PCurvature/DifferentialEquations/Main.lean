import PCurvature.DifferentialEquations.Solutions
import PCurvature.DifferentialEquations.Charts
import PCurvature.DifferentialEquations.NormedAlgebra
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace PCurvatureTheory
open Matrix Polynomial Metric Topology Ode
open scoped PowerSeries
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

namespace Sys
section
variable (S : Sys ℂ ι) {a z : ℂ} {r : ℝ}

def transport (a z : ℂ) : Matrix ι ι ℂ :=
  .of fun i j => ∑' n, (higher S.q S.A n i j).eval a / (n.factorial * S.q.eval a ^ n) * (z - a) ^ n

def SolvesAt (Y : ℂ → Matrix ι κ ℂ) (z : ℂ) : Prop :=
  ∀ i j, HasDerivAt (Y · i j) ((S.q.eval z)⁻¹ * (S.A.map (eval z) * Y z) i j) z

omit [DecidableEq ι] in
theorem sol_iff {Y : ℂ → Matrix ι κ ℂ} : Sol S Y z ↔ S.SolvesAt Y z := by simp [Sol, Deriv, SolvesAt, recip]

theorem transport_self (a : ℂ) : S.transport a a = 1 := by
  ext i j
  rw [transport, of_apply, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp [higher, one_apply, apply_ite]

theorem transport_spec (h : ∀ z ∈ ball a r, S.q.eval z ≠ 0) (hz : z ∈ ball a r) : IsUnit (S.transport a z) ∧ S.SolvesAt (S.transport a) z ∧
    ∀ i j, HasSum (fun n => (higher S.q S.A n i j).eval a / (n.factorial * S.q.eval a ^ n) * (z - a) ^ n) (S.transport a z i j) := by
  have hq (z) (hz : z ∈ ball a r) : IsUnit (S.q.eval (algebraMap ℂ ℂ z)) := (h z hz).isUnit
  have ha := mem_ball_self (x := a) (pos_of_mem_ball hz)
  obtain ⟨Y, Y₀, hY⟩ := exists_sol isOpen_ball (convex_ball a r) hq ha
  have s {z} (hz : z ∈ ball a r) (i j) : HasSum (fun n => (higher S.q S.A n i j).eval a / (n.factorial * S.q.eval a ^ n) * (z - a) ^ n) (Y z i j) := by
    refine (Complex.hasSum_taylorSeries_on_ball (fun z hz => ((hY z hz).2 i j).differentiableAt.differentiableWithinAt) hz).congr_fun fun n => ?_
    simp [iteratedDeriv_sol isOpen_ball hq (fun z hz => (hY z hz).2) n i j ha, Y₀, recip]
    ring
  have e {z} (hz : z ∈ ball a r) : S.transport a z = Y z := Matrix.ext fun i j => (s hz i j).tsum_eq
  rw [SolvesAt, e hz]
  exact ⟨(hY z hz).1, fun i j => (S.sol_iff.1 (hY z hz).2 i j).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun z hz => by simp only [e hz]), s hz⟩

theorem hasSum_transport (h : ∀ z ∈ ball a r, S.q.eval z ≠ 0) (hz : z ∈ ball a r) (i j) :
    HasSum (fun n => (higher S.q S.A n i j).eval a / (n.factorial * S.q.eval a ^ n) * (z - a) ^ n) (S.transport a z i j) :=
  (S.transport_spec h hz).2.2 i j

theorem solvesAt_transport (h : ∀ z ∈ ball a r, S.q.eval z ≠ 0) (hz : z ∈ ball a r) : S.SolvesAt (S.transport a) z := (S.transport_spec h hz).2.1

theorem isUnit_transport (h : ∀ z ∈ ball a r, S.q.eval z ≠ 0) (hz : z ∈ ball a r) : IsUnit (S.transport a z) := (S.transport_spec h hz).1

theorem eventually_transport (h : S.q.eval a ≠ 0) : ∀ᶠ z in 𝓝 a, IsUnit (S.transport a z) ∧ S.SolvesAt (S.transport a) z := by
  obtain ⟨r, r₀, hr⟩ := eventually_nhds_iff_ball.1 (S.q.continuous.continuousAt.eventually_ne h)
  exact eventually_nhds_iff_ball.2 ⟨r, r₀, fun z hz => ⟨S.isUnit_transport hr hz, S.solvesAt_transport hr hz⟩⟩

theorem analyticAt_transport (h : S.q.eval a ≠ 0) (i j) : AnalyticAt ℂ (S.transport a · i j) a :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 ((S.eventually_transport h).mono fun _ h => (h.2 i j).differentiableAt)

theorem eq_transport_mul (h : S.q.eval a ≠ 0) {Y : ℂ → Matrix ι κ ℂ} [Finite κ] (hY : ∀ᶠ z in 𝓝 a, S.SolvesAt Y z) :
    ∀ᶠ z in 𝓝 a, Y z = S.transport a z * Y a := by
  obtain ⟨r, r₀, hr⟩ := eventually_nhds_iff_ball.1 ((S.q.continuous.continuousAt.eventually_ne h).and (hY.and (S.eventually_transport h)))
  exact eventually_nhds_iff_ball.2 ⟨r, r₀, fun z => sol_unique (S := S) isOpen_ball (convex_ball a r) (fun z hz => (hr z hz).1.isUnit)
    (fun z hz => S.sol_iff.2 (hr z hz).2.1) (fun z hz => (S.sol_iff.2 (hr z hz).2.2.2).mul_const (Y a)) (mem_ball_self r₀) (by simp [transport_self])⟩

end

variable {P : Finset ℂ} {R R' : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [NormedCommRing R'] [NormedAlgebra ℂ R']
  {S : Sys R ι} {M M' : Cochain P (Matrix ι ι R)} {Y Y' : Chart P → ℂ → Matrix ι ι R}

omit [NormedAlgebra ℂ R] in
theorem _root_.PCurvatureTheory.Ode.glued_iff : (∀ a, Glued M fun i z => (Y i z a : ι → R)) ↔
    ∀ (i j : Chart P) z, z ∈ i.set → z ∈ j.set → Y i z = Y j z * (M i j)ᵀ := by
  have e (m y : Matrix ι ι R) (a) : m • (y a : ι → R) = (y * mᵀ) a := by ext b; simp [mulVec, dotProduct, mul_apply, mul_comm]
  simp only [Glued, e]
  exact ⟨fun h i j z hi hj => funext fun a => h a hi hj, fun h a i j z hi hj => congrFun (h i j z hi hj) a⟩

theorem Frames.transition (h : S.Frames M Y) {i j : Chart P} {z} (hi : z ∈ i.set) (hj : z ∈ j.set) : Y i z = Y j z * (M i j)ᵀ :=
  glued_iff.1 h.glued i j z hi hj

theorem Frames.sol (h : S.Frames M Y) {i : Chart P} {z} (hz : z ∈ i.set) : Sol S (Y i) z := h.deriv i z hz

theorem _root_.PCurvatureTheory.Ode.exists_const [CompleteSpace R] {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hq : ∀ z ∈ U, IsUnit (S.q.eval (algebraMap ℂ R z))) {Y : ℂ → Matrix ι ι R} {Z : ℂ → Matrix ι κ R}
    (hY : ∀ z ∈ U, IsUnit (Y z) ∧ Sol S Y z) (hZ : ∀ z ∈ U, Sol S Z z) : ∃ c : Matrix ι κ R, ∀ z ∈ U, Z z = Y z * c := by
  obtain rfl | ⟨a, ha⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  exact ⟨(Y a)⁻¹ * Z a, fun z => sol_unique hU hc hq hZ (fun z hz => (hY z hz).2.mul_const _) ha
    (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (hY a ha).1)).symm⟩

theorem exists_frames [CompleteSpace R] (S : Sys R ι) (h₀ : 0 ∉ P) (hP : ∀ z ∉ P, IsUnit (S.q.eval (algebraMap ℂ R z))) :
    ∃ (M : Cochain P _) (Y : _), S.Frames M Y ∧ Y (.at P 0) 0 = 1 := by
  have (i : Chart P) : ∃ Y : ℂ → Matrix ι ι R, (0 ∈ i.set → Y 0 = 1) ∧ ∀ z ∈ i.set, IsUnit (Y z) ∧ Sol S Y z := by
    have e {a} := exists_sol (S := S) (z₀ := a) i.isOpen i.convex fun z hz => hP z (Chart.notMem hz)
    by_cases h : 0 ∈ i.set
    · exact (e h).imp fun _ h => ⟨fun _ => h.1, h.2⟩
    obtain n | ⟨a, ha⟩ := i.set.eq_empty_or_nonempty
    · simp [n]
    exact (e ha).imp fun _ k => ⟨(absurd · h), k.2⟩
  choose Y Y₀ hY using this
  have (i j : Chart P) : ∃ m : Matrix ι ι R, (i = j → m = 1) ∧ ∀ z, z ∈ i.set → z ∈ j.set → Y i z = Y j z * mᵀ := by
    by_cases e : i = j
    · exact ⟨1, by simp [e]⟩
    obtain ⟨c, hc⟩ := exists_const (i.isOpen.inter j.isOpen) (i.convex.inter j.convex) (fun z hz => hP z (Chart.notMem hz.1))
      (fun z hz => hY j z hz.2) fun z hz => (hY i z hz.1).2
    exact ⟨cᵀ, (absurd · e), fun z hi hj => hc z ⟨hi, hj⟩⟩
  choose M M₁ hM using this
  refine ⟨M, Y, ⟨⟨fun i => M₁ i i rfl, fun {i j k z} hi hj hk => ?_⟩, hP, fun i z hz => (hY i z hz).1, fun i z hz => (hY i z hz).2, glued_iff.2 hM⟩,
    Y₀ _ (Chart.mem_at h₀)⟩
  refine transpose_injective ((hY k z hk).1.mul_left_cancel ?_)
  rw [transpose_mul, ← mul_assoc, ← hM j k z hj hk, ← hM i j z hi hj, ← hM i k z hi hk]

theorem Frames.map (h : S.Frames M Y) (f : R →ₐ[ℂ] R') (hf : Continuous f) :
    (S.map (f : R →+* R')).Frames (fun i j => (M i j).map f) fun i z => (Y i z).map f := by
  have e (p : R[X]) (z) : (p.map (f : R →+* R')).eval (algebraMap ℂ R' z) = f (p.eval (algebraMap ℂ R z)) := by
    rw [← f.commutes]; exact eval_map_apply (f := (f : R →+* R')) _
  refine ⟨h.toIsCocycle.map f.mapMatrix, fun z hz => e S.q z ▸ (h.regular z hz).map f, fun i z hz => (h.unit i z hz).map f.mapMatrix,
    fun i z hz a b => ?_, glued_iff.2 fun i j z hi hj => ?_⟩
  · have u := h.regular z (Chart.notMem hz)
    have v : f (Ring.inverse (S.q.eval (algebraMap ℂ R z))) = Ring.inverse (f (S.q.eval (algebraMap ℂ R z))) :=
      (u.map f).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ u, Ring.mul_inverse_cancel _ (u.map f), map_one])
    refine ((⟨f.toLinearMap, hf⟩ : R →L[ℂ] R').hasFDerivAt.comp_hasDerivAt z (h.deriv i z hz a b)).congr_deriv ?_
    change f _ = _
    simp only [Sys.map, mul_apply, map_apply, e, map_mul, map_sum, v]
  · ext; simp [h.transition hi hj, mul_apply]

theorem Frames.conj (h : S.Frames M Y) (g : Chart P → (Matrix ι ι R)ˣ) :
    S.Frames (fun i j => (g i).val * M i j * (g j)⁻¹.val) fun i z => Y i z * (g i).valᵀ := by
  refine ⟨⟨fun i => by rw [h.refl, mul_one, Units.mul_inv], fun hi hj hk => ?_⟩, h.regular,
    fun i z hz => (h.unit i z hz).mul ((isUnit_transpose _).2 (g i).isUnit), fun i z hz => (h.sol hz).mul_const _, glued_iff.2 fun i j z hi hj => ?_⟩
  · simp only [← h.trans hi hj hk, mul_assoc, Units.inv_mul_cancel_left]
  · simp only [h.transition hi hj, mul_assoc, ← transpose_mul, Units.inv_mul, mul_one]

theorem Frames.congr (h : S.Frames M Y) (h₁ : ∀ i, M' i i = 1) (h₂ : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → M' i j = M i j) :
    S.Frames M' Y :=
  ⟨⟨h₁, fun hi hj hk => by rw [h₂ _ _ ⟨_, hi, hj⟩, h₂ _ _ ⟨_, hj, hk⟩, h₂ _ _ ⟨_, hi, hk⟩, h.trans hi hj hk]⟩, h.regular, h.unit, h.deriv,
    fun a _ _ _ hi hj => h₂ _ _ ⟨_, hi, hj⟩ ▸ h.glued a hi hj⟩

theorem Frames.unique [CompleteSpace R] (h : S.Frames M Y) (h' : S.Frames M' Y') : ∃ g : Chart P → (Matrix ι ι R)ˣ,
    (∀ i : Chart P, ∀ z ∈ i.set, Y' i z = Y i z * (g i).valᵀ) ∧
      ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → M' i j = (g i).val * M i j * (g j)⁻¹.val := by
  have (i : Chart P) : ∃ g : (Matrix ι ι R)ˣ, ∀ z ∈ i.set, Y' i z = Y i z * g.valᵀ := by
    obtain n | ⟨a, ha⟩ := i.set.eq_empty_or_nonempty
    · simp [n]
    obtain ⟨c, hc⟩ := exists_const i.isOpen i.convex (fun z hz => h.regular z (Chart.notMem hz)) (fun z hz => ⟨h.unit i z hz, h.sol hz⟩) fun z => h'.sol
    obtain ⟨g, e⟩ := (isUnit_transpose c).2 (isUnit_of_mul_isUnit_right (hc a ha ▸ h'.unit i a ha))
    exact ⟨g, e ▸ hc⟩
  choose g hg using this
  refine ⟨g, hg, fun i j ⟨z, hi, hj⟩ => transpose_injective ((h'.unit j z hj).mul_left_cancel ?_)⟩
  rw [← h'.transition hi hj, hg i z hi, hg j z hj, (h.conj g).transition hi hj]

theorem Frames.series_eq [CompleteSpace R] [Algebra ℚ R] (h : S.Frames M Y) (h₀ : 0 ∉ P) (a b) :
    series (Y (.at P 0) · a b) = ∑ c, S.fund a c * PowerSeries.C (Y (.at P 0) 0 c b) := by
  ext n
  rw [series, PowerSeries.coeff_mk, inv_natCast_smul_eq ℂ ℚ,
    iteratedDeriv_sol (Chart.isOpen _) (fun z hz => h.regular z (Chart.notMem hz)) (fun _ => h.sol) n a b (Chart.mem_at h₀)]
  simp [fund, recip, mul_apply, Finset.mul_sum, Finset.smul_sum, coeff_zero_eq_eval_zero, mul_assoc]

theorem HasMonodromy.algebraicMonodromy {S : Sys ℂ ι} {M : Cochain P (Matrix ι ι ℂ)} (h : S.HasMonodromy M) (hP : ∀ z ∈ P, S.q.eval z = 0)
    (hM : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → ∀ a b, IsAlgebraic ℚ (M i j a b)) : S.AlgebraicMonodromy := by
  obtain ⟨Y, h⟩ := h
  let E := IntermediateField.adjoin ℚ (Set.range fun p : {p : Chart P × Chart P // (p.1.set ∩ p.2.set).Nonempty} × ι × ι => M p.1.1.1 p.1.1.2 p.2.1 p.2.2)
  have fin : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 fun p => (hM _ _ p.1.2 _ _).isIntegral)
  refine ⟨E.toSubfield, fun z => if z ∈ P then 1 else Y (.at P z) z, fin, fun z => ?_, fun U y hU hc hy a ha b hb => ?_⟩
  · dsimp only; split_ifs with m
    exacts [isUnit_one, h.unit _ _ (Chart.mem_at m)]
  have out {z} (hz : z ∈ U) : z ∉ P := fun m => (hy z hz).1 (hP z m)
  let p (i : Chart P) (z) := ∀ k, ((Y i z)⁻¹ *ᵥ y z) k ∈ E
  have det {i : Chart P} {z} (hz : z ∈ i.set) := (isUnit_iff_isUnit_det _).1 (h.unit i z hz)
  have jump {i j : Chart P} {z} (hi : z ∈ i.set) (hj : z ∈ j.set) (m : p i z) : p j z := fun k => by
    have : (Y j z)⁻¹ = (M i j)ᵀ * (Y i z)⁻¹ := inv_eq_right_inv (by rw [← mul_assoc, ← h.transition hi hj, mul_nonsing_inv _ (det hi)])
    rw [this, ← mulVec_mulVec]
    exact sum_mem fun l _ => mul_mem (IntermediateField.subset_adjoin _ _ ⟨(⟨(i, j), z, hi, hj⟩, l, k), rfl⟩) (m l)
  have move {i : Chart P} {z w} (hz : z ∈ U ∩ i.set) (hw : w ∈ U ∩ i.set) (m : p (.at P z) z) : p (.at P w) w := by
    obtain ⟨c, hc⟩ := exists_const (S := S) (Z := fun z => replicateCol Unit (y z)) (hU.inter i.isOpen) (hc.inter i.convex)
      (fun z hz => h.regular z (out hz.1)) (fun z hz => ⟨h.unit i z hz.2, h.sol hz.2⟩)
      fun z hz => S.sol_iff.2 fun k _ => hasDerivAt_pi.1 (hy z hz.1).2 k
    have e {z} (hz : z ∈ U ∩ i.set) (k) : ((Y i z)⁻¹ *ᵥ y z) k = c k () := by
      rw [← nonsing_inv_mul_cancel_left _ c (det hz.2), ← hc z hz]; rfl
    exact jump hw.2 (Chart.mem_at (out hw.1)) fun k => e hw k ▸ e hz k ▸ jump (Chart.mem_at (out hz.1)) hz.2 m k
  simp only [out ha, out hb, ite_false]
  refine hc.isPreconnected.induction₂' (fun z w => p (.at P z) z → p (.at P w) w) (fun z hz => ?_) (fun _ _ _ _ _ _ f g => g ∘ f) ha hb
  have m := Chart.mem_at (out hz)
  filter_upwards [inter_mem_nhdsWithin U (Chart.mem_nhds m)] with w hw using ⟨move ⟨hz, m⟩ hw, move hw ⟨hz, m⟩⟩

end Sys
end PCurvatureTheory
