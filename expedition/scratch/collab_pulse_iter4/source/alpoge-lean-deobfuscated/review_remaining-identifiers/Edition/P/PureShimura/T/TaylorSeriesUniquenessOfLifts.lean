/- Reading edition
Builds the Taylor ring homomorphism from germs analytic at zero to formal power series,
proves uniqueness of ODE-defined power-series lifts by induction on adic order, and
deforms charts along analytic curves.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.PureShimura.F.FormalPowerSeriesEulerOperator
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.M
open MvPowerSeries PureShimura2.LatticeModel PureShimura2.LatticeModel.AuxiliaryHypothesis PureShimura2.LatticeModel.TriBits PureShimura2.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : Datum2} {natSmulCancels : D.ThetaFamilyData} {s : TaggedSlotIndex} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : normProduct.GlobalChartModel natSmulCancels s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* ComplexPowerSeries σ} {Y Y' G : SquareMatrix s.s.N (ComplexPowerSeries σ)}
theorem weightData_map {B : Type} [CommRing B] (j : ℂ →+* B) : TaggedIndex s.H s.μ B :=
  TaggedIndex.map (A := ℚ) ⟨s.hH.1.killingMatrix2.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem low_slot_weight_pairing_eq_neg_one (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : SquareMatrix n B}
theorem mul_mem_matrix_ideal_mul (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem ad_mem_matrix_ideal {v : Vec2 s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  ad_apply_eq_sum v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem sub_mem_maxIdeal_of_constCoeff_eq (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (varIdeal σ ℂ).matrix _ := fun i j =>
  mem_maxIdeal_iff_constantCoeff.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem one_map_constantCoeff : (1 : SquareMatrix s.s.N (ComplexPowerSeries σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def SatisfiesConnectionEquation (δ : Derivation ℂ (ComplexPowerSeries σ) (ComplexPowerSeries σ)) (ψ : g.R →+* ComplexPowerSeries σ) (Y : SquareMatrix s.s.N (ComplexPowerSeries σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem ode_map_of_bracketPreserving (h : ∀ i, SatisfiesConnectionEquation g (pderiv i) ψ Y) {η : ComplexPowerSeries σ →+* ComplexPowerSeries τ} (l : IsAugmentationPreserving η) (δ : Derivation ℂ (ComplexPowerSeries τ) (ComplexPowerSeries τ)) :
    SatisfiesConnectionEquation g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.chain_of_normal δ _
  unfold SatisfiesConnectionEquation at h ⊢
  simp only [this, h, Matrix.map_mul, ← ad_map_ringHom, ← smul_mul_assoc, ← ad_smul, ← Finset.sum_mul, ← ad_sum]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.chain_of_normal δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem ode_of_pderiv (h : ∀ i, SatisfiesConnectionEquation g (pderiv i) ψ Y) (δ : Derivation ℂ (ComplexPowerSeries σ) (ComplexPowerSeries σ)) : SatisfiesConnectionEquation g δ ψ Y :=
  ode_map_of_bracketPreserving h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem diff_mem_pow_of_generators (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ varIdeal σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ varIdeal σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ varIdeal σ ℂ ^ k :=
  sub_mem_pow_of_comp_eq g.intervalProjection2 (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem sub_sub_mem_pow_succ (hK6 : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ varIdeal σ ℂ ^ k) (hConstCoeffOne : Y.map constantCoeff = 1) (y : Y - Y' ∈ (varIdeal σ ℂ ^ k).matrix _)
    (e : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ Y) (e' : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (varIdeal σ ℂ ^ (k + 1)).matrix _ := by
  unfold SatisfiesConnectionEquation at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ varIdeal σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, eulerDerivation3 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ varIdeal σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (euler_mem_maxIdeal _)
  have c : ∀ c, ((∑ j, eulerDerivation3 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, eulerDerivation3 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : ComplexPowerSeries σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ varIdeal σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (euler_sub_mul_mem_pow_succ (h (g.t j))))
      (mul_mem_pow_succ (euler_mem_maxIdeal (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (eulerDerivation3 σ) - (k : ComplexPowerSeries σ) • (Y - Y') ∈ (varIdeal σ ℂ ^ (k + 1)).matrix _ := fun i j => euler_sub_mul_mem_pow_succ (y i j)
  have a' := mul_mem_matrix_ideal_mul (ad_mem_matrix_ideal a) (sub_mem_maxIdeal_of_constCoeff_eq (hConstCoeffOne.trans one_map_constantCoeff.symm))
  have b' := mul_mem_matrix_ideal_mul (ad_mem_matrix_ideal b) y
  have c' := mul_mem_matrix_ideal_mul (I' := ⊤) (Q := Y) (ad_mem_matrix_ideal c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, ad_sub, ad_sub, ad_smul] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* ComplexPowerSeries σ) k ▸ (Nat.cast_ne_zero.2 hK6).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : ComplexPowerSeries σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem sub_mem_varIdeal_pow_succ (hK6 : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ varIdeal σ ℂ ^ k) (hConstCoeffOne : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (varIdeal σ ℂ ^ k).matrix _) (e : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ Y) (e' : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ' Y')
    (f : isWeightTriangular s.H s.μ ((Y - Y').map (mk (varIdeal σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ varIdeal σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (varIdeal σ ℂ ^ (k + 1)).matrix _ := by
  have a := sub_sub_mem_pow_succ hK6 h hConstCoeffOne y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← ad_map_ringHom] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.hsCompat).map ((mk (varIdeal σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ varIdeal σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (weightData_map ((mk _).comp C)).weightDifference (isWeightTriangular_iff_subFamily.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := low_slot_weight_pairing_eq_neg_one i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨diff_mem_pow_of_generators o (fun r => Ideal.pow_le_self hK6 (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (ad_mem_matrix_ideal fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem eq_of_matching_solutions (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ Y) (e' : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : isWeightTriangular s.H s.μ (Y * G)) (f' : isWeightTriangular s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ varIdeal σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (varIdeal σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => mem_maxIdeal_iff_constantCoeff.2 (by rw [map_sub, h, sub_self]), sub_mem_maxIdeal_of_constCoeff_eq (y.trans y'.symm)⟩
    | succ k ih =>
      refine sub_mem_varIdeal_pow_succ k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := mul_mem_matrix_ideal_mul ih.2 (sub_mem_maxIdeal_of_constCoeff_eq (one_map_constantCoeff.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (eq_zero_of_dvd_all_pow torsion_bound_of_projection_inputs fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem exp_constantCoeff_eq_one {W : Vec2 s.s.N (ComplexPowerSeries σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(weightData_map (s := s) C).map_ex, show constantCoeff ∘ W = 0 from funext h]; simp [ex, ad_zero]
theorem series_lift_unique : PowerSeriesSolutionUniqueness := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  eq_of_matching_solutions (σ := Unit) o h y y' (ode_of_pderiv (fun _ => e) _) (ode_of_pderiv (fun _ => e') _)
    (exp_constantCoeff_eq_one fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def EntrywiseAnalyticAt : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : EntrywiseAnalyticAt →+* ℂ := (Pi.evalRingHom _ z).comp EntrywiseAnalyticAt.subtype
def degreeBlock : ℂ →+* EntrywiseAnalyticAt := (Pi.constRingHom ℂ ℂ).codRestrict EntrywiseAnalyticAt fun _ => analyticAt_const
def derivative4 (a : EntrywiseAnalyticAt) : EntrywiseAnalyticAt := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def taylorAddHom : EntrywiseAnalyticAt →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem taylor_coeff_eq2 (a : EntrywiseAnalyticAt) (n : ℕ) : PowerSeries.coeff n (taylorAddHom a) = iteratedDeriv n a.1 0 / n.factorial := by simp [taylorAddHom]
theorem taylor_eq_of_eventuallyEq {a b : EntrywiseAnalyticAt} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : taylorAddHom a = taylorAddHom b := PowerSeries.ext fun n => by
  rw [taylor_coeff_eq2, taylor_coeff_eq2, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem taylor_deriv (a : EntrywiseAnalyticAt) : taylorAddHom (derivative4 a) = PowerSeries.derivative (taylorAddHom a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, taylor_coeff_eq2, taylor_coeff_eq2, iteratedDeriv_succ', Nat.factorial_succ, derivative4]; push_cast; field_simp
theorem taylor_constantCoeff (a : EntrywiseAnalyticAt) : PowerSeries.constantCoeff (taylorAddHom a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylor_coeff_eq2]; simp [ev]
theorem taylor_const (c : ℂ) : taylorAddHom (degreeBlock c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← taylor_deriv, show derivative4 (degreeBlock c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (taylor_constantCoeff _)
def T : EntrywiseAnalyticAt →+* PowerSeries ℂ where
  __ := taylorAddHom
  map_one' := taylor_const 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (taylorAddHom (a * b)) = PowerSeries.coeff n (taylorAddHom a * taylorAddHom b) by
    induction n generalizing a b with
    | zero => simp [taylor_constantCoeff]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← taylor_deriv, Derivation.leibniz, ← taylor_deriv, ← taylor_deriv,
        taylor_eq_of_eventuallyEq (b := a * derivative4 b + b * derivative4 a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem taylorRingHom_eq_iff {a b : EntrywiseAnalyticAt} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (taylor_coeff_eq2 (a - b) n).symm.trans (by
    rw [show taylorAddHom (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, taylor_eq_of_eventuallyEq⟩
theorem taylorRingHom_const (c : ℂ) : T (degreeBlock c) = PowerSeries.C c := taylor_const c
def identityGerm2 : EntrywiseAnalyticAt := ⟨id, analyticAt_id⟩
theorem taylorRingHom_id : T identityGerm2 = PowerSeries.X := PowerSeries.derivative.ext ((taylor_deriv identityGerm2).symm.trans (by
  rw [show derivative4 identityGerm2 = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((taylor_constantCoeff _).trans PowerSeries.constantCoeff_X.symm)
theorem taylor_of_isTaylorSeries {φ S} (h : IsTaylorSeriesAtZero φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (taylor_coeff_eq2 _ n).trans (h.2 n).symm
theorem isTaylorSeries_of_eventually {φ} {a : EntrywiseAnalyticAt} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : IsTaylorSeriesAtZero φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (taylor_coeff_eq2 a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : Vec2 D.n ℝ} {E : Frame2 s D} {w : ℂ → Vec2 D.n ℝ} {Z : Vec2 s.s.N ℂ}
theorem productCoeff_zero_iff : productCoeff s E 0 y ↔ y ∈ D.X ∧ normProduct.Frame s.s y E := by simp [productCoeff, ex, ad_zero]
theorem product_coeff_of_chart (h : g.On2 x y E) : productCoeff s E 0 y := productCoeff_zero_iff.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem chart_theta_nonzero_coords (h : g.On2 x y E) : natSmulCancels.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = Siegel2.F.embed2 (natSmulCancels.θ 3) g.i y j :=
  have n : natSmulCancels.θ 3 y g.i ≠ 0 := fun z => (natSmulCancels.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem instBoundedInv (h : productCoeff s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((productCoeff_zero_iff.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem exp_neg_mul_exp2 {B : Type} [CommRing B] (j : ℂ →+* B) {Z : Vec2 s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(weightData_map (s := s) j).eq_zero_of_zsmul_eq_zero, one_smul]
  rw [ex, ex, ad_neg, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem exists_analytic_chart_deformation (h : g.On2 x y E) (w0 : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (hAnalytic2 : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → Frame2 s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.On2 (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [ad_zero] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and hAnalytic2.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.analyticOnNhd_of_differentiableOn x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, w0] using n⟩ (by rw [mul_zero, w0])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, ad_smul, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem analytic_curve_lift (frameRigidity_of_inputs : FrameRigidityStatement) : PowerSeriesSolutionExistence := fun D natSmulCancels s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := frameRigidity_of_inputs D s E y (product_coeff_of_chart h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := exists_analytic_chart_deformation h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := instBoundedInv (product_coeff_of_chart h)
  let Ξ : g.R →+* EntrywiseAnalyticAt := (RingHom.pi ξ).codRestrict EntrywiseAnalyticAt fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : SquareMatrix s.s.N EntrywiseAnalyticAt := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => taylor_constantCoeff _, fun c => (taylorRingHom_eq_iff.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (taylorRingHom_const _), ⟨Y.map T, (Matrix.ext fun i j => taylor_constantCoeff _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (taylor_deriv _).symm.trans ?_⟩, fun j => isTaylorSeries_of_eventually (a.mono fun z k => (chart_theta_nonzero_coords k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => identityGerm2 * degreeBlock (Z i) from funext fun i => by simp [taylorRingHom_id, taylorRingHom_const],
      ← (weightData_map (s := s) degreeBlock).map_ex, ← Matrix.map_mul]
    refine (taylorRingHom_eq_iff.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (frameRigidity_of_inputs D s _ _ (productCoeff_zero_iff.2 k.2)).2.2.1 _ (product_coeff_of_chart k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (weightData_map (s := s) degreeBlock).map_ex, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => identityGerm2 * degreeBlock (Z i)) = z • Z from rfl, exp_neg_mul_exp2 (.id ℂ) (by
        rw [ad_smul, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (taylor_eq_of_eventuallyEq (b := (ad s.H.L EntrywiseAnalyticAt (∑ j, derivative4 (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← ad_map_ringHom, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← ad_map_ringHom]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (taylor_deriv _)

end PureShimura2.TangentSymplecticCorrespondence.M
