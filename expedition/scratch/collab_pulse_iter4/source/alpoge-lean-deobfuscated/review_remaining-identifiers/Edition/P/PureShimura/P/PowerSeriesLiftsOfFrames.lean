/- Reading edition
Develops basic lemmas on lower-triangular matrices, exponentials and power-series matrix
ODEs, and assembles them to produce paired power-series lifts satisfying the polynomial
relations of conjugate curves.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.T.TaylorSeriesUniquenessOfLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.M
open MvPowerSeries PureShimura2.LatticeModel PureShimura2.LatticeModel.AuxiliaryHypothesis PureShimura2.LatticeModel.TriBits PureShimura2.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem eq_on_inv_of_eq_on_unit {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem derivation_integral_eq_zero {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : Datum2} {natSmulCancels : D.ThetaFamilyData} {s : TaggedSlotIndex} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : normProduct.GlobalChartModel natSmulCancels s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* ComplexPowerSeries σ} {Y G : SquareMatrix s.s.N (ComplexPowerSeries σ)} {W : Vec2 s.s.N (ComplexPowerSeries σ)} {x : g.R →+* ℂ} {η : ComplexPowerSeries σ →+* ComplexPowerSeries τ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : SquareMatrix s.s.N B} {Z W : Vec2 s.s.N B}
theorem activeKeys_map (a : ActiveKeysBounded s.H s.μ Λ Z) (f : B →+* B') : ActiveKeysBounded s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem activeKeys_neg (a : ActiveKeysBounded s.H s.μ Λ Z) : ActiveKeysBounded s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem lower_triangular_one : isWeightTriangular s.H s.μ (1 : SquareMatrix s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem exp_conj2 (a : harm s.H.L q) (e : q * q' = 1) (Z : Vec2 s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.ad_mulVec_eq_conj e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem eq_zero_of_lower_triangular_exp (a : isLatticeAutomorphism s.H ⊤ q) (f : isWeightTriangular s.H s.μ q) (l : ActiveKeysBounded s.H s.μ ⊤ Z) (h : isWeightTriangular s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((weightData_map j).hundred_le_lam a ((weightData_map j).isUnit_lift_of_lowerTriangular a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, ad_zero] using f⟩
theorem slotDegree (a : isLatticeAutomorphism s.H ⊤ q) (f : isWeightTriangular s.H s.μ q) (l : ActiveKeysBounded s.H s.μ Λ Z) (l' : ActiveKeysBounded s.H s.μ ⊤ W) (h : isWeightTriangular s.H s.μ (Y * ex s.H W))
    (h' : isWeightTriangular s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : isWeightTriangular s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (bounded_det2 a)
  rw [exp_conj2 (nonsing_inv a).1.2 e, ← mul_assoc]
  refine isWeightTriangular_mul (weightLowerTriangular_of_mul_right h' (bounded_det2 (bounded_mul4 (bounded_mul4 ((weightData_map j).exp_isLatticeAutomorphism (activeKeys_neg l)) a) ((weightData_map j).exp_isLatticeAutomorphism l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((weightData_map j).ex_neg_mul_ex l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem hCombined3 {c : SquareMatrix s.s.N ℂ} (h : isWeightTriangular s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : isWeightTriangular s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := isWeightTriangular_map h f
  rwa [Matrix.map_mul, Matrix.map_mul, (weightData_map (s := s) j).map_ex, (weightData_map (s := s) j).map_ex, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem isUnit_of_constantCoeff_isUnit (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem leadingCoefficientSpace (a : isLatticeAutomorphism s.H ⊤ G) (f : isWeightTriangular s.H s.μ (G.map constantCoeff)) :
    ∃ W, (ActiveKeysBounded s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ isWeightTriangular s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (weightData_map C).hundred_le_lam a (isUnit_of_constantCoeff_isUnit (by rw [map22]; exact (weightData_map (.id ℂ)).isUnit_lift_of_lowerTriangular (map_ringHom2 a _) f))
  refine ⟨W, ⟨l, congrFun (eq_zero_of_lower_triangular_exp (Z := constantCoeff ∘ W) (.id ℂ) (map_ringHom2 a _) f (activeKeys_map l _) ?_)⟩, h⟩
  rw [← (weightData_map (s := s) C).map_ex, ← Matrix.map_mul]; exact isWeightTriangular_map h _
omit [Fintype σ] in
theorem ad_map_derivation2 (δ : Derivation ℂ (ComplexPowerSeries σ) (ComplexPowerSeries σ)) (v : Vec2 s.s.N (ComplexPowerSeries σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [ad_apply_eq_sum, mul_comm]
theorem lattice_automorphism_of_ode (y : Y.map constantCoeff = 1) (e : SatisfiesConnectionEquation g (eulerDerivation3 σ) ψ Y) : isLatticeAutomorphism s.H ⊤ Y := by
  refine ⟨⟨isUnit_of_constantCoeff_isUnit (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (ComplexPowerSeries σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ adLinear s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ adLinear s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold SatisfiesConnectionEquation at e
  generalize hω : (∑ j, eulerDerivation3 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (eq_zero_of_euler_equation (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (ad_mem_matrix_ideal (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (euler_mem_maxIdeal _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← ad_map_ringHom, ← ad_map_ringHom, ← map_mulVec_comp3, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), map_derivation_mul, map_derivation_mul, ad_map_derivation2, ad_map_derivation2, show eulerDerivation3 σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (eulerDerivation3 σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show eulerDerivation3 σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (eulerDerivation3 σ)], e, ← mulVec_mulVec, ad_bracket_eq_commutator, ad_zero, zero_smul]
    noncomm_ring
variable (x ψ W) in
def IsFormalSolution : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (ActiveKeysBounded s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : SquareMatrix s.s.N (ComplexPowerSeries σ), Y.map constantCoeff = 1 ∧ isWeightTriangular s.H s.μ (Y * ex s.H W) ∧ ∀ δ, SatisfiesConnectionEquation g δ ψ Y
theorem IsFormalSolution.map (h : IsFormalSolution ψ W x) (l : IsAugmentationPreserving η) : IsFormalSolution (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨activeKeys_map b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, ode_map_of_bracketPreserving (fun _ => e _) l⟩
  rw [← (weightData_map (s := s) C).map_ex, ← Matrix.map_mul]; exact isWeightTriangular_map f η
theorem IsFormalSolution.eq_zero_of_zsmul_eq_zero (h : IsFormalSolution ψ W x) : (∀ r, ψ r - C (x r) ∈ varIdeal σ ℂ ^ 2) ↔ ∀ i, W i ∈ varIdeal σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ varIdeal σ ℂ ^ 1 := fun r => (pow_one (varIdeal σ ℂ)).ge (mem_maxIdeal_iff_constantCoeff.2 (by simp [a.1]))
  have hYSubOne : Y - 1 ∈ (varIdeal σ ℂ ^ 1).matrix _ := (pow_one (varIdeal σ ℂ)).symm ▸ sub_mem_maxIdeal_of_constCoeff_eq (y.trans one_map_constantCoeff.symm)
  have e1 : SatisfiesConnectionEquation g (eulerDerivation3 σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, eulerDerivation3 σ (C c) = 0 from (eulerDerivation3 σ).map_algebraMap, ad_zero, one_apply, apply_ite (eulerDerivation3 σ)]
  replace f := isWeightTriangular_map f (mk (varIdeal σ ℂ ^ 2))
  rw [Matrix.map_mul, (weightData_map (s := s) C).map_ex] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (eq_zero_of_lower_triangular_exp ((mk _).comp C) isLatticeAutomorphism_one lower_triangular_one (activeKeys_map b.1 _) ?_) i), fun h =>
    (sub_mem_varIdeal_pow_succ one_ne_zero a.2 h1 y hYSubOne (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (varIdeal σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (varIdeal σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (sub_sub_mem_pow_succ one_ne_zero h1 y hYSubOne (e _) e1) (ad_mem_matrix_ideal fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, ad_zero, lower_triangular_one i j l] using f i j l
theorem univ2 (h : ∀ a, x (g.o a) = (a : K)) (w : ActiveKeysBounded s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, IsFormalSolution ψ W x := by
  obtain ⟨ψ, a, b⟩ := exists_lift_of_adic_complete g.intervalProjection2 (g := C.comp x) torsion_bound_of_projection_inputs (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (X_mem_augmentationIdeal (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (eq_zero_of_derivation_kills_image g.intervalProjection2 (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, derivation_integral_eq_zero (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [ad_map_derivation2, ad_map_derivation2, ← ad_sub, ← ad_bracket_eq_commutator, ad_map_ringHom, map_mulVec_comp3, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.hgIntegrable])
  have e' := ode_of_pderiv (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := leadingCoefficientSpace (lattice_automorphism_of_ode y (e' _)) (y ▸ lower_triangular_one)
  have F : IsFormalSolution ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using mem_maxIdeal_iff_constantCoeff.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := inv2 (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := exists_line_restriction v
    have := (F.map l.1).eq_zero_of_zsmul_eq_zero.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (activeKeys_map u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.eq_zero_of_zsmul_eq_zero z k)
    exact funext fun k => eq_zero_of_X_pow_mul_C_mem (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := exists_admissible_hom_of_constantCoeff (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (IsFormalSolution _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (activeKeys_map u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : Vec2 D.n ℝ} {E : Frame2 s D} {w : ℂ → Vec2 D.n ℝ} {Z : Vec2 s.s.N ℂ} {q : SquareMatrix s.s.N ℂ}
theorem arithmetic_action_preserves_curve (frameRigidity_of_inputs : FrameRigidityStatement) (h : g.On2 x y E) (a : isLatticeAutomorphism s.H ⊤ q) (f : isWeightTriangular s.H s.μ q) {ψ : g.R →+* ComplexPowerSeries Unit} {W} (F : IsFormalSolution ψ W x)
    (l : ActiveKeysBounded s.H s.μ Λ Z) (k : isWeightTriangular s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : IsNilpotentFrameCurve s (q * E) Z w) (j) :
    IsTaylorSeriesAtZero (fun z => Siegel2.F.embed2 (natSmulCancels.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (bounded_det2 a)
  obtain ⟨ψ', a1, a2, a3, hPsiProp⟩ := analytic_curve_lift frameRigidity_of_inputs D natSmulCancels s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [harm.ad_mulVec_eq_conj (nonsing_inv a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := productCoeff_zero_iff.1 ((frameRigidity_of_inputs D s _ _ (productCoeff_zero_iff.2 m)).2.1 _ (nonsing_inv a).1 (inv10 f (bounded_det2 a)))
    rw [productCoeff, ← mulVec_smul, ← mulVec_neg, exp_conj2 (nonsing_inv a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := slotDegree C (map_ringHom2 a C) (isWeightTriangular_map f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← inv_map (bounded_det2 a), show (fun i => X () * C (Z i)) = (X () : ComplexPowerSeries Unit) • C ∘ Z from rfl, mulVec_smul, map_mulVec_comp3] at this
  rw [series_lift_unique D natSmulCancels s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact hPsiProp j
theorem conjugate_pair_relation_holds (frameRigidity_of_inputs : FrameRigidityStatement) : ConjugatePairSeriesRelation := fun D natSmulCancels s K N g x y E Λ q c n δ h a f hk hkProp e => by
  classical
  replace a : isLatticeAutomorphism s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, routingLowerBound, hIndexCount, hThird, -⟩ := frameRigidity_of_inputs D s E y (product_coeff_of_chart h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', isLatticeAutomorphism s.H ⊤ c' ∧ isWeightTriangular s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * normProduct.ratMatrixToComplex β * normProduct.ratMatrixToComplex δ = E := by
      rw [Matrix.mul_assoc, show normProduct.ratMatrixToComplex β * normProduct.ratMatrixToComplex δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := hIndexCount _ (hkProp ▸ hThird n δ _ hk k :)
    obtain ⟨S, r⟩ := instBoundedInv (product_coeff_of_chart h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : Frame2 s D => (F * normProduct.ratMatrixToComplex δ : Frame2 s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (negOneWeightCard s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, hZProp, hZRest⟩ : ∃ Z : Vec2 s.s.N (ComplexPowerSeries (Fin (negOneWeightCard s Λ))), ActiveKeysBounded s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, IsLineSpecialization v η → ∃ V, ActiveKeysBounded s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : Vec2 s.s.N (ComplexPowerSeries (Fin (negOneWeightCard s Λ)))} {q : SquareMatrix s.s.N ℂ} (l : ActiveKeysBounded s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : isLatticeAutomorphism s.H ⊤ q) (f : isWeightTriangular s.H s.μ q) => leadingCoefficientSpace (bounded_mul4 ((weightData_map C).exp_isLatticeAutomorphism l) (map_ringHom2 a C)) (by
      rwa [Matrix.map_mul, exp_constantCoeff_eq_one fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (activeKeys_neg z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (activeKeys_neg w.1) w.2 a' f'
  have n := (weightData_map C).ex_neg_mul_ex w.1
  obtain ⟨ψ, F⟩ := univ2 ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := univ2 ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := exists_injective_square_submatrix (M := ratio_scalar_descends (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := exists_line_restriction v
    obtain ⟨u, u1, hUProp⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (varIdeal Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.eq_zero_of_zsmul_eq_zero o j :)))
    have r := hCombined3 C (hCombined3 C k η l.1.1) (mk (varIdeal Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.eq_zero_of_zsmul_eq_zero.1 (sub_mem_pow_of_comp_eq hUProp (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (eq_on_inv_of_eq_on_unit u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => mem_maxIdeal_iff_constantCoeff.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, ad_zero], mul_one] at r
    have := eq_zero_of_lower_triangular_exp ((mk (varIdeal Unit ℂ ^ 2)).comp C) isLatticeAutomorphism_one lower_triangular_one (activeKeys_neg (activeKeys_map (activeKeys_map z η) (mk _)))
      (by rw [one_mul]; exact weightLowerTriangular_of_mul_right (isWeightTriangular_map f _) (bounded_det2 (map_ringHom2 a _)).isRegular r)
    refine funext fun k => eq_zero_of_X_pow_mul_C_mem (k := 1) ?_
    rw [pow_one, ← l.2, ← hZProp]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := inv2 (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← constantCoeff_pderiv])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), activeKeys_map z φ,
    fun v v' o => ?_, hCombined3 C k φ p.1, hCombined3 C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.ratio_scalar_descends _).symm.trans ((congrArg ratio_scalar_descends (funext r)).trans jacobian_X_eq_one)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← hZProp k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (weightData_map C).ex_neg_mul_ex w'.1]
    exact inv_eq_left_inv u ▸ inv10 k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (eq_zero_of_specializations_vanish fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := hZRest v η l
  obtain ⟨w, b⟩ := ((frameRigidity_of_inputs D s _ y (routingLowerBound q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (weightData_map (.id ℂ)).degree_blockSum_ge v1 v1 v1)).1
  have t := arithmetic_action_preserves_curve frameRigidity_of_inputs h a f (F.map l.1) v1 (v2 ▸ hCombined3 C k η l.1.1) b
  have t' := arithmetic_action_preserves_curve frameRigidity_of_inputs h (bounded_mul4 a a') (isWeightTriangular_mul f f') (F'.map l.1) v1 (w := fun z => normProduct.translateWitt δ (w z)) (v2 ▸ hCombined3 C (by
    have := isWeightTriangular_mul k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => productCoeff_zero_iff.1 ((frameRigidity_of_inputs D s _ _ (productCoeff_zero_iff.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom degreeBlock
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [taylorRingHom_const, l.1.1]; rfl) ?_) R).trans
    ((taylorRingHom_eq_iff.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (taylor_of_isTaylorSeries (t j)).symm, by simpa using (taylor_of_isTaylorSeries (t' j)).symm]

end PureShimura2.TangentSymplecticCorrespondence.M
