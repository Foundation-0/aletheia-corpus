/- Reading edition
Constructs bounded integral linear projections for model coordinates and uses generic
evaluations to bound monic irreducible equations and primitive element coefficients.
-/

import P.SpecialPoints.B.BoundedNoetherProjectionStatements
import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.B.BoundedIntegralLinearNormalization
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.G.GraphBoundsAndFunctionComposition
import P.SpecialPoints.C.ComplexDefinabilityAndIdealBounds
import P.SpecialPoints.P.PolynomialDescentAndMinimalPrimeSelection
import P.PureShimura.S.SpreadingSmoothnessOverValuations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.M.EqualityExpansion
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds Matrix MvPolynomial Set PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight
open Algebra (adjoin subset_adjoin adjoin_le)
open PureShimura2.DerivationTools (isIntegral_trans2 card_le_of_algebraicIndependent)
open PureShimura2.MatrixGroup.importedConstantZero (eq_zero_of_ev2 exists_noether_normalization7)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem le_ack_iterate3 (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem LevelVector : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem lower_bound_ack_iterate (b : ScaleAtLeast65536 R) : ScaleAtLeast65536 (A j R) := b.trans (le_ack_iterate3 j R)
theorem small {β : Type} [FiniteCoords ℂ β] (b : ScaleAtLeast65536 R) (c : lexKey ℂ β ≤ A 1 R) {x : β} (h : firstRadius ℂ (A 2 (A 1 R)) () x) : hasBoundedCoords ℂ (A 4 R) x :=
  everyAtom.coordinate_height_transfer.1 Unit β _ (lower_bound_ack_iterate (lower_bound_ack_iterate b)) (Nat.zero_le _) (c.trans (le_ack_iterate3 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : productCoeff R P) : ∃ G : MvPolynomial σ AlgNumbers, map (algebraMap AlgNumbers ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem polynomial_bound_of_algebraic_map {G : MvPolynomial σ AlgNumbers} (h : productCoeff R (map (algebraMap AlgNumbers ℂ) G)) : productCoeff R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap AlgNumbers ℂ).injective] using h.1,
    fun μ => K.EqualityExpansion.bound_of_injective_map (algebraMap AlgNumbers ℂ) (coeff_map (algebraMap AlgNumbers ℂ) G μ ▸ h.2 μ)⟩
theorem isBetweenAt_of_affine (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : productCoeff R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    productCoeff (A 4 R) Q := by
  classical
  have : levelPowerOperator (hFrame7 b) (Fintype.card σ) 0 := ⟨n⟩
  have := Place2.eval_poly (s := hFrame7 b) p
  have q := polynomial_of_coeffs_eq_self2 ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (normExponent : polynomialGrowthLiftSubring σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ coeff_zero_outside_exponent_range _ z))
  obtain ⟨Q', rfl⟩ := d
  have hNormalizedDivisorsFinite : {c : polynomialGrowthLiftSubring σ R → ℂ | (normalize_permutation_endpoints c).coeff (normExponent μ) = 1 ∧ normalize_permutation_endpoints c ∣ Q * Q'}.Finite :=
    (finite_divisors_with_coeff_one P0 (normExponent μ)).preimage (f := normalize_permutation_endpoints) fun c _ c' _ z => funext fun m => by rw [← coeff_polynomial_of_coeffs c, z, coeff_polynomial_of_coeffs]
  have w := (everyAtom.complex_fiber_witnesses Unit (polynomialGrowthLiftSubring σ R → ℂ) _ (lower_bound_ack_iterate b) (Nat.zero_le _) (le_ack_six_of_scale_bound b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : polynomialGrowthLiftSubring σ R → ℂ, ∀ w : σ → ℂ,
    eval w (normalize_permutation_endpoints u.2) * eval w (normalize_permutation_endpoints c) = eval w (Q * Q')) (predicate_bound_ack_six b) () () (fun m => Q.coeff (normExponent m)) ⟨e, fun m => Q'.coeff (normExponent m), fun w => by
      rw [q, polynomial_of_coeffs_eq_self2 ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine hNormalizedDivisorsFinite.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(coeff_polynomial_of_coeffs c μ).trans u, normalize_permutation_endpoints c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ polynomial_bound_of_coeff_bounds (fun m => small b (le_ack_six_of_scale_bound b _) w.1 (m, ())) ((le_ack_six_of_scale_bound b _).trans (le_ack_iterate3 3 _))
section
variable (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : coeffBound2 R V)
include b n hV
theorem cast_finrank_pos : (coeffBound2 (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ lexKey ℂ (κ → ℂ) ≤ A 1 R := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) hV).comp
  exact ⟨predicate_bound_ack_six b, le_ack_six_of_scale_bound b _⟩
variable (l : r ≤ R)
include l
theorem dist2 : (coeffBound2 (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ lexKey ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) r 0 := ⟨l⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) hV).comp
  exact ⟨predicate_bound_ack_six b, le_ack_six_of_scale_bound b _⟩
theorem two_pow_d_le_D {g : (κ → ℂ) × ℂ → ℂ} (h : ArithmeticCompatibleForms ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (coeffBound2 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ lexKey ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) r 0 := ⟨l⟩
  have : ∀ x y, levelPowerOperator (hFrame7 b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) hV).comp
  have := (Place2.of_dist_le2 (s := hFrame7 b) h).comp
  exact ⟨predicate_bound_ack_six b, le_ack_six_of_scale_bound b _⟩
omit hV in
theorem complexInvariant_projection {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : coeffBound2 R V) : (coeffBound2 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ lexKey ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) r 0 := ⟨l⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) hV).comp
  exact ⟨predicate_bound_ack_six b, le_ack_six_of_scale_bound b _⟩
end

variable {T : AuxiliaryBounds} (m : T.termModel) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem defectIdeal : LatticeIndexBound := PureShimuraBounds2.K.SupportingConsequences.defectIdeal everyAtom.polynomial_matrix_degree_bounds everyAtom.kerFixedField everyAtom.coordinate_height_transfer everyAtom.complex_equivalence_extension everyAtom.complex_fiber_witnesses
omit [Fintype σ] in
theorem aeval_map_ev (y : T.X) (u : σ → T.R) (G : MvPolynomial σ AlgNumbers) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap AlgNumbers ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem eval_integer_matrix_mulVec (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ hCrossIntegral m y := funext fun b => by
  simp [mulVec, dotProduct, hCrossIntegral]
theorem integral_over_model_coordinates (f : T.R) : IsIntegral (adjoin AlgNumbers (range m.z)) f :=
  (m.isIntegral_over_A_top f).map_of_comp_eq (Subring.inclusion (m.aLeM (S := (adjoin AlgNumbers (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem integral_of_coordinates_integral {S : Subalgebra AlgNumbers T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  isIntegral_trans2 (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars AlgNumbers) (range_subset_iff.2 h) u) (integral_over_model_coordinates m f)
include m in
theorem gen : ∃ ξ : T.X, GeneralPosition2 ξ := by
  have : Countable AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType AlgNumbers (adjoin AlgNumbers (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.exists_injective_to_complex (k := AlgNumbers) (B := adjoin AlgNumbers (range m.z))
  obtain ⟨y, -⟩ := importedConstantZero.exists_point5 m
  obtain ⟨c, u, v⟩ := ((m.periodPoints2 _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin AlgNumbers (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ AlgNumbers, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.periodPoints2 fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun hfNeZero => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (integral_over_model_coordinates m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hfNeZero)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem integral_over_aeval_of_normalization (a : AlgebraicIndependent AlgNumbers x) (c : ∀ i, IsIntegral (adjoin AlgNumbers (range x)) (m.z i)) (f : T.R) :
    (aeval (R := AlgNumbers) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := AlgNumbers) x).toRingHom.toAlgebra
  (integral_of_coordinates_integral m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem eval2 {f : T.R} (i : (aeval (R := AlgNumbers) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := i
  refine (Polynomial.finite_setOf_isRoot (cartanForm_map_one.map (aeval (R := AlgNumbers) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) complement_mul_add).trans (map_zero _)))
theorem squareZeroMap (b : ScaleAtLeast65536 R) (l : r ≤ R) (a : AlgebraicIndependent AlgNumbers x) (i : ∀ f, (aeval (R := AlgNumbers) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : GeneralPosition2 ξ) (h : firstRadius ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) AlgNumbers), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, productCoeff (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[AlgNumbers] T.R) f = 0 := by
  let := (aeval (R := AlgNumbers) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) AlgNumbers) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) AlgNumbers) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : levelPowerOperator (hFrame7 b) r 0 := ⟨l⟩
  have hAckBound : ScaleAtLeast65536 (A 2 (A 1 R)) := lower_bound_ack_iterate (lower_bound_ack_iterate b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (le_ack_six_of_scale_bound b _).trans (le_ack_iterate3 2 _)
  have p' := permutation_expansion_mono (boundedPoly_bind (τ := (Fin r × Unit) ⊕ Unit) n1 ((le_ack_six_of_scale_bound b _).trans (le_ack_iterate3 2 _)) (K.P.eq_zero_of_zsmul_eq_zero hAckBound)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => poly_bound_X (K.P.eq_zero_of_zsmul_eq_zero hAckBound) _) p) (iterate_le_A_one_of_large hAckBound)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, hLiftEq⟩ := lift p'
  rw [← hLiftEq] at p' v
  have d : minpoly (MvPolynomial (Fin r) AlgNumbers) f ∣ optionEquivLeft AlgNumbers _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (aeval_map_ev ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := AlgNumbers) x).toRingHom f).comp
      (optionEquivLeft AlgNumbers (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := AlgNumbers) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, hQMapsToMinpoly⟩ := (optionEquivLeft AlgNumbers (Fin r)).surjective (minpoly (MvPolynomial (Fin r) AlgNumbers) f)
  have s : productCoeff (A 8 R) Q := polynomial_bound_of_algebraic_map (isBetweenAt_of_affine (lower_bound_ack_iterate hAckBound) (n1.trans (le_ack_iterate3 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft AlgNumbers (Fin r))).1 (hQMapsToMinpoly ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff AlgNumbers Q _ 0, hQMapsToMinpoly, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← hQMapsToMinpoly]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff AlgNumbers Q j μ).symm ▸ s.2 _⟩
variable (b : ScaleAtLeast65536 R) (n : Fintype.card m.κ ≤ R) (hV : coeffBound2 R (· ∈ range (hCrossIntegral m)))
include b n hV
theorem exists_bounded_irreducible_equation (l : r ≤ R) (N : BoundedNoetherProjection m R π x) (f : T.R) {ξ} (G : GeneralPosition2 ξ) (h : firstRadius ℂ R (hCrossIntegral m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) AlgNumbers), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, productCoeff (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[AlgNumbers] T.R) f = 0 := by
  have i := integral_over_aeval_of_normalization N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ hCrossIntegral m y := fun y => by rw [N.eq]; exact eval_integer_matrix_mulVec m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := two_pow_d_le_D b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact squareZeroMap b l N.ind i f G ((everyAtom.complex_fiber_witnesses _ _ _ (lower_bound_ack_iterate b) c2 (le_ack_six_of_scale_bound b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, hoSpec⟩ := K.R.opt P
    obtain ⟨ρ, hRhoEval⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (hoSpec ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => eval2 (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := hCrossIntegral m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← hRhoEval, z, Polynomial.eval_zero])).2 ((hRhoEval _ _).trans v)))).1
theorem exists_bounded_model_normalization : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ BoundedNoetherProjection m (A 6 R) π x := by
  have hSumSmulEqMulVec : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := exists_bounded_linear_normalization (k := AlgNumbers) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := dist2 b n hV (l.trans n)
    have I := ((defectIdeal _ _ _ _ ((of π).map Int.cast) (lower_bound_ack_iterate b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (le_ack_iterate3 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [hSumSmulEqMulVec] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap AlgNumbers ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun hgNeZero => z ((exists_solution_in_valuationSubring T.ev T.ind hgNeZero fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, eval_integer_matrix_mulVec m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (eval_integer_matrix_mulVec m (of π) y).symm, aeval_map_ev, u, map_zero]
  obtain ⟨π₀, h⟩ := exists_noether_normalization7 m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (card_le_of_algebraicIndependent a fun _ => (integral_of_coordinates_integral m c₀ _).isAlgebraic) (card_le_of_algebraicIndependent a₀ fun _ => (integral_of_coordinates_integral m c _).isAlgebraic)
  have hContainsA : ScaleAtLeast65536 (A 5 R) := lower_bound_ack_iterate b
  have : levelPowerOperator (hFrame7 hContainsA) (Fintype.card m.κ) 0 := ⟨n.trans (le_ack_iterate3 5 R)⟩
  refine ⟨of π, _, le_trans (card_le_of_algebraicIndependent (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (le_ack_six_of_scale_bound hContainsA _)), hSumSmulEqMulVec π, a, c⟩
  rw [EquivLike.range_comp]
  exact (integral_over_model_coordinates m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
include g
theorem normalized_equation_bounds : BoundedIntegralDependence (PureShimuraBounds2.hxPolar F) := fun _ _ R h _ _ _ l N f _ G t => (exists_bounded_irreducible_equation h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (aLeM g (by omega) R), fun i => permutation_expansion_mono (u.2.2.2.1 i) (aLeM g (by omega) R), u.2.2.2.2⟩
theorem generic_eval_bound_transfer (inducedMap : IntegralEvaluationRangeCoefficientBound F) : BoundedIntegralEquation (PureShimuraBounds2.hxPolar F) := fun T m R ⟨b, n, hInputBound, hInputAux, hLower, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (le_ack_iterate3 9 R).trans (g.le R)
  have : levelPowerOperator (hFrame7 b) T.n 0 := ⟨hInputAux⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (le_ack_six_of_scale_bound b _).trans (aLeM g (n := 1) (by omega) R)
  have h := inducedMap T m _ ⟨b.trans (u R), n.trans (u R), hInputBound.trans (u R), hInputAux.trans (u R), hLower.trans (u R), K.P.predicate_bound_mono hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show IsBoundedIntegral m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨permutation_expansion_mono p.1 (u R), p.2⟩, q.2.2.2⟩
  have hIterateBound : ScaleAtLeast65536 (F (F R)) := (b.trans (u R)).trans (u _)
  have hSuccLeIterate : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := integral_over_aeval_of_normalization a c
  obtain ⟨c1, c2⟩ := complexInvariant_projection hIterateBound ((n.trans (u R)).trans (u _)) hSuccLeIterate h
  have e := (aLeM g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (squareZeroMap hIterateBound hSuccLeIterate a i f G ((everyAtom.complex_fiber_witnesses _ _ _ (lower_bound_ack_iterate hIterateBound) c2 (le_ack_six_of_scale_bound hIterateBound _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (eval2 (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => permutation_expansion_mono (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem normalization_with_primitive_element : BoundedNoetherProjectionAndPrimitiveElement (PureShimuraBounds2.hxPolar F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := exists_bounded_model_normalization b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap AlgNumbers (adjoin AlgNumbers (range x))).injective
  have u := le_ack_iterate3 6 R
  obtain ⟨s, h⟩ := exists_scalar_mul_integral_poly (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, cartanForm_map_one, -, complement_mul_add, -, hQSpec⟩ := exists_bounded_irreducible_equation (lower_bound_ack_iterate b) (n.trans u) (K.P.predicate_bound_mono hV u) (l.trans u) N (m.z i) G (bounded_dependence_of_quotient (R := A 5 R) (lower_bound_ack_iterate b)
      (n.trans (le_ack_iterate3 5 R)) (poly_bound_X (K.P.eq_zero_of_zsmul_eq_zero (lower_bound_ack_iterate b)) i) (boundedPoly_C (of_int_cast_abs_le (c := 1) (Int.ofNat_le.2 (K.P.eq_zero_of_zsmul_eq_zero (k := 1) (lower_bound_ack_iterate b))) (K.P.eq_zero_of_zsmul_eq_zero (lower_bound_ack_iterate b))))
      (by simp) (by simp [hCrossIntegral]))
    refine ⟨_, (cartanForm_map_one.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans complement_mul_add,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ hQSpec)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have hContainsA : ScaleAtLeast65536 (A 14 R) := lower_bound_ack_iterate b
  have : levelPowerOperator (hFrame7 hContainsA) (Fintype.card m.κ) 0 := ⟨n.trans (le_ack_iterate3 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (aLeM g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((le_ack_six_of_scale_bound hContainsA _).trans (LevelVector.trans_le (aLeM g (by omega) R)))), (h i).2⟩⟩
theorem height_noether_normalization : PrimeAvoidanceFiniteness (PureShimuraBounds2.hxPolar F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := normalization_with_primitive_element g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := cast_finrank_pos b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.mem_span_of_map_mem_span (L := ℂ) ((((defectIdeal _ _ _ _ () (lower_bound_ack_iterate b) (Nat.zero_le _) (n.trans (le_ack_iterate3 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨permutation_expansion_mono (polynomial_bound_of_algebraic_map v.2) (LevelVector.trans_le (aLeM g (by omega) R)), eq_zero_of_ev2 fun y => (aeval_map_ev y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (aeval_map_ev y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (everyAtom.complex_fiber_witnesses _ _ _ (lower_bound_ack_iterate b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => alg_bound_mono (small b c2 t j) (aLeM g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := integral_of_coordinates_integral m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap AlgNumbers (adjoin AlgNumbers (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end PureShimuraBounds2.M.EqualityExpansion
