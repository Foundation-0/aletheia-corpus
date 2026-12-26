/- Reading edition
Bundles Frobenius-lift data for local charts, defines when two charts correspond through a
ring map and matrix, and proves uniqueness, composition, injectivity and lifting results
for points close modulo a uniformizer.
-/

import P.PureShimura.P.PAdicCloseHomomorphismTransport
import P.PureShimura.W.WittFamilyEquivalenceAndChartPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits K A
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d M M' M'' : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q : CoordinateFamily e} {α : SquareMatrix D.n ℚ} {η : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
  {a : GaussianRayAgreement e.w C e.s M} {b : GaussianRayAgreement e.w C e.s M'} {c c' : GaussianRayAgreement e.w C e.s 3} {h h' : SquareMatrix e.s.N ℂ} {φ : b.R →+* a.R} {Γ : SquareMatrix e.s.N a.R}

variable (e) in
abbrev intCast_mulVec_eq : SquareMatrix e.s.N e.w.V →+* SquareMatrix e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def selectCoordinateBlock : LocalAlgebraicChart e.s.N e.s.m a.R := e.selectCoordinateBlock a (Classical.epsilon (normProduct.Lift a))
theorem ignoreExtra (m : a ∈ e.𝒜 M) : normProduct.Lift a (Classical.epsilon (normProduct.Lift a)) := Classical.epsilon_spec (exists_frobeniusLift e m)
theorem bounded_descent_of_flatness (m : a ∈ e.𝒜 M) : (selectCoordinateBlock a).withinBounds p e.H e.μ ⊤ := selectedChart_withinBounds e m (ignoreExtra m)
variable (e) in
structure StructuralHypotheses : Prop where
  K : ∀ Λ, KeyAssumptions p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, IsLiftCompatible p e.H (selectCoordinateBlock a) e.frobeniusOnValuationRing x G) ∧ ∀ G, IsLiftCompatible p e.H (selectCoordinateBlock a) e.frobeniusOnValuationRing x G → HasIndexFactorization p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, IsLiftCompatible p e.H (selectCoordinateBlock a) e.frobeniusOnValuationRing x' G' → IsPrimrecBoundedIndex e.H (selectCoordinateBlock a) (Ideal.span {(p : e.W)}) x x' Y → Intertwining2 e.frobeniusOnValuationRing G G' Y
  G : ∃ c, hgLe2 e.H c ∧ IsUnit (c.factorial : e.W)
  output : boundedFiberWitnesses
  hk : ∀ (P : CoordinateFamily e) c x h, FieldInequalityAt P c x h → ∀ η ∈ e.hImageMem4, (∃ c' x' h', FieldInequalityAt (P.rightMulA η) c' x' h') ∧
    ∀ c' x' h', FieldInequalityAt (P.rightMulA η) c' x' h' → ∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.w.V.toSubring, isWeightTriangular e.H e.μ k ∧ h = h' * k
  formLeft : ∀ P Q : CoordinateFamily e, IntegralChangeOfBasis P Q → ∀ η ∈ LinearGroup D p, IntegralChangeOfBasis (P.rightMulA η) (Q.rightMulA η)
theorem holds_of_components (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) (output : boundedFiberWitnesses) (red : AdaptedPolynomialBasis) : forAllLargePrimeData fun e _ => StructuralHypotheses e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := codeBit_closed ty nat hgZero2 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨finiteness_branch_of_auxiliary_results, h3⟩ := exists_constant2 idealUnit g.hH.1
  obtain ⟨cRed, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + cRed, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := output.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex), fun M a m x => (h2 ⊤ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ _ _ (bounded_descent_of_flatness m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨finiteness_branch_of_auxiliary_results, h3, isUnit_factorial_of_lt_prime3 fact_prime (by omega) w.2.1⟩, output,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure FrobeniusCompatibility2 (α : SquareMatrix D.n ℚ) : Prop where
  aut : isLatticeAutomorphism e.H ⊤ Γ
  add7 : idealNorm e.toLoc (selectCoordinateBlock a) (selectCoordinateBlock b) φ Γ
  ul : LiftingProperty p φ
  fb : ∀ x G G', IsLiftCompatible p e.H (selectCoordinateBlock a) e.frobeniusOnValuationRing x G → IsLiftCompatible p e.H (selectCoordinateBlock b) e.frobeniusOnValuationRing (x.comp φ) G' → Intertwining2 e.frobeniusOnValuationRing G G' (Γ.map x)
  on : ∀ x y E, a.On2 x y E → ∃ E', b.On2 (x.comp φ) (translateWitt α y) E' ∧ E' * ratMatrixToComplex α = intCast_mulVec_eq e (Γ.map x) * E
theorem eq_of_period_matching {x x' y E E'} (u : a.On2 x y E) (v : a.On2 x' y E') (n : ResiduallyEqual x x') : x = x' :=
  ((a.additional_joint_input_proof x y E u y).1 (chartClose_refl (inChart_of_onChart u))).unique ⟨⟨E, u⟩, ResiduallyEqual.refl2⟩ ⟨⟨E', v⟩, n⟩
theorem exists_uniformizer_of_bounded {x x' : a.R →+* e.w.V} (n : ResiduallyEqual x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ AsympMonotone (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.intervalProjection2
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := hMax2 (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (map_span_p_le y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, valuation_p2]; exact weight_polynomial_matrix_bound (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ close_reductions_iff.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem hkBound5 (P : CoordinateFamily e) : P.rightMulA 1 = P := congrArg (CoordinateFamily.mk P.y · P.E) (mul_one _)
theorem one_mem_admissibleSet : 1 ∈ e.hImageMem4 := ⟨1, 1, 1, one_mem_levelSet, absoluteHeight_self, by rw [adelic_map_one, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [rat_cast_single_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem mem_auxGenerators_of_mem_admissible (m : η ∈ e.hImageMem4) : η ∈ LinearGroup D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ gen_mul_mem (mem_gen_of_admissible u) k.1
theorem conj_mem_level_three_of_isogeny (h3 : 3 < p) (u : IsBoundedIsogeny D D d α) (k : η ∈ levelCongruenceSet D p (3 * (d * d))) : auxWidth p α * (η * auxWidth p α⁻¹) ∈ levelCongruenceSet D p 3 := by
  have s : ∀ κ ∈ levelCongruenceSet D p (3 * (d * d)), congruentModAwayFromP 3 (auxWidth p α * (κ * auxWidth p α⁻¹)) 1 := fun κ k => by
    have := congruentMod_mul_of_denominators u.1 u.1 (fun _ => entry_bound_of_admissible u) (fun _ => entry_bound_of_admissible (admissible_inv u)) k.2.1
    rwa [one_mul, padic_mul_inv_of_admissible u] at this
  refine ⟨gen_mul_mem (mem_gen_of_admissible u) (gen_mul_mem k.1 (mem_gen_of_admissible (admissible_inv u))), s _ k, congruent_one_zero_iff.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, padic_inv_eq_of_admissible u, inv_eq_right_inv (padic_inv_mul_of_admissible u), mul_assoc]
  exact (congruentMod_iff_entry_bounds.1 (s _ (levelSet_inv_mem h3 k)) q).entry_bound_one_of_close (norm_natCast_le_one5 q 3) one_entries_norm_le_one

variable (E : StructuralHypotheses e)
include E
theorem StructuralHypotheses.monic_relation_bound : 3 < p := (E.K ⊤).hp.2
theorem StructuralHypotheses.v : TorsionApproximation p e.w.V := (E.output.2 p e.toLoc).2.2.1
theorem StructuralHypotheses.wittProperty : TorsionApproximation p e.W := (E.output.2 p e.toLoc).2.1
theorem StructuralHypotheses.posDef_succ_smul_sub_of_form_le : isChartPlace p (Ideal.span {(p : e.W)}) p := dividedPowerCond_span_prime fact_prime E.monic_relation_bound E.wittProperty
theorem StructuralHypotheses.hMax2 : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.output.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem StructuralHypotheses.nat_mod2 {R : Type} [CommRing R] {x x' : R →+* e.W} (n : ResiduallyEqual (e.ι.comp x) (e.ι.comp x')) : AsympMonotone (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.hMax2 ▸ fun u => (close_reductions_iff.2 n f).not_ge ((map_one e.v.ν).ge.trans (dvd_iff_valuation_le4.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem StructuralHypotheses.t {R : Type} [CommRing R] {m : ℕ} {a : LocalAlgebraicChart e.s.N m R} {x x' : R →+* e.W} {Y} (y : IsPrimrecBoundedIndex e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, isSmall_prime_of_three_lt E.monic_relation_bound, map24 _ y (map_span_p_le _)⟩
theorem StructuralHypotheses.indicator2 (m : a ∈ e.𝒜 M) {ψ} (f : normProduct.Lift a ψ) {x G} : IsLiftCompatible p e.H (e.selectCoordinateBlock a ψ) e.frobeniusOnValuationRing x G ↔ IsLiftCompatible p e.H (selectCoordinateBlock a) e.frobeniusOnValuationRing x G :=
  have l := (E.output.2 p e.toLoc).2.2.2.1
  ⟨crystal_condition_indep_of_lift e (E.K ⊤) m f (ignoreExtra m) E.wittProperty l, crystal_condition_indep_of_lift e (E.K ⊤) m (ignoreExtra m) f E.wittProperty l⟩
theorem StructuralHypotheses.valuation_condition_algebraic_iff (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : IsBoundedIsogeny D D d α) (o : normProduct.Over a b φ g α) :
    FrobeniusCompatibility2 a b φ g.1 α := by
  have idealUnit : isLatticeAutomorphism e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, isGaugeCompatible e.H (selectCoordinateBlock a) (selectCoordinateBlock b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have add7 : idealNorm e.toLoc (selectCoordinateBlock a) (selectCoordinateBlock b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (bounded_descent_of_flatness m) A _ _ _ ⊤ φ _ (bounded_descent_of_flatness m') fl
  refine ⟨idealUnit, add7, fun A _ I π x y d => (E.K ⊤).main_bound_of_auxiliary_inputs (bounded_descent_of_flatness m) d (bounded_descent_of_flatness m') idealUnit (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, hPsi⟩ := e.approxData.nat M M' a m b m' φ g α d c u o _ (ignoreExtra m')
    obtain ⟨Y, y, rfl⟩ := (E.indicator2 m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := add7 _ _ _ (x.comp ψ) (e.frobeniusOnValuationRing.comp x) Y Y' E.posDef_succ_smul_sub_of_form_le y.1 (transport_replace_frobenius_data y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix hPsi).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [onChart_matrix_unique E.monic_relation_bound l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem StructuralHypotheses.comp {c : GaussianRayAgreement e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : FrobeniusCompatibility2 a b φ Γ 1) (o' : FrobeniusCompatibility2 b c φ' Γ' α) :
    FrobeniusCompatibility2 a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨bounded_mul4 (map_ringHom2 o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (bounded_descent_of_flatness m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.add7 A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.add7 A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, hZ, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, hWidthBound, rfl⟩ := o.ul A I π x z d hZ
    exact ⟨w, hWidthBound, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [Intertwining2, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [rational_action_one] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, rat_cast_single_one, Matrix.mul_one]⟩
theorem StructuralHypotheses.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : FrobeniusCompatibility2 a b φ Γ α) {x x' : a.R →+* e.w.V} (n : ResiduallyEqual x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := exists_uniformizer_of_bounded n; Witness.inj E.v (E.K ⊤) (bounded_descent_of_flatness m) (bounded_descent_of_flatness m') o.ul u v w z
theorem StructuralHypotheses.exists_integral_lift_of_comp_eq (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : FrobeniusCompatibility2 a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := exists_close_lift_of_etale E.output EtaleLifting.levelSubgroupEtaleReduction_holds e.toLoc a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2 z
  obtain ⟨w, hWidthBound, rfl⟩ := o.ul _ _ _ y x E.posDef_succ_smul_sub_of_form_le (congMod_symm (E.nat_mod2 (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.symm_trans ResiduallyEqual.refl2).symm_trans (close_reductions_iff.1 (valuation_sub_lt_one_of_congr (isSmall_prime_of_three_lt E.monic_relation_bound).lowerTail fun f =>
    map_span_p_le e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (hWidthBound f) :)))) u, rfl⟩
theorem StructuralHypotheses.eq_of_heightBound {x x'} (u : FieldInequalityAt P c x h) (v : FieldInequalityAt P c x' h') (n : ResiduallyEqual x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', a', F', w', k', o'⟩ := chartPoint_exists_witness v
  obtain ⟨d, cd, α, hk, t1, t2, hTSpec⟩ := eq_trans (eq_symm w) w'
  obtain ⟨γ, g, rfl⟩ := exists_congruence_of_height hk cd three_pos (finiteness_branch_of_auxiliary_results E.monic_relation_bound) (mem_level_of_mul_mem E.monic_relation_bound k ((show a' = _ from t2) ▸ k'))
  have hComposite4 := chart_of_action g (show c.On2 x' (act2 γ y) F' from mulVec_castInt_eq γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := eq_of_period_matching o hComposite4 n
  exact ⟨rfl, left_cancel_of_onChart o (by
    rw [← show h' * (F' * ratMatrixToComplex (castMap2 γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans hTSpec, ← onChart_matrix_unique E.monic_relation_bound dvd_rfl o hComposite4])⟩
theorem StructuralHypotheses.monoElt {x x'} (u : FieldInequalityAt P c x h) (u' : FieldInequalityAt (P.rightMulA η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, FrobeniusCompatibility2 a c φ Γ 1 ∧
    FrobeniusCompatibility2 a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * intCast_mulVec_eq e (Γ.map z) = h' * intCast_mulVec_eq e (Γ'.map z) ∧ ∀ Q z' k k', IntegralChangeOfBasis Q P →
      ResiduallyEqual z z' → FieldInequalityAt Q c (z'.comp φ) k → k * intCast_mulVec_eq e (Γ.map z') = k' * intCast_mulVec_eq e (Γ'.map z') → FieldInequalityAt (Q.rightMulA η) c' (z'.comp φ') k' := by
  have h3 := E.monic_relation_bound
  obtain ⟨y, a₀, F, w, hW, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', a', F', w', hWAlt, o'⟩ := chartPoint_exists_witness u'
  obtain ⟨d, cd, β, hk, (rfl : y' = translateWitt β y), (rfl : a' = auxWidth p β * (a₀ * η)), (t : h' * F' * ratMatrixToComplex β = h * F)⟩ :=
    eq_trans (eq_symm (eq_mul_right w η)) w'
  have X := mem_domain_of_inChart (inChart_of_onChart o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, hA, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.approxData.exists_lift_over 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, minimalActivityWeight, hXi, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.approxData.exists_lift_over 1 d 1 y c u.1 x F c1 cd (admissible_one2 hk.1) X ((rational_action_one y).symm ▸ o)
  obtain ⟨f, hF, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.approxData.meet _ a hA b minimalActivityWeight ξ hXi y G G' s s'
  have hComp := E.comp minimalActivityWeight (E.valuation_condition_algebraic_iff hF minimalActivityWeight l c1 absoluteHeight_self r') (E.valuation_condition_algebraic_iff minimalActivityWeight u.1 l c1 absoluteHeight_self v')
  have hComposite4 := E.comp hA (E.valuation_condition_algebraic_iff hF hA l c1 absoluteHeight_self r) (E.valuation_condition_algebraic_iff hA u'.1 l cd hk v)
  refine ⟨_, f, hF, z, _, _, _, _, β, hComp, hComposite4, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨pairedRowProduct, p1, cartanForm_map_one⟩ := hComp.on z y _ s''
    obtain ⟨BinaryField, p2, complement_mul_add⟩ := hComposite4.on z y _ s''
    rw [rational_action_one] at p1
    refine left_cancel_of_onChart s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← cartanForm_map_one, ← complement_mul_add, rat_cast_single_one, Matrix.mul_one, onChart_matrix_unique h3 dvd_rfl p1 o, onChart_matrix_unique h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := chartPoint_exists_witness q
  obtain ⟨γ, g, sp, cg⟩ := coherent_of_rel h3 R (related_of_eq w₁) (related_of_eq w) k₁ hW (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨hS, G₁, s₁, n'⟩ := exists_onChart_of_close s'' (chartClose_symm sp)
  obtain ⟨pairedRowProduct, p1, cartanForm_map_one⟩ := hComp.on hS _ _ s₁
  obtain ⟨BinaryField, p2, complement_mul_add⟩ := hComposite4.on hS _ _ s₁
  rw [rational_action_one] at p1
  obtain rfl := E.inj hF u.1 hComp (n'.symm_trans n) (eq_of_period_matching p1 (onChart_action_of_congruence g o₁) fun f => n'.symm_trans n _)
  have κ := levelSet_mul_mem (levelSet_mul_mem (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g)) k₁) (levelSet_inv_mem h3 hW)
  refine heightBound_of_chart u'.1 (eq_trans (eq_mul_right w₁ η) ⟨_, cd.mul_left c1, _, isogeny_trans hk (height_of_mem_congruence g), by rw [rational_action_mul, mulVec_castInt_eq]; rfl, ?_, ?_⟩)
    (levelSet_mul_mem (conj_mem_level_three_of_isogeny h3 hk ⟨κ.1, sq d ▸ gen_mul_inv h3 hW.1 ▸ congr_mul_right (congruent_one_zero_iff.1 hW.2.2) cg, κ.2.2⟩) hWAlt) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [adelic_map_mul, mul_assoc]
    rw [← mul_assoc _ (auxWidth p β), padic_inv_mul_of_admissible hk, one_mul, ← mul_assoc _ a₀, gen_inv_mul h3 hW.1, one_mul]
  · change k' * BinaryField * _ = k * F₁
    rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc k', complement_mul_add, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← cartanForm_map_one, rat_cast_single_one, Matrix.mul_one,
      onChart_matrix_unique h3 dvd_rfl p1 (onChart_action_of_congruence g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← castGL_inv, ratMatrix_inv_mul_of_isogeny (height_of_mem_congruence g), Matrix.mul_one]

end PureShimura2.LatticeModel.Witness
