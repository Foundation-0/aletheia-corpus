/- Reading edition
Develops integral coset equivalence, routing conditions, and level definability of
matrices under good specializations, proving stability under products and Frobenius
iterates and producing adjusted point data from routing hypotheses.
-/

import P.PureShimura.F.FrobeniusTwistFieldConstruction
import P.PureShimura.F.FormRelationEquivalenceProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A MvPowerSeries IsLocalRing
open TriBits (map_ringHom2 nonsing_inv bounded_det2 bounded_mul4 isLatticeAutomorphism_one isWeightTriangular_map isWeightTriangular_mul inv10 inv_map pScaling_map)
open Witness hiding lattice_automorphism_top
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
abbrev baseCase {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (_ : forAllLargePrimeData Q) {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
  [Fact p.Prime] (e : Environment D C p) : Prop := Q e 0
abbrev holdsAtLocal {Q : ∀ (_ : ℕ) {n l : ℕ}, Transfer4.WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop} (_ : ForAllLargePrimes Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p N N' m : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {P Q : CoordinateFamily e} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {h h' h₃ b : SquareMatrix e.s.N e.K}
  {r : IsRegularCoweight e.toLoc} {G G' Γ k k' : SquareMatrix e.s.N (FormalCoordinateData m e.W)} {G₀ γ : SquareMatrix e.s.N e.W} {ε : FormalCoordinateData m e.W →+* e.w.V} {φ : FormalCoordinateData m e.W →+* FormalCoordinateData m e.W}
theorem castToField_injective : Function.Injective (netParams e) := Matrix.map_injective Subtype.val_injective
theorem hEq10 (u : h ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (inv_mem_and_lie e.hH.1 u).2.1
theorem sameIntegralCoset_symm (x : e.sameIntegralCoset h h') : e.sameIntegralCoset h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (inv_mem_and_lie e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (hEq10 (mem_top4 a))]⟩
theorem sameIntegralCoset_trans (x : e.sameIntegralCoset h h') (y : e.sameIntegralCoset h' h₃) : e.sameIntegralCoset h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem sameIntegralCoset_iterate (x : e.sameIntegralCoset h h') : e.sameIntegralCoset (e.iteratedTwist b N h) (e.iteratedTwist b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, map_sigma_mem (.inr rfl) a, by rw [Loc.iteratedTwist, Loc.iteratedTwist, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem mem_G_of_doubleCoset (x : e.modularRelationBound Λ e.μ b h) : b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring → k ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := fun c =>
    map_mem_G two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := map_sigma_mem (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T e.μ (u := e.ϖ) trivial trivial))) (t c'))) (inv_mem_and_lie e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (hEq10 s), mul_nonsing_inv_cancel_left _ _ (hEq10 a)] at this
theorem canRoute_iterate (u : b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) (w : e.LocalCompatibility2 Λ b h G₀) : e.LocalCompatibility2 Λ b (e.iteratedTwist b N h) (G₀.map (e.frobeniusOnValuationRing ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := route_equalities_map_frobenius ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.iteratedTwist, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem canRoute_top (w : e.LocalCompatibility2 Λ b h G₀) : e.LocalCompatibility2 ⊤ b h G₀ := ⟨mem_top4 w.1, finiteness_consequence_of_top w.2.1, w.2.2⟩
theorem liftedPairData_top {G G' Γ} (o : LiftedPairData e.toLoc r Λ N b h h' G G' Γ) : LiftedPairData e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, canRoute_top w, canRoute_top w', q, ⟨⟨finiteness_consequence_of_top s.wn.1, finiteness_consequence_of_top s.wn.2⟩, upper_top s.up, s.stabilizer_proj_eq_of_cond_indep⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨lattice_automorphism_top (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def isGoodSpecialization : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def isDefinedAtLevel : Prop := ∀ ε, isGoodSpecialization ε → ∃ g ∈ FiniteGrowthAlgebra.G e.H Λ (⊤ : Subring ℂ), intCast_mulVec_eq e (G.map ε) = (p : ℂ) ^ N • g
theorem isDefinedAtLevel.mul (a : isDefinedAtLevel N Λ G) (b : isDefinedAtLevel N' Λ G') : isDefinedAtLevel (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem isDefinedAtLevel.survives (w : isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing φ) (a : isDefinedAtLevel N Λ G) : isDefinedAtLevel N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (fact_prime (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.frobeniusOnValuationRing x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem isDefinedAtLevel_const (u : h ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) (q : netParams e γ = (p : e.K) ^ N • h) : isDefinedAtLevel N Λ (γ.map (C : _ →+* FormalCoordinateData m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, map_mem_G two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← map_smul_matrix2, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem isDefinedAtLevel.frobTwist (w : isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing φ) (a : isDefinedAtLevel 1 Λ G) (b : isDefinedAtLevel N Λ Γ) : isDefinedAtLevel (2 * N) Λ (frobTwist φ G Γ N) := by
  have u : ∀ n : ℕ, isDefinedAtLevel N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ isDefinedAtLevel n Λ (iterate_shifted_ack_le φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [iterate_shifted_ack_le, map_one3, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.survives w :), (ih.2.survives w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : StructuralHypotheses e) (hOrderAux : PowerSeriesLiftProperties)
include E
theorem hLocW : Lift p e.frobeniusOnValuationRing := (E.output.2 p e.toLoc).2.2.2.1
theorem mem_G_of_aut_congr_one {Y : SquareMatrix e.s.N e.w.V} (a : isLatticeAutomorphism e.H Λ Y) (c : FiniteGrowthAlgebra.EntrywiseCongrMod (maximalIdeal _) Y 1) : intCast_mulVec_eq e Y ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ :=
  let ⟨_, exists_constant2, hGrowth39⟩ := E.G; (E.isAut_unipotent_real e.ι (exists_constant2.controlled_approx_of_same_point (map_natCast e.ι _ ▸ hGrowth39.map e.ι) a c)).2.2 _
theorem budget {G G' Γ h₁ h₂} (o : LiftedPairData e.toLoc r Λ N b h h' G G' Γ) (x : e.sameIntegralCoset h₁ h) (y : e.sameIntegralCoset h' h₂) : e.SizeAtMost2 N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.levelProduct.1 x
  obtain ⟨j', -, rfl⟩ := E.levelProduct.1 y
  have u : (p : e.K) ^ N • h' = h₁ * netParams e j * netParams e γ' := TriBits.smul_left_cancel_of_isRegular (isRegular_prime_in_field.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, map_smul_matrix2, map_one3, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * netParams e j')) = netParams e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ hEq10 w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem frobCompat_of_discriminant (Δ : IsUniformizerLike Λ P) : isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing Δ.a.φ := ⟨E.wittProperty, hLocW E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem derivation_compat_of_discriminant {delta5 : FrobeniusGaugeHorizontality} (nb : holdsAtLocal delta5 e.toLoc) (Δ : IsUniformizerLike Λ P) (φ i) : isGaugeCompatible e.H Δ.a (e.selectCoordinateBlock Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, hCombined3, hConstraint⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.properties_of_route
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.frobeniusOnValuationRing Δ.a.φ (.id _) Δ.F Δ.a.G G _ (selectedChart_withinBounds e u.1 f) (frobCompat_of_discriminant E Δ)
    ⟨1, (E.K Λ).one2 o (dividedPowerCond_span_prime fact_prime E.monic_relation_bound o.pad.1) Δ.a.φ, (one_mul _).symm⟩ hCombined3 (commutesWithCalc_symm_of_isUnit_det hConstraint ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (derivation_eq_zero3 (hLocW E) (E.output.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem specialization_bounds_of_asymp {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : AsympMonotone (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (eq_of_congr_all (x := e.ι) (x' := ε.comp C) fact_prime (hLocW E) (E.output.2 p e.toLoc).2.2.2.2.1.2 (fun z h => eq_zero_of_dvd_all_pow (torsion_bound_of_projection_inputs E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => dvd_iff_valuation_le4.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include hOrderAux
theorem level_three_bound_of_box_bound (a : isLatticeAutomorphism e.H Λ k) (u : netParams e (k.map constantCoeff) ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) : isDefinedAtLevel 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := isDefinedAtLevel_const (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := map_ringHom2 (map_ringHom2 (map_ringHom2 a constantCoeff) C) ε
  have n := controlled_approx_of_same_point hOrderAux fact_prime E.wittProperty (hLocW E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (mem_G_of_aut_congr_one E (bounded_mul4 (map_ringHom2 a ε) (nonsing_inv a')) fun i j => ?_) g1, ?_⟩
  · rw [← mul_inv3 a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det2 a')]
theorem isDefinedAtLevel_one_of_route (u : b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) (a : HasIndexFactorization p e.H e.μ Λ G) (w : e.LocalCompatibility2 Λ b h (G.map constantCoeff)) : isDefinedAtLevel 1 Λ G := by
  have s := mul_mem u (map_sigma_mem (.inl rfl) w.1)
  have := isDefinedAtLevel_const (m := m) (N := 1) (mul_mem (inv_mem_and_lie e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (hEq10 s)]; rfl : netParams e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := map_ringHom2 (map_ringHom2 a constantCoeff) (C : _ →+* FormalCoordinateData m e.W)
  have := this.mul (level_three_bound_of_box_bound E hOrderAux (bounded_mul4 (nonsing_inv a') a) (by
    rw [Matrix.map_mul, inv_map (bounded_det2 a')]
    exact (congrArg (netParams e) (inv_mul4 (map_ringHom2 a constantCoeff))).symm ▸ (map_one (netParams e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, pScaling_map, pScaling_map, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 a')] at this
theorem properties_of_route (hyPolar : ∀ P Q : CoordinateFamily e, FormAlgebra P Q → FormAlgebra Q P) (Δ : IsUniformizerLike Λ P) (m : CombinedMaskIndex P h b) : Δ.k.map constantCoeff ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧
    e.sameIntegralCoset h Δ.h ∧ e.LocalCompatibility2 Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, hCombined3, hConstraint⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.properties_of_route
  have q := permutationTags hOrderAux fact_prime (frobCompat_of_discriminant E Δ)
  have a := map_ringHom2 (⟨f1, fun _ _ _ => trivial⟩ : isLatticeAutomorphism e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.exists_periodGraph m
  obtain ⟨_, _, v, hVSpec⟩ := exists_close_reduction_of_rel E.monic_relation_bound u (hyPolar _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, hFirstCond, m'⟩ := E.exists_chart_after_hecke_twist m one_mem_admissibleSet ((congrArg (FieldInequalityAt · Δ.c _ _) (hkBound5 P)).mpr v)
  rw [hkBound5] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (bounded_descent_of_flatness u.1) _ _ _ _ _ E.posDef_succ_smul_sub_of_form_le (E.nat_mod2 hVSpec)).1
  have z : Δ.h * netParams e (Δ.k.map constantCoeff) = h * netParams e j * netParams e Y :=
    injective12 ((map_mul _ _ _).trans ((E.height_degree_relation (hyPolar _ _ n) u m'.2.1 (E.t y)).trans (map_mul (complexMatrixEmbedding e) _ _).symm))
  have theta_mem_projective_cone := E.controlled_approx_of_same_point u.1 y
  have k1_2 := E.dual_apply_sum_mul_eval a ((E.isAut_unipotent_real e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (netParams e _) (hEq10 i), z]
    exact mul_mem (mem_top4 (inv_mem_and_lie e.hH.1 i).1) (mul_mem m'.1 ((E.isAut_unipotent_real (.id _) theta_mem_projective_cone).2.2 _)))).2.2 _)
  have z' : h * netParams e j * netParams e Y * netParams e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, mul_inv3 a, map_one, Matrix.mul_one]
  refine ⟨k1_2, ⟨_, E.levelProduct.2 ⟨_, mul_mem (mul_mem hFirstCond theta_mem_projective_cone) (E.isAut_unipotent_real (.id _) k1_2).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, gate_input_map Δ.ok.1.wn _, ?_⟩
  have := frobenius_relation_mul (frobenius_relation_mul m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.indicator2 u.1 f).1 (uniformization_map2 hCombined3 _ q))).2 _ _ _ m'.2.2.1 y)) (commutesWithCalc_symm_of_isUnit_det (map14 hConstraint _ q) (bounded_det2 a))
  rwa [z'] at this
theorem isReduced_quotient : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.hMax2 ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem exists_factorization_of_route {frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension} (hLocal42 : holdsAtLocal frobenius_power_series_extension e.toLoc) (Δ : IsUniformizerLike Λ P) (hWidthBound : e.LocalCompatibility2 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.sameIntegralCoset h₃ Δ.h)
    {G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} (wn : HasIndexFactorization p e.H e.μ Λ G) (w : e.LocalCompatibility2 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, StructuralData p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ IsPrimrecBoundedIndex e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ isDefinedAtLevel 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * netParams e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, mulVec_eq_zero_of_det_ne_zero⟩ := sl
  obtain ⟨j, hFirstCond, rfl⟩ := E.levelProduct.1 s2
  have o := Δ.ok.1
  have hMatrixMem : netParams e j ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (netParams e j) (hEq10 w.1), ← mulVec_eq_zero_of_det_ne_zero]; exact mul_mem (inv_mem_and_lie e.hH.1 w.1).1 hWidthBound.1
  have cm : Intertwining2 e.frobeniusOnValuationRing (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := castToField_injective ((E.evaluation_eq_and_mem_of_height_bounds (mem_top4 w.1) w.2.2).1.mul_left_cancel (by
    have := hWidthBound.2.2
    rw [mulVec_eq_zero_of_det_ne_zero, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : IsLiftCompatible p e.H Δ.a e.frobeniusOnValuationRing constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [permutationTags hOrderAux fact_prime (frobCompat_of_discriminant E Δ)]; exact (E.K Λ).one2 o E.posDef_succ_smul_sub_of_form_le _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := hLocal42 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.scale2.1 (isReduced_quotient E hOrderAux) fb wn
    ⟨(E.isAut_unipotent_real (.id _) hFirstCond).1.1, fun a b c => sub_family_of_mem_group hMatrixMem a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, hYMem, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.posDef_succ_smul_sub_of_form_le y.1).2 Y y
  obtain ⟨_, exists_constant2, hGrowth39⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, level_three_bound_of_box_bound E hOrderAux a1 ?_, hFirstCond, mulVec_eq_zero_of_det_ne_zero⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det2 y2), map_mul]
  exact mul_mem hMatrixMem ((E.isAut_unipotent_real (.id _) (exists_constant2.aut hGrowth39 (exists_constant2.controlled_approx_of_same_point hGrowth39 y2 (E.hMax2 ▸ hYMem))).2).2.2 _)
theorem exists_adjusted_point_of_route {delta5 : FrobeniusGaugeHorizontality} (nb : holdsAtLocal delta5 e.toLoc) {frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension} (hLocal42 : holdsAtLocal frobenius_power_series_extension e.toLoc) (hyPolar : ∀ P Q : CoordinateFamily e, FormAlgebra P Q → FormAlgebra Q P) (Δ : IsUniformizerLike Λ P)
    (m : CombinedMaskIndex P h b) (sl : e.sameIntegralCoset h h₃) {G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} (wn : HasIndexFactorization p e.H e.μ Λ G) (w : e.LocalCompatibility2 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : FormalCoordinateData Δ.m e.W →+* FormalCoordinateData 1 e.W) (κ : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) (P' : CoordinateFamily e), isLatticeAutomorphism e.H Λ κ ∧ isWeightTriangular e.H e.μ κ ∧ isDefinedAtLevel 0 Λ κ ∧
      AsympMonotone (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ FormAlgebra P P' ∧ P'.a ∈ levelCongruenceSet D p 3 ∧ Frame2 P' h₃ b ∧
      LiesOverIdeal Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨k1_2, s1, hWidthBound⟩ := properties_of_route E hOrderAux hyPolar Δ m
  obtain ⟨ξ, κ, Y, fa, y, hYSpec, hFirstCond, mulVec_eq_zero_of_det_ne_zero⟩ := exists_factorization_of_route (r := r) E hOrderAux hLocal42 Δ hWidthBound (sameIntegralCoset_trans (sameIntegralCoset_symm sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, hCombined3, hConstraint⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.properties_of_route
  have o := Δ.ok.1
  have K := E.K Λ
  have hTopCond : isLatticeAutomorphism e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := hOrderAux p 1 _ _ fact_prime E.wittProperty (hLocW E)
  have q := permutationTags hOrderAux fact_prime r.scale2.1
  have hEstimate := graded_family_pullback K o (E.K ⊤) (selectedChart_withinBounds e u.1 f) hTopCond (derivation_compat_of_discriminant E nb Δ φ) f2 hCombined3 hConstraint le_top z.2.2.1 (z.2.1 _ r.scale2.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ IsPrimrecBoundedIndex e.H (selectCoordinateBlock Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, transport_replace_frobenius_data (pull K o (E.K ⊤) (selectedChart_withinBounds e u.1 f) hTopCond (derivation_compat_of_discriminant E nb Δ φ) E.posDef_succ_smul_sub_of_form_le y.1 y) (selectCoordinateBlock Δ.c).φ (selectCoordinateBlock Δ.c).G⟩
  have theta_mem_projective_cone := E.controlled_approx_of_same_point u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (bounded_det2 (map_ringHom2 hTopCond _)))
  obtain ⟨P', r', v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 t.lowerTail) (complexMatrixEmbedding e (h₃ * netParams e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : FormAlgebra P P' := E.trans n (formAlgebra_of_bounds r' (by
    rw [show intCast_mulVec_eq e (Y'.map e.ι) = complexMatrixEmbedding e (netParams e Y') from rfl, ← map_mul (complexMatrixEmbedding e), Matrix.mul_assoc, ← map_mul (netParams e), e1, map_mul (netParams e) (_ * _),
      ← Matrix.mul_assoc, ← mulVec_eq_zero_of_det_ne_zero, map_mul (complexMatrixEmbedding e)]
    exact u) v t)
  obtain ⟨y', a', E', s, hAuxCond, on⟩ := chartPoint_exists_witness v
  have hConstantCoeffMem : (κ * Δ.k.map ξ).map constantCoeff ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det2 (E.isAut_unipotent_real (.id _) theta_mem_projective_cone).1), e1]
    exact mul_mem (mul_mem hFirstCond k1_2) (E.isAut_unipotent_real (.id _) theta_mem_projective_cone).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, hYSpec, y.1, formRelated_of_eq_right n' s, hAuxCond, ?_, ⟨φ, f, hEstimate⟩, E', on, rfl⟩
  obtain ⟨-, hKernelSeed, F', hFCond, hFSpec⟩ := hEstimate
  exact ⟨_, E.levelProduct.2 ⟨_, hConstantCoeffMem, rfl⟩, isWeightTriangular_map (isWeightTriangular_map hKernelSeed _) _, mul_mem (mem_top4 w.1) ((E.isAut_unipotent_real (.id _) hConstantCoeffMem).2.2 _), Δ.c, _, eq_of_heightBound v s, φ, _, f,
    uniformization_map2 hFCond _ q, frobenius_relation_mul w.2.2 (map14 hFSpec _ q)⟩

end PureShimura2.LatticeModel.Y
