/- Reading edition
Collects lemmas on level congruences, network changes and frame factorizations, relating
product-coefficient conditions to lower-triangular matrices and building uniqueness and
existence of projective torus parametrizations.
-/

import P.PureShimura.N.NilpotentExponentialsAndAdicLifting
import P.PureShimura.F.FormRelationEquivalenceProperties
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.T
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits Witness K A MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
open Transfer4 (logT CoordDual queryKey)

variable {D : Datum2} {C : D.ThetaFamilyData} {p d M M' B : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q Q' : CoordinateFamily e} {y y' : Vec2 D.n ℝ} {F F' : EnvironmentMatrix e}
  {a a' k k' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {α : SquareMatrix D.n ℚ} {c c' : GaussianRayAgreement e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : SquareMatrix e.s.N ℂ}
  {j Y : SquareMatrix e.s.N e.w.V} {Z : Vec2 e.s.N e.w.V} {z : Vec2 e.s.N ℂ}
theorem height_p_power_of_coprime {i : ℕ} (u : IsBoundedIsogeny D D (d * p ^ i) α) (cd : d.Coprime p) (m : auxWidth p α ∈ levelCongruenceSet D p 3) : IsBoundedIsogeny D D (p ^ i) α := by
  have k : ∀ α : SquareMatrix D.n ℚ, (∃ A, queryKey A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, densityProperty q 1 (auxWidth p α)) → ∃ A, queryKey A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => mem_all_valuation_iff_integral.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact not_dvd_den_of_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := absoluteHeight_iff.1 u
  exact absoluteHeight_iff.2 ⟨pow_pos fact_prime.pos i, h1, h2, h3, k α h4 fun _ => entry_bound_one_of_mem_levelSet m, k _ h5 fun q => padic_inv_eq_of_admissible (p := p) u ▸ congruent_one_zero_iff.1 m.2.2 q⟩
theorem mem_level_three_of_dvd (l : 3 ∣ M) (m : a ∈ levelCongruenceSet D p M) : a ∈ levelCongruenceSet D p 3 := ⟨m.1, congr_of_dvd4 l m.2.1, m.2.2⟩
theorem div_theta_pow_invariant {v : Transfer4.RulePiece p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : CoordDual C v M n f) (g : γ ∈ D.level2 M) (m : y ∈ D.X) (i) :
    f (act2 γ y) / C.θ 3 (act2 γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (mulVec_castInt_eq γ y ▸ (height_of_mem_congruence g).2.1.2 y m)).2 ⟨γ, roundedWeight_le_scaled l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem congruent_quotient (u : a ∈ levelCongruenceSet D p M) (u' : a' ∈ levelCongruenceSet D p M) (m : k ∈ levelCongruenceSet D p 3) (m' : k' ∈ levelCongruenceSet D p 3) {b} (i : b ∈ levelCongruenceSet D p 3)
    (t : congruentModAwayFromP M (b * (a * k)) (a' * k')) : congruentModAwayFromP M b (k' * k⁻¹) := by
  have := congr_mul_right (congruent_one_zero_iff.1 m.2.2) (sameValueAt_trans (sameValueAt_symm (congruentMod_mul_left (fun _ => entry_bound_one_of_mem_levelSet i) (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet m) u.2.1)))
    (sameValueAt_trans t (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, gen_mul_inv h3 m.1, mul_one] at this
theorem rel_iff_exists_congruence (L : logT p M) (r : HasLocalFactorNetwork M k P y F) : HasLocalFactorNetwork M k P y' F' ↔ ∃ γ ∈ D.level2 M, y' = act2 γ y ∧ F' * ratMatrixToComplex (castMap2 γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), hEstimate13⟩ := eq_trans (eq_symm w) w'
    have i := mem_level_of_mul_mem h3 (levelSet_mul_mem (mem_level_three_of_dvd L.2.1 u) m) (t2 ▸ levelSet_mul_mem (mem_level_three_of_dvd L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := exists_congruence_of_height hk cd L.1 L.2.2 ⟨i.1, gen_mul_inv h3 m.1 ▸ congruent_quotient h3 u u' m m i (t2 ▸ congr_refl2), i.2.2⟩
    exact ⟨γ, g, t1.trans (mulVec_castInt_eq _ _), hEstimate13⟩
  · have i := levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 (roundedWeight_le_scaled L.2.1 g))
    exact ⟨m, _, levelSet_mul_mem ⟨i.1, congruent_one_of_mem_congruence g fact_prime, i.2.2⟩ u, eq_trans w (eq_of_congruence_subgroup (roundedWeight_le_scaled L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem exists_network_change_coprime (L : logT p M) (r : HasLocalFactorNetwork M k P y F) (s : IntegralChangeOfBasis P Q) (m0 : 0 < M') (hMem8 : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', HasLocalFactorNetwork M k Q y' F' ∧ normProduct.SubFamily e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := rel_symm h3 s
  obtain ⟨γ, g, sp, cg⟩ := coherent_of_rel h3 (rel_symm h3 s) (related_of_eq t) (related_of_eq w) i (levelSet_mul_mem (mem_level_three_of_dvd L.2.1 u) m) M' m0 hMem8
  have i' := levelSet_mul_mem (levelSet_mul_mem (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g)) i) (levelSet_inv_mem h3 m)
  have q : auxWidth p (castMap2 γ) * Q'.a * k⁻¹ * k = auxWidth p (castMap2 γ) * Q'.a := by rw [mul_assoc, gen_inv_mul h3 m.1, mul_one]
  have v := eq_modularAction Q' (Nat.coprime_one_left p) (height_of_mem_congruence g)
  rw [← q, mulVec_castInt_eq] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, gen_mul_inv h3 m.1 ▸ congruent_quotient h3 one_mem_levelSet u m m i' (by rw [one_mul, q]; exact congr_of_dvd4 l cg), i'.2.2⟩,
    eq_trans t v⟩, sp⟩
theorem exists_network_of_change (L : logT p M) (r : HasLocalFactorNetwork M k P y F) (s : IntegralChangeOfBasis P Q) : ∃ y' F', HasLocalFactorNetwork M k Q y' F' :=
  (exists_network_change_coprime h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem exists_equalizer_translate {i : ℕ} (l : 3 ∣ M) (r : HasLocalFactorNetwork M k P y F) (v : SingleStepContraction (p ^ i) P Q) (r' : HasLocalFactorNetwork M k' Q y' F') :
    ∃ α ∈ diagonalEqualizer D i M (k' * k⁻¹), y' = translateWitt α y ∧ F' * ratMatrixToComplex α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', hBetaRel, (t1 : y' = _), (t2 : a' * k' = _), (hEstimate13 : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, hBetaSpec, (s1 : _ = translateWitt β y), (s2 : _ = _ * (a * k)), (mulVec_eq_zero_of_det_ne_zero : _ = F)⟩ := eq_symm w
  obtain ⟨α, hAlphaSpec, r1, r2, hPowLe45⟩ := v
  have q : auxWidth p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, adelic_map_mul, adelic_map_mul, mul_assoc, mul_assoc]
  have i := mem_level_of_mul_mem h3 (levelSet_mul_mem (mem_level_three_of_dvd l u) m) (q ▸ levelSet_mul_mem (mem_level_three_of_dvd l u') m')
  exact ⟨β' * α * β, ⟨height_p_power_of_coprime (mul_right_comm d' _ d ▸ isogeny_trans (isogeny_trans hBetaRel hAlphaSpec) hBetaSpec) (c'.mul_left c) i, congruent_quotient h3 u u' m m' i (q ▸ congr_refl2)⟩,
    by rw [rational_action_mul, rational_action_mul, t1, r1, s1], by rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEstimate13, hPowLe45, mulVec_eq_zero_of_det_ne_zero]⟩
theorem frame_factor_of_conductor_bound (l : 3 ∣ M) (r : HasLocalFactorNetwork M k P y F) (u : FieldInequalityAt P c x h) : ∃ F₀, c.On2 x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := chartPoint_exists_witness u
  obtain ⟨γ, g, rfl, t⟩ := (rel_iff_exists_congruence h3 (k := 1) ⟨three_pos, dvd_rfl, finiteness_branch_of_auxiliary_results h3⟩ ⟨one_mem_levelSet, _, levelSet_mul_mem (mem_level_three_of_dvd l v) m, by rwa [mul_one]⟩).1
    ⟨one_mem_levelSet, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, chart_of_action g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev lowerUnit (Z : Vec2 e.s.N e.w.V) : Vec2 e.s.N ℂ := e.w.V.subtype ∘ Z
theorem product_coeff_exp_neg_iff {s : TaggedSlotIndex} {F : Frame2 s D} {z} : productCoeff s (ex s.H (-z) * F) 0 y ↔ productCoeff s F z y := by rw [productCoeff, neg_zero, TaggedIndex.ex_zero, Matrix.one_mul, productCoeff]
theorem product_coeff_mul_auto (lx : FrameRigidityStatement) {s : TaggedSlotIndex} {F : Frame2 s D} {q : SquareMatrix s.s.N ℂ} (h : productCoeff s F 0 y) (a : Lie.isAutomorphismMatrix s.H.L q) (f : isWeightTriangular s.H s.μ q) :
    productCoeff s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem exists_lower_triangular_frame_ratio (lx : FrameRigidityStatement) {s : TaggedSlotIndex} {F F' : Frame2 s D} (h : productCoeff s F 0 y) (h' : productCoeff s F' 0 y) : ∃ q : SquareMatrix s.s.N ℂ, isWeightTriangular s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem product_coeff_of_chart2 (o : c.On2 x y F) : productCoeff e.toTaggedSlotIndex F 0 y :=
  ⟨mem_domain_of_inChart (inChart_of_onChart o), by rw [neg_zero, TaggedIndex.ex_zero, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem product_coeff_iff_lower_triangular (lx : FrameRigidityStatement) (u : FieldInequalityAt P c x h) (q : g * h = κ) (t : Lie.isAutomorphismMatrix e.H.L κ) : productCoeff e.toTaggedSlotIndex (g * P.E) 0 P.y ↔ isWeightTriangular e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := chartPoint_exists_witness u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := exists_lower_triangular_frame_ratio lx (F' := κ * F) (product_coeff_of_chart2 o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [left_cancel_of_onChart o v]
  · obtain ⟨d, -, α, hk, (s : _ = translateWitt α y), -, (r : _ = h * F)⟩ := eq_symm w
    exact s ▸ (lx D _ _ _ (product_coeff_mul_auto lx (product_coeff_of_chart2 o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem lower_triangular_cast_iff : isWeightTriangular e.H e.μ (intCast_mulVec_eq e j) ↔ isWeightTriangular e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => isWeightTriangular_map f _⟩
theorem val_p_pow (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) valuation_p2)
theorem exists_nilpotent_of_block (s : Condition e B z) : ∃ Z, z = lowerUnit e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z hDataZ using fun i => (dvd_iff_valuation_le4 (e := e.toLoc) (t := ⟨z i, (e.hMemIff14 _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (weight_polynomial_matrix_bound (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (val_p_pow B).ge)
  obtain rfl : z = lowerUnit e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (hDataZ i)
  have := Matrix.map_injective Subtype.val_injective (((ad_cube_map_ringHom e.w.V.subtype).symm.trans s.1).trans (map_zero (intCast_mulVec_eq e)).symm)
  rw [L.ad_smul, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ projection_zero_of_neg_eigenvector))⟩
theorem block_statements_of_torsion_inputs (t : ad e.H.L _ Z ^ 3 = 0) : Condition e B (lowerUnit e ((p : e.w.V) ^ B • Z)) :=
  ⟨(ad_cube_map_ringHom _).trans ((congrArg (intCast_mulVec_eq e) (scheme_bound_of_valuation_and_height t _)).trans (map_zero _)), fun i => (dvd_iff_valuation_le4.1 (dvd_mul_right _ (Z i))).trans_eq (val_p_pow B)⟩
theorem eval_constantCoeff_compatible {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    ResiduallyEqual (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (not_isUnit_eval_sub_constantCoeff ev (ψ f))
variable (e) in
structure CompatibleModelSystem : Prop extends StructuralHypotheses e where
  lx : FrameRigidityStatement
  hProd5 : ∀ {P Q : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q P ∧ ∀ c x h c' x' h', FieldInequalityAt P c x h → FieldInequalityAt Q c' x' h' → IsUnit h → isWeightTriangular e.H e.μ (h⁻¹ * h') → LatticeModel.Eq P Q
namespace CompatibleModelSystem
variable (E : CompatibleModelSystem e)
include E
theorem hRelation3 : TaggedIndex e.H e.μ e.w.V := (E.K ⊤).hRelation3 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem isChartPlace_span_prime : isChartPlace p (Ideal.span {(p : e.w.V)}) p := dividedPowerCond_span_prime fact_prime E.monic_relation_bound E.v
theorem composeLeft {x'} (u : FieldInequalityAt P c x h) (v : FieldInequalityAt P c' x' h') : ∃ j, isLatticeAutomorphism e.H ⊤ j ∧ isWeightTriangular e.H e.μ j ∧ h = h' * intCast_mulVec_eq e j := by
  obtain ⟨j, hFirstCond, hSecondCond, hCubic⟩ := (E.hk P c _ _ u 1 one_mem_admissibleSet).2 _ _ _ ((hkBound5 P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, hjMem, rfl⟩ := (FiniteGrowthAlgebra.exists_unit_preimage_of_mem_G (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge hFirstCond
  exact ⟨j, (E.isAut_unipotent_real e.ι hjMem).1, lower_triangular_cast_iff.1 hSecondCond, hCubic⟩
theorem hOrderAux (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : isLatticeAutomorphism e.H ⊤ j) (u : FieldInequalityAt Q c x (h * intCast_mulVec_eq e j)) :
    productCoeff e.toTaggedSlotIndex (h⁻¹ * Q.E) (lowerUnit e Z) Q.y ↔ isWeightTriangular e.H e.μ (ex e.H (-Z) * j) := by
  rw [← product_coeff_exp_neg_iff, ← Matrix.mul_assoc, ← lower_triangular_cast_iff]
  exact product_coeff_iff_lower_triangular E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.hRelation3.map_ex e.w.V.subtype (-Z)).symm) (map_ringHom2 (bounded_mul4 (adExp_preserves_of_irreducibleClosed (Λ := ⊤) E.hRelation3 (ad_cube_zero_neg t) fun _ _ => trivial) a) _).1
theorem eq (n : FormAlgebra P Q) (l : HasCompatibleGaloisLift P h) (l' : HasCompatibleGaloisLift Q h) : LatticeModel.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (intCast_mulVec_eq e)
  refine (E.hProd5 n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact isWeightTriangular_mul (inv10 (isWeightTriangular_map f _) ((isUnit_iff_isUnit_det _).1 t)) (isWeightTriangular_map f' _)
theorem ignoreExtra (t : ad e.H.L _ Z ^ 3 = 0) (l : HasCompatibleGaloisLift P h) (s : SlotIndex P h (lowerUnit e Z) Q) : HasCompatibleGaloisLift Q (h * ex e.H (lowerUnit e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := formRelated_exists_witness s.1
  obtain ⟨r, r1, r2, hPowLe45⟩ := E.composeLeft v u
  have w := bounded_mul4 (bounded_mul4 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (nonsing_inv (y.isAut_unipotent_real E.v (E.K ⊤) (bounded_descent_of_flatness v.1)).1)
  obtain rfl : g = h * intCast_mulVec_eq e (j * r * Y⁻¹) := by
    rw [← (E.mul_transport_inv_cancel (k := g) (bounded_descent_of_flatness v.1) y).2, hPowLe45, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.hRelation3.map_ex]
  refine ⟨i.mul (map_ringHom2 (adExp_preserves_of_irreducibleClosed (Λ := ⊤) E.hRelation3 t fun _ _ => trivial) _).1.1, c', z', _,
    (bounded_mul4 (adExp_preserves_of_irreducibleClosed (Λ := ⊤) E.hRelation3 (ad_cube_zero_neg t) fun _ _ => trivial) w).1, (E.hOrderAux t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (exp_neg_mul_exp_eq_one E.hRelation3 t), one_mul]
theorem model_hom_ext_of_projection (t : ad e.H.L _ Z ^ 3 = 0) (l : HasCompatibleGaloisLift P h) (s : SlotIndex P h (lowerUnit e Z) Q) (s' : SlotIndex P h (lowerUnit e Z) Q') : LatticeModel.Eq Q Q' :=
  E.eq (E.trans (E.hProd5 s.1).1 s'.1) (E.ignoreExtra t l s) (E.ignoreExtra t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : isLatticeAutomorphism e.H ⊤ j) (f : isWeightTriangular e.H e.μ j) (u : FieldInequalityAt P c x (h * intCast_mulVec_eq e j))
    (y : IsPrimrecBoundedIndex e.H (selectCoordinateBlock c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : isWeightTriangular e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, SlotIndex P h (lowerUnit e Z) Q) ∧ ∀ Q, SlotIndex P h (lowerUnit e Z) Q → FieldInequalityAt Q c x' (h * intCast_mulVec_eq e (j * Y⁻¹)) := by
  have y : T e.toLoc (selectCoordinateBlock c) x x' Y := ⟨p, isSmall_prime_of_three_lt E.monic_relation_bound, y⟩
  obtain ⟨Q, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 y.lowerTail) (h * intCast_mulVec_eq e (j * Y⁻¹))
  have s : SlotIndex P h (lowerUnit e Z) Q := ⟨formAlgebra_of_bounds r (by rwa [map_mul, ← mul_assoc, (E.mul_transport_inv_cancel (bounded_descent_of_flatness u.1) y).1]) v y,
    (E.hOrderAux t i (bounded_mul4 a (nonsing_inv (y.isAut_unipotent_real E.v (E.K ⊤) (bounded_descent_of_flatness u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => eq_of_heightBound v (E.model_hom_ext_of_projection t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem tensorEval (height_degree_relation : ThetaCoordinateCompatibility) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : logT p M) (u : FieldInequalityAt P c (constantCoeff.comp ψ) h)
    {i f₀} (co : normProduct.ThetaRatioCoordinates c i f₀) {n f} (coordForm : CoordDual C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      IntegralChangeOfBasis P Q → FieldInequalityAt Q c (ev.toRingHom.comp ψ) h' → HasLocalFactorNetwork M k Q y F → normProduct.LocalAlgebraicChart e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.monic_relation_bound
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, HasLocalFactorNetwork M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (exists_network_of_change h3 L v (rel_symm h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := frame_factor_of_conductor_bound h3 L.2.1 r u
  obtain ⟨a, haSpec, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.approxData.exists_lift_over 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (admissible_one2 L.1) (mem_domain_of_inChart (inChart_of_onChart o)) ((rational_action_one y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.valuation_condition_algebraic_iff haSpec u.1 (L.2.1.trans l) c1 absoluteHeight_self v
  have hIdealIff : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ AuxiliaryHypothesis.varIdeal σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), AuxiliaryHypothesis.mem_map_C_sup_pow_iff_coeff]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨fact_prime, h3⟩ (bounded_descent_of_flatness haSpec) (bounded_descent_of_flatness u.1) O.ul (AuxiliaryHypothesis.isAdicComplete_sup_varIdeal E.v.2) ((hIdealIff _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (hIdealIff _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : ResiduallyEqual ξ (constantCoeff.comp χ) := close_reductions_iff.1 (valuation_sub_lt_one_of_congr (isSmall_prime_of_three_lt h3).lowerTail fun r => by simpa using (hIdealIff _).1 (x1 r))
  obtain ⟨i', f', hFn, -, fn⟩ := e.approxData.fn _ a haSpec
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((height_degree_relation D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.hMemIff14
    ⟨coordForm.1, coordForm.2.1, fun γ g => coordForm.2.2 γ (roundedWeight_le_scaled l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := exists_network_change_coprime h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := frame_factor_of_conductor_bound h3 L.2.1 r₂ v'
  obtain ⟨hGammaMem, o₁, -⟩ := frame_factor_of_conductor_bound h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (rel_iff_exists_congruence h3 L r₂).1 r₁
  obtain ⟨hOnStart, hSStep, s', n'⟩ := exists_onChart_of_close s (chartClose_symm sp)
  obtain ⟨hOnMem, s₂, -⟩ := O.on hOnStart _ _ s'
  rw [rational_action_one] at s₂
  have n₂ := n'.symm_trans ((n0.symm_trans ResiduallyEqual.refl2).symm_trans ((eval_constantCoeff_compatible χ ev).symm_trans ResiduallyEqual.refl2))
  obtain rfl := E.inj haSpec u.1 O n₂ (eq_of_period_matching s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [div_theta_pow_invariant L.2.1 coordForm g (mem_domain_of_inChart (inChart_of_onChart o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (hFn _ _ _ s').1.2.1)]
end CompatibleModelSystem

variable (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) (output : boundedFiberWitnesses) (red : LatticeModel.AdaptedPolynomialBasis) (lx : FrameRigidityStatement)
include ty nat hgZero2 fb idealUnit output red lx
theorem compatibleModelSystem_holds : forAllLargePrimeData fun e _ => CompatibleModelSystem e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := holds_of_components ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := formRelation_main_properties ty nat hgZero2 fb idealUnit output red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem tensorEval (height_degree_relation : ThetaCoordinateCompatibility) : PoincareSeriesConvergence := fun D C g s => (compatibleModelSystem_holds ty nat hgZero2 fb idealUnit output red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).tensorEval height_degree_relation L u co⟩
theorem scaled_adjoint_product_nonneg : GlobalPositivityFromOnePoint := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := compatibleModelSystem_holds ty nat hgZero2 fb idealUnit output red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => rel_iff_exists_congruence E.monic_relation_bound L r, fun Q s _ => exists_network_of_change E.monic_relation_bound L r s,
    fun _ _ _ _ _ => exists_equalizer_translate E.monic_relation_bound L.2.1 r⟩, fun P h ignoreExtra => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, one_mem_levelSet, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id ignoreExtra
  have a : isLatticeAutomorphism e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (product_coeff_iff_lower_triangular lx (eq_of_heightBound u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (map_ringHom2 a _).1).2 (isWeightTriangular_map f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := exists_nilpotent_of_block s
  rw [pow_one]
  have t := scheme_bound_of_valuation_and_height t p
  obtain ⟨x', Y, -, y, -, f'⟩ := exists_lift_weightTriangular_mul_inv (E.K ⊤) (bounded_descent_of_flatness u.1) E.isChartPlace_span_prime x (bounded_mul4 (adExp_preserves_of_irreducibleClosed E.hRelation3 (ad_cube_zero_neg t) fun _ _ => trivial) a) (pi_dvd_exp_neg_mul_of_weight_lt f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.ignoreExtra t ignoreExtra s, fun _ => E.model_hom_ext_of_projection t ignoreExtra s⟩⟩

end PureShimura2.TangentSymplecticCorrespondence.T
