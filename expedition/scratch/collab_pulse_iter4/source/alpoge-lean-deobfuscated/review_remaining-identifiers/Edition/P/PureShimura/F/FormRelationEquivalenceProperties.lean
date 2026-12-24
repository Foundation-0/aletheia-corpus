/- Reading edition
Proves that the twisted commutation relation and the relation between Frobenius forms are
symmetric and transitive, tracks Hecke twists through them, and combines these with lift
inputs into the main structural statements.
-/

import P.PureShimura.F.FrobeniusLiftCorrespondenceSetup
import P.PureShimura.I.IsogenyCollisionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits K A MvPowerSeries
open normProduct (GaussianRayAgreement)
section
variable {n l p : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : SquareMatrix n A}
theorem commutesWithCalc_trans (h : Intertwining2 φ G G' k) (h' : Intertwining2 φ G' G'' k') : Intertwining2 φ G G'' (k' * k) := by
  rw [Intertwining2, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem commutesWithCalc_symm_of_isUnit_det (h : Intertwining2 φ G G' k) (u : IsUnit k.det) : Intertwining2 φ G' G k⁻¹ := by
  rw [Intertwining2, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem mem_top4 {Λ} {S : Subring A} (h : k ∈ FiniteGrowthAlgebra.G H Λ S) : k ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ := (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν _ _ _ => FiniteGrowthAlgebra.T_le_G
  (FiniteGrowthAlgebra.torusElt_mem_T ν trivial trivial)) (FiniteGrowthAlgebra.unipotentSubmonoid_le fun _ a _ _ _ => FiniteGrowthAlgebra.rootElt_mem_G (Λ := ⊤) (A := ⊤) a trivial trivial) : FiniteGrowthAlgebra.T H S ⊔ FiniteGrowthAlgebra.U H S Λ ≤ FiniteGrowthAlgebra.G H ⊤ ⊤) h
theorem tensorPow_mul_eq_p_smul_one (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.scale2 μ ϖ * hCofWeight p H μ A = (p : A) • 1 ∧
    hCofWeight p H μ A * H.scale2 μ ϖ = (p : A) • 1 := by
  rw [hCofWeight, Transfer4.WeightedLieData.scale2, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem derivation_map_eq_zero {R : Type} [CommRing R] (h : TorsionApproximation p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : right2 R) (x : A) :
    d (ι x) = 0 := eq_zero_of_dvd_all_pow h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem lattice_automorphism_top {Λ} (h : isLatticeAutomorphism H Λ k) : isLatticeAutomorphism H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q : CoordinateFamily e} {η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l}
  {c c' : GaussianRayAgreement e.w C e.s 3} {h h' b b' g : SquareMatrix e.s.N e.K} {k k' : SquareMatrix e.s.N ℂ} {G G' j : SquareMatrix e.s.N e.W} {Y : SquareMatrix e.s.N e.w.V}
variable (e) in
abbrev complexMatrixEmbedding : SquareMatrix e.s.N e.K →+* SquareMatrix e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev netParams : SquareMatrix e.s.N e.W →+* SquareMatrix e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev frobeniusMatrixMap : SquareMatrix e.s.N e.K →+* SquareMatrix e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem injective12 : Function.Injective (complexMatrixEmbedding e) := Matrix.map_injective Subtype.val_injective
theorem formAlgebra_of_bounds {x x'} (r : IntegralChangeOfBasis P Q) (u : FieldInequalityAt P c x (k * intCast_mulVec_eq e Y)) (v : FieldInequalityAt Q c x' k) (t : T e.toLoc (selectCoordinateBlock c) x x' Y) : FormAlgebra P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem formRelated_exists_witness (n : FormAlgebra P Q) : ∃ c x x' k Y, FieldInequalityAt P c x (k * intCast_mulVec_eq e Y) ∧ FieldInequalityAt Q c x' k ∧ T e.toLoc (selectCoordinateBlock c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, transport_replace_frobenius_data y _ _⟩
theorem survives_mul2 {x} (u : FieldInequalityAt P c x k) (g) : FieldInequalityAt (P.survives g) c x (complexMatrixEmbedding e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := chartPoint_exists_witness u; heightBound_of_chart u.1 (by rw [Matrix.mul_assoc]; exact eq_left_mul w g) k o
theorem survives2 (r : IntegralChangeOfBasis P Q) (g) : IntegralChangeOfBasis P (Q.survives g) ∧ IntegralChangeOfBasis (P.survives g) (Q.survives g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.survives g, u, eq_left_mul v g, w⟩, P'.survives g, Q'.survives g, eq_left_mul u g, eq_left_mul v g, w⟩
theorem trans_eq3 {S : CoordinateFamily e} (r : IntegralChangeOfBasis P Q) (u : Eq Q S) : IntegralChangeOfBasis P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, eq_trans (eq_symm u) v, w⟩
theorem formRelated_of_eq_right {S : CoordinateFamily e} (n : FormAlgebra P Q) (u : Eq Q S) : FormAlgebra P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := formRelated_exists_witness n; formAlgebra_of_bounds (trans_eq3 n.1 u) a (eq_of_heightBound b u) t
theorem frobenius_relation_mul (q : b * frobeniusMatrixMap e h * netParams e G = (p : e.K) • h) (u : Intertwining2 e.frobeniusOnValuationRing G' G j) :
    b * frobeniusMatrixMap e (h * netParams e j) * netParams e G' = (p : e.K) • (h * netParams e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (netParams e G), ← map_mul (netParams e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem isRegular_prime_in_field : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def periodGraphMatrix (x : c.R →+* e.W) : Prop := h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ FieldInequalityAt P c (e.ι.comp x) (complexMatrixEmbedding e h) ∧ IsLiftCompatible p e.H (selectCoordinateBlock c) e.frobeniusOnValuationRing x G ∧
  b * frobeniusMatrixMap e h * netParams e G = (p : e.K) • h
theorem periodGraphMatrix.mk {x} (m : periodGraphMatrix P c h b G x) : CombinedMaskIndex P h b := ⟨m.1, c, x, m.2.1, _, G, ignoreExtra m.2.1.1, m.2.2⟩

variable (E : StructuralHypotheses e)
include E
theorem StructuralHypotheses.exists_periodGraph (m : CombinedMaskIndex P h b) : ∃ c G x, periodGraphMatrix P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.indicator2 a.1 f).1 v, w⟩
theorem StructuralHypotheses.isAut_unipotent_real {R : Type} [CommRing R] (τ : e.W →+* R) {g : SquareMatrix e.s.N R} (m : g ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) : isLatticeAutomorphism e.H Λ g ∧ g⁻¹ ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => FiniteGrowthAlgebra.map_mem_group φ (a.two u) m⟩
theorem StructuralHypotheses.levelProduct : g ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring ↔ ∃ j ∈ FiniteGrowthAlgebra.G e.H Λ ⊤, netParams e j = g :=
  let ⟨_, a, u⟩ := E.G; (FiniteGrowthAlgebra.exists_unit_preimage_of_mem_G (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem StructuralHypotheses.dual_apply_sum_mul_eval (a : isLatticeAutomorphism e.H ⊤ j) (m : complexMatrixEmbedding e (netParams e j) ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) : j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem StructuralHypotheses.controlled_approx_of_same_point {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : IsPrimrecBoundedIndex e.H (selectCoordinateBlock c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (bounded_descent_of_flatness m) _ _ _ _ _ E.posDef_succ_smul_sub_of_form_le y.1).2 j y; b.controlled_approx_of_same_point u s (E.hMax2 ▸ t)
theorem StructuralHypotheses.mul_transport_inv_cancel {R : Type} [CommRing R] {m} {a : LocalAlgebraicChart e.s.N m R} (o : a.withinBounds p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e Y = k ∧ k * intCast_mulVec_eq e Y * intCast_mulVec_eq e Y⁻¹ = k := by
  have u := bounded_det2 (t.isAut_unipotent_real E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem StructuralHypotheses.modularAction {u} (n : FormAlgebra P Q) (v : FieldInequalityAt (Q.rightMulA η) c' u k) : ∃ u' Y, FieldInequalityAt (P.rightMulA η) c' u' (k * intCast_mulVec_eq e Y) ∧ T e.toLoc (selectCoordinateBlock c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := formRelated_exists_witness n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.monoElt a' v
  obtain ⟨z', Z, rfl, s, cartanForm_map_one⟩ := t.up E.v (E.K ⊤) (bounded_descent_of_flatness m) o.add7 o.ul
  obtain ⟨Y', s', hYSpec⟩ := s.dropUnit E.v (E.K ⊤) (bounded_descent_of_flatness v.1) o'.add7
  exact ⟨_, Y', r P z' _ _ n.1 ((close_reductions_iff.1 s.lowerTail).symm_trans ResiduallyEqual.refl2) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, cartanForm_map_one, hYSpec, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem StructuralHypotheses.exists_bounded_transfer {u} (n : FormAlgebra P Q) (v : FieldInequalityAt Q c' u k) : ∃ u' Y, FieldInequalityAt P c' u' (k * intCast_mulVec_eq e Y) ∧ T e.toLoc (selectCoordinateBlock c') u' u Y :=
  hkBound5 P ▸ E.modularAction n ((hkBound5 Q).symm ▸ v)
theorem StructuralHypotheses.trans {S : CoordinateFamily e} (n : FormAlgebra P Q) (n' : FormAlgebra Q S) : FormAlgebra P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := formRelated_exists_witness n'; let ⟨_, _, a', t'⟩ := E.exists_bounded_transfer n a
  formAlgebra_of_bounds (trans6 E.monic_relation_bound n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (bounded_descent_of_flatness a.1) t)
theorem StructuralHypotheses.height_degree_relation {x x'} (n : FormAlgebra P Q) (u : FieldInequalityAt P c x k) (v : FieldInequalityAt Q c x' k') (t : T e.toLoc (selectCoordinateBlock c) x x' Y) : k = k' * intCast_mulVec_eq e Y := by
  obtain ⟨z, Z, a, s⟩ := E.exists_bounded_transfer n v
  obtain ⟨rfl, rfl⟩ := E.eq_of_heightBound u a (((close_reductions_iff.1 t.lowerTail).symm_trans ResiduallyEqual.refl2).symm_trans ((close_reductions_iff.1 s.lowerTail).symm_trans ResiduallyEqual.refl2))
  rw [s.model_hom_ext_of_projection E.v (E.K ⊤) (bounded_descent_of_flatness v.1) t]
theorem StructuralHypotheses.exists_chart_after_hecke_twist {x u} (m : periodGraphMatrix P c h b G x) (i : η ∈ e.hImageMem4) (v : FieldInequalityAt (P.rightMulA η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ periodGraphMatrix (P.rightMulA η) c' (h * netParams e j) b G' x' := by
  obtain ⟨m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := m
  obtain ⟨k₁, k1_2, -, hk1Spec⟩ := (E.hk P c _ _ rho_inv_mul_rho η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.monoElt rho_inv_mul_rho v
  obtain ⟨w, rfl, rfl⟩ := E.exists_integral_lift_of_comp_eq m rho_inv_mul_rho.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := map_ringHom2 o'.aut w
  obtain rfl : k = complexMatrixEmbedding e (h * netParams e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show complexMatrixEmbedding e h * complexMatrixEmbedding e (netParams e (Γ.map w)) = k * complexMatrixEmbedding e (netParams e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (bounded_det2 a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at hk1Spec
  have j := E.dual_apply_sum_mul_eval (bounded_mul4 (map_ringHom2 o.aut w) (nonsing_inv a)) (inv_eq_left_inv (((E.isAut_unipotent_real e.W.subtype m1).1.1.1.map (complexMatrixEmbedding e)).mul_left_cancel
    (hk1Spec.symm.trans (mul_one _).symm)) ▸ (E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) (mem_top4 k1_2)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.isAut_unipotent_real (.id _) j).2.2 _), v, f2,
    frobenius_relation_mul hPullData (commutesWithCalc_trans (commutesWithCalc_symm_of_isUnit_det (o'.fb w F G' f1 f2) (bounded_det2 a)) (o.fb w F G f1 base_ad_cube_mul_vec))⟩
theorem StructuralHypotheses.exists_decomposition2 {x} (m : periodGraphMatrix P c h b G x) : ∃ j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, h⁻¹ * b * frobeniusMatrixMap e h = netParams e j * e.H.scale2 e.μ e.ϖ := by
  obtain ⟨m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c rho_inv_mul_rho.1 x).2 G base_ad_cube_mul_vec).1
  obtain ⟨Y, y, q'⟩ := base_ad_cube_mul_vec
  obtain ⟨g₀, g1, g2⟩ := e.approxData.inr 3 c rho_inv_mul_rho.1 _ (e.ι.comp x) (ignoreExtra rho_inv_mul_rho.1)
  obtain ⟨d1, d2⟩ := tensorPow_mul_eq_p_smul_one (coe_add_le_add2 e.toTaggedSlotIndex) e.hϖ
  have cartanForm_map_one : netParams e G = hCofWeight p e.H e.μ e.K * netParams e g := by rw [q, map_mul, ← pScaling_map e.W.subtype]; rfl
  have : complexMatrixEmbedding e (netParams e g) = complexMatrixEmbedding e (e.H.scale2 e.μ e.ϖ * netParams e Y) * g₀ := smul_left_cancel_of_isRegular (.of_ne_zero (Nat.cast_ne_zero.2 (fact_prime (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • complexMatrixEmbedding e (netParams e g) = complexMatrixEmbedding e ((p : e.K) • netParams e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← cartanForm_map_one, q', map_mul (netParams e), ← mul_assoc, map_mul]
    rfl)
  have j := E.dual_apply_sum_mul_eval a (this ▸ mul_mem ((E.isAut_unipotent_real e.W.subtype (mul_mem (FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T _ trivial trivial))
    ((E.isAut_unipotent_real (.id _) (E.controlled_approx_of_same_point rho_inv_mul_rho.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.isAut_unipotent_real (.id _) j).2.1, smul_left_cancel_of_isRegular isRegular_prime_in_field ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (hCofWeight _ _ _ _), ← map_one (netParams e), ← mul_nonsing_inv _ (bounded_det2 a), map_mul, ← mul_assoc (hCofWeight _ _ _ _),
    ← cartanForm_map_one, mul_assoc (netParams e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, hPullData, mul_smul_comm,
    nonsing_inv_mul _ (bounded_det2 (E.isAut_unipotent_real e.W.subtype m1).1), smul_one_mul]
theorem StructuralHypotheses.stabilizer_proj_eq_of_cond_indep {x x'} (m : periodGraphMatrix P c h b G x) (m' : periodGraphMatrix Q c' h' b' G' x') (r : IntegralChangeOfBasis P Q) : ∃ z, ∃ j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤,
    periodGraphMatrix Q c (h' * netParams e j) b' F z ∧ T e.toLoc (selectCoordinateBlock c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ Intertwining2 e.frobeniusOnValuationRing G F Y := by
  obtain ⟨u, k, v, n⟩ := exists_close_reduction_of_rel E.monic_relation_bound m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, hFirstCond, w⟩ := E.exists_chart_after_hecke_twist m' one_mem_admissibleSet ((hkBound5 Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (bounded_descent_of_flatness v.1) _ _ _ _ _ E.posDef_succ_smul_sub_of_form_le (E.nat_mod2 n)).1
  exact ⟨z, j, hFirstCond, F, Y, E.controlled_approx_of_same_point v.1 y, hkBound5 Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem StructuralHypotheses.evaluation_eq_and_mem_of_height_bounds (m : h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.isAut_unipotent_real e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) (output : boundedFiberWitnesses) (red : AdaptedPolynomialBasis)
include ty nat hgZero2 fb idealUnit output red
theorem formRelation_main_properties : tubeRelationProperties := fun D C g s => (holds_of_components ty nat hgZero2 fb idealUnit output red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := formRelated_exists_witness n
    refine ⟨formAlgebra_of_bounds (rel_symm E.monic_relation_bound n.1) ((E.mul_transport_inv_cancel (bounded_descent_of_flatness u.1) t).2.symm ▸ v) u (t.symm E.v K (bounded_descent_of_flatness u.1)), fun S w => w.elim (E.trans n) (formRelated_of_eq_right n),
      fun η i => ?_, fun g => formAlgebra_of_bounds (survives2 n.1 g).2 (by rw [mul_assoc]; exact survives_mul2 u g) (survives_mul2 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.modularAction n w
      exact formAlgebra_of_bounds (E.formLeft P Q n.1 η (mem_auxGenerators_of_mem_admissible i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.exists_bounded_transfer n a'
    obtain ⟨j, hFirstCond, hSecondCond, hThirdCond⟩ := (E.hk P c _ _ a 1 one_mem_admissibleSet).2 _ _ _ ((hkBound5 P).symm ▸ w)
    have r : h⁻¹ * h' * (intCast_mulVec_eq e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← hThirdCond, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := weightLowerTriangular_of_mul_right hSecondCond (bounded_det2 (E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) (mem_top4 hFirstCond)).1).isRegular
      (inv_eq_right_inv r ▸ inv10 f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.torsion_card_eq_of_base_change E.v K (bounded_descent_of_flatness w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact eq_of_rel_same_chart E.monic_relation_bound w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.exists_periodGraph m
  have u := m.2.1
  have o := bounded_descent_of_flatness u.1
  have d := fun {g} (m : g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring e.K)) => bounded_det2 (E.isAut_unipotent_real e.W.subtype m).1
  refine ⟨formAlgebra_of_bounds ?_ (by rwa [map_one, mul_one]) u (.refl2 E.v K o _), (E.exists_decomposition2 m).elim fun j w => ⟨_, E.levelProduct.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => periodGraphMatrix.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact survives_mul2 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := chartPoint_exists_witness u
    exact cartan_embedding (related_of_eq w) (related_of_eq w) k (hRNonneg3.refl2 (inChart_of_onChart o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, hFirstCond, w⟩ := E.exists_chart_after_hecke_twist m i w
    exact ⟨_, w.mk, _, E.levelProduct.2 ⟨j, hFirstCond, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = frobeniusMatrixMap e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.isAut_unipotent_real e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.exists_periodGraph m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, hFirstCond, F, Y, theta_mem_projective_cone, w, t, q⟩ := E.stabilizer_proj_eq_of_cond_indep m m' n.1
      obtain rfl : h = h' * netParams e j * netParams e Y := injective12 ((E.height_degree_relation n u w.2.1 t).trans (map_mul (complexMatrixEmbedding e) _ (netParams e Y)).symm)
      have s := frobenius_relation_mul w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.isAut_unipotent_real (.id _) (mul_mem hFirstCond theta_mem_projective_cone)
      exact ⟨(E.evaluation_eq_and_mem_of_height_bounds m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.levelProduct.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det2 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, hFirstCond, F, Y, theta_mem_projective_cone, w, t, -⟩ := E.stabilizer_proj_eq_of_cond_indep m m' r
    have i := mul_mem w.1 ((E.isAut_unipotent_real (.id _) theta_mem_projective_cone).2.2 e.W.subtype)
    have s : ∀ g, complexMatrixEmbedding e g * complexMatrixEmbedding e (h' * netParams e j) * intCast_mulVec_eq e (Y.map e.ι) = complexMatrixEmbedding e (g * (h' * netParams e j * netParams e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (netParams e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.isAut_unipotent_real e.W.subtype i).2.1, formAlgebra_of_bounds (survives2 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (survives_mul2 w.2.1 _) t⟩, fun g n => by
        rw [injective12 ((E.height_degree_relation n.2 u (survives_mul2 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.hgZero2 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 t.lowerTail) (complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹)
  refine ⟨Q, c, x', _, formAlgebra_of_bounds r ((E.mul_transport_inv_cancel o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e Y from (E.mul_transport_inv_cancel o t).1.symm, mul_assoc _ (intCast_mulVec_eq e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.isAut_unipotent_real e.W.subtype m.1).1.1.1.map (complexMatrixEmbedding e)).mul ((nonsing_inv (t.isAut_unipotent_real E.v K o).1).1.1.map (intCast_mulVec_eq e))))]⟩

theorem additional_joint_input_proof (exists_frobenius_power_series_model : UniversalChartExists) (frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension) : OrderDiscriminantBound := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := holds_of_components ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := exists_frobenius_power_series_model _ _ g.H g.hH.1
  obtain ⟨c3, -, h3⟩ := frobenius_power_series_extension _ _ g.H g.hH.1
  refine ⟨c1 + c2 + c3, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, hkMem, rfl⟩ i ⟨j, hjMem, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, base_ad_cube_mul_vec, hPullData⟩ := E.exists_periodGraph m
  obtain ⟨k, k1_2, rfl⟩ := E.levelProduct.1 hkMem
  obtain ⟨j, hFirstCond, rfl⟩ := E.levelProduct.1 hjMem
  have w := output.2 p e.toLoc
  have hIsoData := (E.isAut_unipotent_real (.id _) k1_2).1
  have hAut := (E.isAut_unipotent_real (.id _) hFirstCond).1
  obtain ⟨n, a, o, scale2, hComponentBound3, hLabelSpec⟩ := h2 Λ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ e.frobeniusOnValuationRing _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, nonsing_inv hAut, rfl⟩
  have cm : Intertwining2 e.frobeniusOnValuationRing (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.evaluation_eq_and_mem_of_height_bounds m1 hPullData).1.mul_left_cancel (show _ * netParams e _ = _ * netParams e _ by
      rw [hLabelSpec, map_mul, ← mul_assoc, hPullData, map_mul, show netParams e (k.map e.frobeniusOnValuationRing) = frobeniusMatrixMap e (netParams e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (bounded_det2 (E.isAut_unipotent_real e.W.subtype i).1), mul_assoc (h * netParams e k),
        show (h * netParams e k)⁻¹ * b * frobeniusMatrixMap e (h * netParams e k) = _ from q, map_mul, show netParams e (hCofWeight p e.H e.μ e.W) = _ from pScaling_map _,
        mul_assoc (h * netParams e k), mul_assoc (netParams e j), ← mul_assoc (e.H.scale2 _ _), (tensorPow_mul_eq_p_smul_one (coe_add_le_add2 e.toTaggedSlotIndex) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (bounded_det2 hAut), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, hCombined3, hConstraint⟩, Y, y, hYSpec2⟩, -⟩ := h3 ⊤ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ _ _ (bounded_descent_of_flatness u.1) _ n e.frobeniusOnValuationRing a.φ x G a.G k⁻¹ scale2
    (E.hMax2 ▸ inferInstance) base_ad_cube_mul_vec (o.wn.imp fun _ t => ⟨lattice_automorphism_top t.1, t.2⟩) (nonsing_inv hIsoData) (commutesWithCalc_symm_of_isUnit_det cm (bounded_det2 hIsoData))
  obtain ⟨Q, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 (E.t y).lowerTail) (complexMatrixEmbedding e (h * netParams e k) * complexMatrixEmbedding e (netParams e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(hComponentBound3 i).1, scale2.2.2.1 i⟩, scale2.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, ignoreExtra u.1, hCombined3, hConstraint⟩, _, i, Q, formAlgebra_of_bounds r (by
    rwa [show intCast_mulVec_eq e (Y.map e.ι) = complexMatrixEmbedding e (netParams e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from hYSpec2, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det2 hIsoData), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem weight4 (delta5 : FrobeniusGaugeHorizontality) : SmallPointChartReduction := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := holds_of_components ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := delta5 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, hComponentBound3, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, hCombined3, hConstraint⟩, h, i, P, hPSpec, u⟩ Z ρ z hZMem r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := output.2 p e.toLoc
  have hIsoData : isLatticeAutomorphism e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, hStSpec, hEvalMem, t, fl⟩ := T.hgZero2 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (hZMem i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.dropUnit E.v (E.K ⊤) (bounded_descent_of_flatness u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (bounded_descent_of_flatness u.1) fun i =>
    h2 Λ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ _ a o _ _ _ _ ⊤ n e.frobeniusOnValuationRing a.φ (.id _) F a.G G _ (selectedChart_withinBounds e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (hComponentBound3 i).2, pc⟩ ⟨1, K.one2 o (dividedPowerCond_span_prime fact_prime E.monic_relation_bound o.pad.1) a.φ, (one_mul _).symm⟩ hCombined3
      (commutesWithCalc_symm_of_isUnit_det hConstraint (bounded_det2 hIsoData)) _ (derivation_map_eq_zero o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := exists_rel_of_close_reduction E.monic_relation_bound u (close_reductions_iff.1 t'.lowerTail) (complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e (κ.map ev))
  have n' : FormAlgebra Q U := E.trans hPSpec (formAlgebra_of_bounds r (by
    rw [inv_map (bounded_det2 hIsoData), inv_map (bounded_det2 hIsoData)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (bounded_det2 (map_ringHom2 hIsoData (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 hIsoData ev)), map_mul, ← mul_assoc, (E.mul_transport_inv_cancel o t).1]) v t')
  obtain ⟨y, b, F', s, hySpec, -⟩ := chartPoint_exists_witness v
  obtain ⟨_, hGFirst, hGSpec⟩ := E.G
  have ay := t.isAut_unipotent_real E.v K o
  have gi := mul_mem ((E.isAut_unipotent_real e.W.subtype i).2.2 e.K.subtype) ((E.isAut_unipotent_real e.ι (E.isAut_unipotent_real e.ι (hGFirst.controlled_approx_of_same_point (map_natCast e.ι _ ▸ hGSpec.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have hSpanLe : AsympMonotone I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (hEvalMem f)
  refine ⟨_, ev, _, hySpec, formRelated_of_eq_right n' s, ⟨(formRelated_of_eq_right n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (weight_polynomial_matrix_bound (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, eq_of_heightBound v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.intervalProjection2 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => congMod_refl _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using hSpanLe (.C (constantCoeff f)), fun j => by
        simp [(hComponentBound3 j).1]⟩ ⟨congMod_refl _, fun _ => rfl⟩) (.C x)
  · refine (dvd_iff_valuation_le4.1 (by simpa using Ideal.mem_span_singleton.1 (hEvalMem (X j)))).trans (hStSpec.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ hZMem i)
    rw [u, valuation_p2]
    exact r1
  rwa [show e.C h = complexMatrixEmbedding e h * intCast_mulVec_eq e Y⁻¹ * intCast_mulVec_eq e Y from (E.mul_transport_inv_cancel o t).1.symm, mul_assoc _ (intCast_mulVec_eq e Y),
    nonsing_inv_mul_cancel_left _ _ (bounded_det2 (E.isAut_unipotent_real (e.K.subtype.comp e.W.subtype) gi).1)]

end PureShimura2.LatticeModel.Witness
