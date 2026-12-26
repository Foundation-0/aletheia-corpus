/- Reading edition
Develops an equivalence on Witt families up to rational isogenies and a closeness relation
between them, proving reflexivity, symmetry, transitivity, compatibility with right
multiplication, and freeness and uniqueness results for points on charts.
-/

import P.PureShimura.C.CoherentCongruenceAndChartCloseness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q T : CoordinateFamily e} {y y' : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ}
  {a a' η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {c c' : GaussianRayAgreement e.w C e.s 3} {h h' : SquareMatrix e.s.N ℂ}
theorem related_of_eq (u : Eq P Q) : HeckeRelated P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem eq_modularAction (P : CoordinateFamily e) (c : d.Coprime p) (u : IsBoundedIsogeny D D d α) : Eq P ⟨translateWitt α P.y, auxWidth p α * P.a, P.E * ratMatrixToComplex α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, ratMatrix_inv_mul_of_isogeny u, Matrix.mul_one]⟩
theorem exists_eq_of_related (u : HeckeRelated P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, eq_modularAction P c u⟩
theorem exists_eq_of_related_left (u : HeckeRelated y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem eq_refl2 : Eq P P := ⟨1, Nat.coprime_one_left p, 1, absoluteHeight_self, (rational_action_one _).symm, by rw [adelic_map_one, one_mul],
  by rw [rat_cast_single_one, Matrix.mul_one]⟩
theorem eq_symm (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, admissible_inv u, by rw [a, ← rational_action_mul, admissible_inv_mul u, rational_action_one], by rw [b, ← mul_assoc, padic_inv_mul_of_admissible u, one_mul],
    by rw [← b', Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny u, Matrix.mul_one]⟩
theorem eq_trans (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, isogeny_trans u' u, by rw [a', a, rational_action_mul], by rw [b', b, adelic_map_mul, mul_assoc],
    by rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, f', f]⟩
theorem eq_mul_right (u : Eq P Q) (η) : Eq (P.rightMulA η) (Q.rightMulA η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem eq_left_mul (u : Eq P Q) (g) : Eq (P.survives g) (Q.survives g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem eq_of_congruence_subgroup {γ : IntGL D.n} (g : γ ∈ D.level2 3) (u : Q.y = act2 γ P.y) (v : Q.a = auxWidth p (castMap2 γ) * P.a) (w : Q.E * ratMatrixToComplex (castMap2 γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, height_of_mem_congruence g, u.trans (mulVec_castInt_eq _ _).symm, v, w⟩
theorem withinBounds_of_eq2 (u : Eq P Q) (o : P.withinBounds) : Q.withinBounds := ⟨(related_of_eq u).preserves_of_rel o.1, (related_of_eq u).mem_of_rel o.2⟩
theorem heightBound_of_chart {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ levelCongruenceSet D p 3) (o : c.On2 x y E) : FieldInequalityAt P c x h :=
  ⟨m, withinBounds_of_eq2 (eq_symm u) ⟨inChart_of_onChart o, k.1⟩, _, u, k, E, o, rfl⟩
theorem chartPoint_exists_witness {x} (u : FieldInequalityAt P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ levelCongruenceSet D p 3 ∧ c.On2 x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem eq_of_heightBound {x} (u : FieldInequalityAt P c x h) (v : Eq P Q) : FieldInequalityAt Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := chartPoint_exists_witness u; heightBound_of_chart u.1 (eq_trans (eq_symm v) w) k o
theorem cartan_embedding (u : HeckeRelated P.y P.a y a) (v : HeckeRelated Q.y Q.a y' a') (k : a ∈ levelCongruenceSet D p 3) (r : hRNonneg3 e y a y' a') : IntegralChangeOfBasis P Q :=
  let ⟨_, u⟩ := exists_eq_of_related u; let ⟨_, v⟩ := exists_eq_of_related v; ⟨_, _, u, v, k, r⟩
theorem close_reductions_iff {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ ResiduallyEqual x x' :=
  forall_congr' fun f => e.toLoc.lowerTail.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def HeightElimination : Prop := ∀ a ∈ LinearGroup D p, ∀ y, ∃ y' a', HeckeRelated y a y' a' ∧ a' ∈ levelCongruenceSet D p 3
theorem liftCondition_of_denominator_bounds (g : ∀ a ∈ LinearGroup D p, (∃ N, hasDenominatorBound N a) ∧ ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ (auxWidth p α)⁻¹ * a ∈ levelCongruenceSet D p 3) : HeightElimination D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, admissible_inv v, rfl, rfl⟩, padic_inv_eq_of_admissible (p := p) v ▸ w⟩
theorem cast_val_of_dvd (i : inSomeLocalChart e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.On2 x y E := e.approxData.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem coherent_of_rel (r : IntegralChangeOfBasis P Q) (u : HeckeRelated P.y P.a y a) (v : HeckeRelated Q.y Q.a y' a') (k : a ∈ levelCongruenceSet D p 3) (k' : a' ∈ levelCongruenceSet D p 3) :
    hRNonneg3 e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact hRNonneg3.height_properties_of_number_field_eq h3 (η := 1) r j (by rw [mul_one]; exact (related_of_eq s).symm.trans u) (by rw [mul_one]; exact (related_of_eq t).symm.trans v) k k'
theorem rel_symm (r : IntegralChangeOfBasis P Q) : IntegralChangeOfBasis Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, hRNonneg3.haAux7 h3 r j, hRNonneg3.symm r⟩
theorem trans6 (r : IntegralChangeOfBasis P Q) (r' : IntegralChangeOfBasis Q T) : IntegralChangeOfBasis P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (coherent_of_rel h3 r (related_of_eq s') (related_of_eq s) j' j).trans w⟩
theorem rel_mul_right (n : HeightElimination D p) (r : IntegralChangeOfBasis P Q) (g : η ∈ LinearGroup D p) : IntegralChangeOfBasis (P.rightMulA η) (Q.rightMulA η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (gen_mul_mem j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (gen_mul_mem (hRNonneg3.haAux7 h3 r j).1 g) Q'.y
  exact cartan_embedding (((related_of_eq s).height_properties_of_number_field_eq η).trans u) (((related_of_eq t).height_properties_of_number_field_eq η).trans v) k (hRNonneg3.height_properties_of_number_field_eq h3 r j u v k k')
theorem exists_chartPoint_of_lift (n : HeightElimination D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ LinearGroup D p) (o : c.On2 x y E) :
    ∃ c' x' h', FieldInequalityAt P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := cast_val_of_dvd (e.rowSchedule d α y v (inChart_of_onChart o))
  obtain ⟨j, -, -, w⟩ := (translationBound_of_isogeny h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, heightBound_of_chart m' (eq_trans u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem exists_rel_of_close_reduction {x x'} (u : FieldInequalityAt P c x h) (n : ResiduallyEqual x x') (h') : ∃ Q, IntegralChangeOfBasis P Q ∧ FieldInequalityAt Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', E', o'⟩ := e.approxData.all c u.1 x'
  obtain ⟨a', r⟩ := exists_coherent_of_chartClose h3 (subFamily_of_residue_eq o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, cartan_embedding (related_of_eq w) HeckeRelated.refl2 k r, heightBound_of_chart u.1 eq_refl2 (r.haAux7 h3 k) o'⟩
theorem exists_close_reduction_of_rel {x x'} (u : FieldInequalityAt P c x h) (r : IntegralChangeOfBasis P Q) (v : FieldInequalityAt Q c' x' h') : ∃ x'' h'', FieldInequalityAt Q c x'' h'' ∧ ResiduallyEqual x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', a', E', w', k', o'⟩ := chartPoint_exists_witness v
  obtain ⟨γ, g, s, -⟩ := coherent_of_rel h3 r (related_of_eq w) (related_of_eq w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', hxMem, n⟩ := exists_onChart_of_close (onChart_action_of_congruence g o) s
  obtain ⟨j, -, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum 3 3 c u.1 c' v.1 _ _ _ _ _ _ hxMem o'
  exact ⟨x'', h' * j, heightBound_of_chart u.1 (by rwa [Matrix.mul_assoc]) k' hxMem, n⟩
theorem eq_of_rel_same_chart {x} (u : FieldInequalityAt P c x h) (r : IntegralChangeOfBasis P Q) (v : FieldInequalityAt Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', a', E', w', k', o'⟩ := chartPoint_exists_witness v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine eq_trans w (eq_trans (eq_of_congruence_subgroup g rfl (eq_of_congruent_all_coprime h3 fun M m c => ?_) ?_) (eq_symm w'))
  · obtain ⟨γ', g', s, t⟩ := coherent_of_rel h3 r (related_of_eq w) (related_of_eq w') k k' M m c
    exact sameValueAt_trans (sameValueAt_symm t) (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet k) (pairModel_property e c g' g s))
  · rw [complexCast_castInt]; exact Matrix.mul_assoc _ _ _
theorem eq_one_of_rel_mul_right (n : HeightElimination D p) (o : P.withinBounds) (g : η ∈ levelCongruenceSet D p 3) (r : IntegralChangeOfBasis P (P.rightMulA η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine eq_of_congruent_all_coprime h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := coherent_of_rel h3 r u (u.height_properties_of_number_field_eq η) k (levelSet_mul_mem k g) M m c
  have := congruentMod_mul_left (congruent_one_zero_iff.1 k.2.2) (sameValueAt_trans (sameValueAt_symm t) (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet k)
    (pairModel_property e c g' (one_mem _) (by rw [arithmeticAction_one_apply]; exact s))))
  rwa [intMatrix_cast_one, adelic_map_one, one_mul, ← mul_assoc, gen_inv_mul h3 k.1, one_mul] at this
omit h3
theorem exists_close_lift_of_etale (output : boundedFiberWitnesses) (levelSubgroupEtaleReduction_holds : LevelSubgroupEtaleReduction) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : TorsionApproximation p R)
    (intervalProjection2 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, ResiduallyEqual x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, hEntrywise⟩, scale2, -, -, -, -, hCoverSpec, -⟩ := output.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := hCoverSpec r
    exact ⟨a, ((z _ _).2 (e.lowerTail.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), hEntrywise]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := levelSubgroupEtaleReduction_holds p m R t pad intervalProjection2 e.W _ (k ▸ scale2.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem coe_add_le_add2 (s : TaggedSlotIndex) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem bound_of_lt_prime (e : Loc p) {c : ℕ} (l : c < p) : FiniteGrowthAlgebra.withinBounds c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem reduce2 (grp : compatibleLevelsExist) (hGroupInput2 : IsogenyActsOnCharts) (output : boundedFiberWitnesses) (levelSubgroupEtaleReduction_holds : LevelSubgroupEtaleReduction) (frobeniusLift_package_of_inputs : frobeniusLiftsExist) (fb : factorization3) (exists_decomp4 : FiniteGrowthAlgebra.IwasawaDecomposition) : AdaptedPolynomialBasis := fun D C g selectionMatrix => by
  obtain ⟨c1, -, grp⟩ := grp D C g selectionMatrix
  obtain ⟨c2, -, hGroupInput2⟩ := hGroupInput2 D C g selectionMatrix
  obtain ⟨baseCost, -, frobeniusLift_package_of_inputs⟩ := frobeniusLift_package_of_inputs D C g selectionMatrix
  obtain ⟨fbCost, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨liftCost, -, exists_decomp4⟩ := exists_decomp4 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + baseCost + fbCost + liftCost + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨hGrpBase, G2, hGrpSpec, -⟩ := grp p e he (by omega)
  replace hGroupInput2 := hGroupInput2 p e he (by omega)
  replace frobeniusLift_package_of_inputs := frobeniusLift_package_of_inputs p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := liftCondition_of_denominator_bounds hGrpSpec
  refine ⟨fun P o => ?_, fun P Q => ⟨eq_symm, fun r => ⟨rel_symm h3 r, fun T t => t.elim (trans6 h3 r) fun t => ?_,
    fun η => rel_mul_right h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => exists_rel_of_close_reduction h3 u (close_reductions_iff.1 t),
      fun Q => eq_of_rel_same_chart h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := cast_val_of_dvd (u.preserves_of_rel o.1)
    obtain ⟨F, v⟩ := exists_eq_of_related_left (P := (⟨y, a, (1 : SquareMatrix e.s.N ℂ) * E⟩ : CoordinateFamily e)) u
    have t := heightBound_of_chart m v k w
    refine ⟨cartan_embedding u u k (hRNonneg3.refl2 (u.preserves_of_rel o.1)), ⟨F, c, x, t⟩, ?_, fun η => eq_one_of_rel_mul_right h3 n o⟩
    obtain ⟨x', hxPrime⟩ := exists_close_lift_of_etale output levelSubgroupEtaleReduction_holds e.toLoc c.t ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ c.intervalProjection2 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := exists_rel_of_close_reduction h3 t hxPrime ((1 : SquareMatrix e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := frobeniusLift_package_of_inputs 3 c m
    obtain ⟨-, scale2, -, hOutputMem, -⟩ := output.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ fact_prime (by omega) (coe_add_le_add2 _) _ _ _ (ok φ l).1 _ e.frobeniusOnValuationRing x' scale2 hOutputMem
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((hCofWeight p e.H e.μ e.W * g).map e.W.subtype)⁻¹, cartan_embedding (related_of_eq s :) (related_of_eq s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, hCofWeight, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, eq_trans (eq_symm t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
    exact exists_chartPoint_of_lift h3 n u.1 (eq_mul_right w η) (gen_mul_mem k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := exists_close_reduction_of_rel h3 u r v
    exact ⟨x'', h'', s, close_reductions_iff.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', a', E', w', k', o'⟩ := chartPoint_exists_witness v
  obtain ⟨d, cd, α, hk, (rfl : y' = translateWitt α y), (rfl : a' = auxWidth p α * (a * η)), f⟩ := eq_trans (eq_symm (eq_mul_right w η)) w'
  obtain ⟨j, -, fl, t⟩ := translationBound_of_isogeny h3 u.1 v.1 cd hk o o'
  have hKMem : ∀ k ∈ levelCongruenceSet D p 3, k ∈ e.hImageMem4 := fun k u => ⟨1, 1, k, u, absoluteHeight_self, by rw [adelic_map_one, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [rat_cast_single_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (hGrpBase e.hImageMem4 (.inl (.inr rfl))).2
  have s := (I _ (hKMem a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, inner_frame_apply_eq_matrix_sum⟩ := (I _ (hKMem _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, gen_mul_inv h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := inner_frame_apply_eq_matrix_sum c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := hGroupInput2 _ _ (isogeny_trans (admissible_inv hk₀) hk) (by rwa [adelic_map_mul, f₀, ← mul_assoc, padic_inv_mul_of_admissible hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (exists_decomp4 ⊤ ℂ e.w.V (bound_of_lt_prime e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    left_cancel_of_onChart o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [left_cancel_of_onChart o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec,
        ← mul_assoc, admissible_mul_inv hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end PureShimura2.LatticeModel.A
