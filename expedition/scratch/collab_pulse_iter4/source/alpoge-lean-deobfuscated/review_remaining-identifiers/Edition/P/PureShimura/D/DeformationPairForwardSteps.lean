/- Reading edition
Packages deformation hypotheses for pairs over power series rings and proves forward steps
extend along over maps, with uniqueness of lifts and equivalence of targets up to scaled
level elements.
-/

import P.PureShimura.P.PowerSeriesFrobeniusForwardSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L M N d : ℕ} {r : IsRegularCoweight e.toLoc} {𝔞 : firstCoordsSubmodule r N}
  {P P' Q Q' Q₁ Q₂ : CoordinateFamily e} {γ : IntGL D.n}
variable (𝔞) in
structure LevelFunction (i : FormalCoordinateData 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) : Prop where
  hi : (r.A d).subtype.comp i = r.ι
  pd : isChartPlace p I π
  ex : ∃ t ev, r.consistentBlockSum d t ev
  sep : ∀ y : r.A d, (∀ t ev, r.consistentBlockSum d t ev → ev y = 0) → y = 0
  ev : ∀ t ev, r.consistentBlockSum d t ev → ev π ∈ maximalIdeal _ ∧ ev.comp (i.comp C) = e.ι ∧ AsympMonotone (maximalIdeal _) (e.ι.comp constantCoeff) (ev.comp i)
  main_of_components5 : ∀ L : ℕ, L.Coprime p → ∀ a ∈ e.𝒜 (3 * L), ∀ a' ∈ e.𝒜 (3 * L), ∀ κ f f' k k' G G',
    powerSeriesTransportCongruence a a' r N κ f f' (k'⁻¹ * frobTwist r.φ₁ 𝔞.G 𝔞.Γ N * k) → isFrobeniusGauge a r.φ₁ G f k → isFrobeniusGauge a' r.φ₁ G' f' k' →
    ∃ x' Y, AsympMonotone (Ideal.span {π}) (i.comp f') x' ∧ isParallelTransport a' I (i.comp f') x' Y ∧ exponentialTransportMatrix e N a a' κ (r.ι.comp C) (r.ι.comp f)
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * frobTwist r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map (r.A d).subtype) ∧ ∀ t ev, r.consistentBlockSum d t ev →
      ∃ α y, IsSplitGadget e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * frobTwist r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map ev)
variable (e) in
structure PairDeformationHypotheses : Prop extends LiftingHypothesesWithPairs e where
  hOrderAux : LocalHypotheses e
  hBase77 : specializeUniform (rfl : congruenceTransferAlongCovers = consistentBlockSum _) e
  hDecompose4 : ∀ r N (𝔞 : firstCoordsSubmodule (e := e) r N), ∃ d i I π, LevelFunction (d := d) 𝔞 i I π
theorem uniform_pairDeformation_of_goodHash (k : consistentBlockSum LiftingHypothesesWithPairs) (hBase77 : congruenceTransferAlongCovers) (main_of_components5 : congruenceLiftsToTubes) (recoversCoordinates_of_inputs : StripFiltrationProperties) (den : TwistedIterateChartBound) : consistentBlockSum fun e => LocalHypotheses e → PairDeformationHypotheses e :=
  (k.conj2 (consistentBlockSum.conj2 hBase77 ((uniform_of_forAllLargePrime main_of_components5).conj2 ((polyEvalAt recoversCoordinates_of_inputs).conj2 (polyEvalAt (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, main_of_components5⟩, ⟨_, recoversCoordinates_of_inputs⟩, _, den⟩ hOrderAux => ⟨κ, hOrderAux, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, recoversCoordinates_of_inputs⟩ := recoversCoordinates_of_inputs r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := recoversCoordinates_of_inputs (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast fact_prime.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, hMemFirst, hMemSecond⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => main_of_components5 r hOrderAux L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.hRelation3 κ.pS).pair_double_level (κ.transcendenceRank2 r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.hMemIff14 t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => fact_prime.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.scale2.2.2.symm)).trans (hMemSecond (r.scale2.2.2 ▸ mem _ _))
    refine ⟨(hMax2 _ _).2 ?_, RingHom.ext fun c => hMemFirst c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.scale2.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := X_dvd_sub_const s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (hMemFirst _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (hMax2 _ _).2 t1 : ev _ ∈ _)⟩
theorem level_three_of_congruent_hom {j α κ} (h : IsBoundedIsogeny D D (p ^ j) α) (c : congruentModAwayFromP (3 * L) (auxWidth p α) κ) (m : κ ∈ levelCongruenceSet D p 3) : auxWidth p α ∈ levelCongruenceSet D p 3 :=
  padic_mem_levelSet_of_pPower h (eqv_of_congr three_pos (congruentMod_iff_entry_bounds.2 fun q => adelic_map_one (p := p) (n := D.n) ▸
    ((congruentMod_iff_entry_bounds.1 c q).mono (norm_natCast_le_of_dvd q (dvd_mul_right 3 L))).trans (congruentMod_iff_entry_bounds.1 m.2.1 q)))
theorem triv : P.y = translateWitt 1 P.y ∧ P.a = auxWidth p 1 * P.a ∧ P.E * ratMatrixToComplex (1 : SquareMatrix D.n ℚ) = P.E :=
  ⟨(rational_action_one _).symm, by rw [adelic_map_one, one_mul], by rw [rat_cast_single_one, Matrix.mul_one]⟩
theorem trivial_action_triple : P.y = translateWitt 1 P.y ∧ P.a = auxWidth p 1 * P.a * 1 ∧ P.E * ratMatrixToComplex (1 : SquareMatrix D.n ℚ) = P.E := ⟨triv.1, triv.2.1.trans (mul_one _).symm, triv.2.2⟩
theorem comp_injective2 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => injective11 _ (DFunLike.congr_fun h r)
theorem pairRelation_congr (h : 𝔞.FieldInequalityAt M P Q) (u : Eq P P') (v : Eq Q Q') : 𝔞.FieldInequalityAt M P' Q' :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', trans8 (symm12 u) s, trans8 (symm12 v) t, w⟩
theorem bounds_of_pairRelation (h : 𝔞.FieldInequalityAt M P Q) : Q.withinBounds :=
  let ⟨_, _, _, _, _, _, _, t, w⟩ := h; withinBounds_of_eq (symm12 t) ⟨(frames_of_forward_step w).2.elim fun _ => hgIntegrable, w.2.2.2.1.1⟩
variable {a a' b a₁ a₂ : GaussianRayAgreement e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
theorem cast_val_of_dvd (cp : L.Coprime p) (ha : a ∈ e.𝒜 _) (hb : b ∈ e.𝒜 _) (u : γ ∈ D.level2 3) {y z z' E E'} (o : a.On2 z y E)
    (o' : b.On2 z' (translateWitt (castMap2 γ) y) E') : ∃ c ∈ e.𝒜 (3 * L), ∃ c' ∈ e.𝒜 (3 * L), ∃ η g η₂ g₂ η₁ g₁ w E, Over c a η g 1 ∧
      Over c c' η₂ g₂ 1 ∧ Over c' b η₁ g₁ (castMap2 γ) ∧ c.On2 w y E ∧ w.comp η = z ∧ (w.comp η₂).comp η₁ = z' := by
  obtain ⟨c', h', w', η₁, g₁, E₁, o₁, rfl, v₁⟩ := exists_lift_over (L := 3 * L) hb (by ring) cp (Nat.coprime_one_left p) (height_of_mem_congruence u) (family_mem o) o'
  obtain ⟨c, h, η, η₂, g, g₂, w, v, v₂, rfl, rfl, E₂, o₂⟩ := e.approxData.meet _ a ha c' h' _ _ _ _ _ o o₁
  exact ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, E₂, v, v₂, v₁, o₂, rfl, rfl⟩
variable (a Q x 𝔞) in
def LiftCondition (i : FormalCoordinateData 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) (f : a.R →+* FormalCoordinateData 1 e.W) (k : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) (z : a.R →+* r.A d)
    (Y : SquareMatrix e.s.N (r.A d)) : Prop := constantCoeff.comp f = x ∧ isLatticeAutomorphism e.H ⊤ k ∧ isWeightTriangular e.H e.μ k ∧
  IsFrameFactorization a Q x (e.iteratedTwist 𝔞.b N 𝔞.h') (k.map constantCoeff) ∧ AsympMonotone (Ideal.span {π}) (i.comp f) z ∧ isParallelTransport a I (i.comp f) z Y
theorem LevelFunction.hProd5 {i I π} (R : LevelFunction (d := d) 𝔞 i I π) {f k z Y} (h : LiftCondition 𝔞 Q a x i I π f k z Y) {t ev} (v : r.consistentBlockSum d t ev) :
    AsympMonotone (maximalIdeal _) (e.ι.comp x) (ev.comp z) :=
  h.1 ▸ congMod_trans (congMod_comp (R.ev t ev v).2.2 f) (comp6 h.2.2.2.2.1 ev (span_le_comap_of_mem _ (R.ev t ev v).1))
namespace PairDeformationHypotheses
variable (κ : PairDeformationHypotheses e) (cp : L.Coprime p)
include κ
theorem forward_step_extend_right (s : 𝔞.ForwardStep a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : IsBoundedIsogeny D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ levelCongruenceSet D p 3)
    (v : Q'.y = translateWitt α Q.y ∧ Q'.a = auxWidth p α * Q.a ∧ Q'.E * ratMatrixToComplex α = Q.E) : 𝔞.ForwardStep a b x (x'.comp η) P Q' :=
  κ.forward_step_transport (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) absoluteHeight_self h over_refl o s.2.2.1 m trivial_action_triple
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem forward_step_extend_left (s : 𝔞.ForwardStep a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : IsBoundedIsogeny D D 1 α) (o : Over a b η g α) (m : P'.a ∈ levelCongruenceSet D p 3)
    (v : P'.y = translateWitt α P.y ∧ P'.a = auxWidth p α * P.a ∧ P'.E * ratMatrixToComplex α = P.E) : 𝔞.ForwardStep b a' (x.comp η) x' P' Q :=
  κ.forward_step_transport (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h absoluteHeight_self o over_refl m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ trivial_action_triple
theorem lift_unique_of_constantCoeff (ha : a ∈ e.𝒜 _) {f k f' k'} (T : LiesOverIdeal a r P 𝔞.h 𝔞.G f k) (T' : LiesOverIdeal a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := frame_unique_of_three_dvd κ.monic_relation_bound (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.existsUnique_lift2 ha (κ.transcendenceRank2 r N 𝔞).1.wn.1 (frobeniusGauge_map F constantCoeff (frobenius_comp_constantCoeff r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.inv_mem4 (κ.transcendenceRank2 r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (mul_right_cancel3 o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem exists_forwardStep_of_eq (s : 𝔞.ForwardStep a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ levelCongruenceSet D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.On2 z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.ForwardStep a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := exists_congruence_of_eq κ.monic_relation_bound t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (frames_of_forward_step s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := cast_val_of_dvd cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.exists_factor_of_comp h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := comp_injective2 q
  exact ⟨_, rfl, κ.forward_step_extend_right (κ.forward_step_extend_right (κ.forwardStep_of_over κ.hBase77 cp h v₀ o₂ s) h' absoluteHeight_self v₂ s.2.2.2.1 triv) hb (height_of_mem_congruence u) v₁ m v⟩
theorem pre (s₁ : 𝔞.ForwardStep a a₁ x x₁ P Q₁) (s₂ : 𝔞.ForwardStep a a₂ x x₂ P Q₂) {i I π} (R : LevelFunction (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    LiftCondition 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ LiftCondition 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.consistentBlockSum d t ev → ∃ γ ∈ D.level2 3,
      congruentModAwayFromP (3 * L) (auxWidth p (castMap2 γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.On2 (ev.comp z₁) y E ∧ a₂.On2 (ev.comp z₂) (translateWitt (castMap2 γ) y) E' ∧
        E' * ratMatrixToComplex (castMap2 γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, hMem, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.lift_unique_of_constantCoeff ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.main_of_components5 L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.main_of_components5 L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := frobeniusGauge_iff.1 F₁
  obtain ⟨A₂, B₂, -⟩ := frobeniusGauge_iff.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_unit_weightMinor_twist ha T.1 hs
  have U₁ := bounded_mul4 (κ.transport_weight_and_congr h₁ R.pd n₁ t₁).1 (map_ringHom2 (nonsing_inv A₁) i)
  have U₂ := bounded_mul4 (κ.transport_weight_and_congr h₂ R.pd n₂ t₂).1 (map_ringHom2 (nonsing_inv A₂) i)
  have hLevel := levelSet_inv_mem κ.monic_relation_bound hMem
  have ψ := κ.hOrderAux.wittVariables L cp a ha _ _ _ (of_boundedStrip r) N _ _ a₁ h₁ a₂ h₂ _ (levelSet_mul_mem m₁ hLevel) _ (levelSet_mul_mem m₂ hLevel) _ _ _ _ fr u
    (map_ringHom2 (bounded_mul4 U₂ (nonsing_inv U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (bounded_det2 U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, gen_mul_inv κ.monic_relation_bound hLevel.1, mul_one, ← R.hi] at ψ
  have := map12 ev (of_injective3 (j := i.comp C) (r.A d).subtype Subtype.val_injective (bounded_degree_of_adjusted r.of_boundedStrip.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.hOrderAux.extended_group_law_consequences L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := exists_congruence_of_height h (Nat.coprime_one_left p) three_pos (finiteness_branch_of_auxiliary_results κ.monic_relation_bound) (level_three_of_congruent_hom h c (levelSet_mul_mem m₂ (levelSet_inv_mem κ.monic_relation_bound m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem equiv_scaled_of_close_steps {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.ForwardStep a a' x x₁ P Q₁) (s₂ : 𝔞.ForwardStep a a' x x₂ P Q₂)
    (m : AsympMonotone (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : congruentModAwayFromP (3 * L) Q₁.a Q₂.a) : ∃ k ∈ levelCongruenceSet D p (3 * L), Eq Q₁ (Q₂.rightMulA k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.hDecompose4 r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.consistentBlockSum d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := exists_congruence_of_height (height_of_mem_congruence u) (Nat.coprime_one_left p) (pos_of_coprime ((finiteness_branch_of_auxiliary_results κ.monic_relation_bound).mul_left cp)) ((finiteness_branch_of_auxiliary_results κ.monic_relation_bound).mul_left cp)
      ⟨(congruence_image_mem_levelSet u).1, congruentMod_iff_entry_bounds.2 fun l => (congruentMod_iff_entry_bounds.1 q l).trans (gen_mul_inv κ.monic_relation_bound m₁.1 ▸ (congruentMod_iff_entry_bounds.1 c l).symm.computable_nat_mul (entry_bound_sub_self (norm_nonneg _))
        (norm_nonneg _) (entry_bound_one_of_mem_levelSet m₂) (congruent_one_zero_iff.1 m₁.2.2 l)), (congruence_image_mem_levelSet u).2.2⟩
    rw [s] at o' w
    have o' := on_translate u' o'
    have z := target_matches o o' (congMod_trans (congMod_symm (R.hProd5 H₁ v)) (congMod_trans m (R.hProd5 H₂ v)))
    rw [← z] at o'
    rw [frame_unique_of_three_dvd κ.monic_relation_bound (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((mul_right_cancel3 o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := congMod_trans n₁ (congMod_symm n₂)
  obtain ⟨Y, t⟩ := κ.exists_lift8 ha R.pd n
  obtain rfl := κ.transport_unique ha R.pd n₁ (κ.transport_comp ha R.pd n t n₂ t₂) t₁
  have u₁ := map_ringHom2 (nonsing_inv A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.transport_weight_and_congr ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (bounded_det2 (bounded_mul4 (κ.transport_weight_and_congr ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.torsion_card_eq_of_base_change ha R.pd n t (weightLowerTriangular_of_mul_right (isWeightTriangular_map (inv10 B₁ (bounded_det2 A₁)) i) (bounded_det2 u₁).isRegular (g ▸ isWeightTriangular_map (inv10 B₂ (bounded_det2 A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.injective_iota r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (bounded_det2 A₂)
  obtain ⟨γ, u, y, w⟩ := (chart_iff_exists_congruence o₁).1 o₂
  have hLift := levelSet_mul_mem (congruence_image_mem_levelSet (p := p) (roundedWeight_le_scaled (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (congr_iff_mem_levelSet κ.monic_relation_bound hLift m₂).1 (congruentMod_iff_entry_bounds.2 fun l => one_mul Q₂.a ▸ (congruentMod_iff_entry_bounds.1 (congruence_image_mem_levelSet u).2.1 l).computable_nat_mul (congruentMod_iff_entry_bounds.1 c l) (norm_nonneg _)
    (entry_bound_one_castInt _) (entry_bound_one_of_mem_levelSet m₂)), eq_of_congruence_translate u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [gen_mul_inv κ.monic_relation_bound m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem equiv_scaled_of_common_source (s₁ : 𝔞.ForwardStep a a₁ x x₁ P Q₁) (s₂ : 𝔞.ForwardStep a a₂ x x₂ P Q₂) : ∃ k ∈ levelCongruenceSet D p (3 * L), Eq Q₁ (Q₂.rightMulA k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.hDecompose4 r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (frames_of_forward_step s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := additional_joint_input_proof o' (subFamily_symm ((e.exists_iterated_contraction.expTower L 0 cp).2.2 1 c1 _ _ _ (height_of_mem_congruence u) (by
    rw [one_pow, mul_one]; exact subFamily_of_residue o₁ o (R.hProd5 H₁ v))))
  have t := eq_modularAction2 (P := Q₁) (height_of_mem_congruence u) c1
  obtain ⟨z, rfl, s⟩ := κ.exists_forwardStep_of_eq cp s₁ t (levelSet_mul_mem (congruence_image_mem_levelSet u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.equiv_scaled_of_close_steps cp s s₂ (congMod_trans n (congMod_symm (R.hProd5 H₂ v))) (congruentMod_iff_entry_bounds.2 fun l => by
    have := (congruentMod_iff_entry_bounds.1 q l).computable_nat_mul (entry_bound_sub_self (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (entry_bound_one_castInt _) (entry_bound_one_of_mem_levelSet m₁)
    rwa [mul_assoc, gen_inv_mul κ.monic_relation_bound m₁.1, mul_one] at this)
  exact ⟨k, m, trans8 t g⟩
omit cp
theorem forward_step_of_pairRelation (exs : specializeUniform (rfl : TransitionExistenceStatement = consistentBlockSum _) e) (c : M.Coprime p) (f : Frame2 P 𝔞.h 𝔞.b) (h : 𝔞.FieldInequalityAt M P Q) (m : P.a ∈ levelCongruenceSet D p 3)
    (m' : Q.a ∈ levelCongruenceSet D p 3) {a a' : GaussianRayAgreement e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.On2 x P.y E)
    (o' : a'.On2 x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.ForwardStep a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := exists_congruence_of_eq κ.monic_relation_bound u m s.2.2.1
  obtain ⟨_, o₁⟩ := (frames_of_forward_step s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := cast_val_of_dvd cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.exists_integral_point_and_gauge f (κ.transcendenceRank2 r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := comp_injective2 q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.hOrderAux N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.equiv_scaled_of_common_source cp s (κ.forward_step_extend_left (κ.forward_step_extend_left s₂ h' absoluteHeight_self v₂ m triv) s.1 (height_of_mem_congruence g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.exists_forwardStep_of_eq cp (κ.forward_step_scale_level_three (κ.forward_step_extend_left s₂ ha absoluteHeight_self v₀ m triv) mk) (symm12 (trans8 v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end PairDeformationHypotheses
theorem equiv_scaled_of_common_source (k : consistentBlockSum fun e => LocalHypotheses e → PairDeformationHypotheses e) : forwardStepUniqueness := k.mono fun _ κ _ hOrderAux _ _ _ _ _ _ _ _ _ _ _ _ cp => (κ hOrderAux).equiv_scaled_of_common_source cp
theorem forward_step_of_pairRelation (k : consistentBlockSum fun e => LocalHypotheses e → PairDeformationHypotheses e) (exs : TransitionExistenceStatement) : forwardStepIntegrality := (k.conj2 exs).mono
  fun _ ⟨κ, u⟩ _ hOrderAux _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ hOrderAux).forward_step_of_pairRelation u c f h m m' ha ha'

end PureShimura2.LatticeModel.X
