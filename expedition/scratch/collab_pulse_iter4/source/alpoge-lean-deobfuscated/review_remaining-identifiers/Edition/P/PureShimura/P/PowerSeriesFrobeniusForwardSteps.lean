/- Reading edition
Establishes power-series facts about Frobenius lifts, weight minors and their
determinants, and packages strengthened lifting hypotheses that make forward steps
transport along isogenies and level changes.
-/

import P.PureShimura.F.FrameMatricesAndTwistedRelations
import P.PureShimura.F.FrobeniusIterateDivisibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
section
variable {n l p : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : SquareMatrix n A}
theorem X_dvd_sub_const (f : FormalCoordinateData 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem lift_comp_constantCoeff {φ₀ : A →+* A} {φ : FormalCoordinateData 1 A →+* FormalCoordinateData 1 A} (p0 : p ≠ 0) (h : isPowerSeriesFrobeniusLift p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := X_dvd_sub_const f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem weightMinor_mul (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : weightOneMinor H μ (X' * Y) = weightOneMinor H μ X' * weightOneMinor H μ Y := by
  rw [weightOneMinor, weightOneMinor, weightOneMinor, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem map_det3 (τ : A →+* B) : weightOneMinor H μ (G.map τ) = τ (weightOneMinor H μ G) := (τ.map_det _).symm
theorem isUnit_weightMinor_of_twist {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : TorsionApproximation p A) (c : Intertwining2 φ G₁ G k) (u : HasIndexFactorization p H μ Λ G₁) (a : IsUnit k.det)
    (f : isWeightTriangular H μ k) (h : IsUnit (weightOneMinor H μ G)) : IsUnit (weightOneMinor H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (weightOneMinor H μ k) := .of_mul_eq_one_right (weightOneMinor H μ k⁻¹) (by
    rw [← weightMinor_mul z, nonsing_inv_mul _ a, weightOneMinor, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← weightMinor_mul z, c, ← map_det3, Matrix.map_mul, weightMinor_mul, map_det3 (G := G₁)] at this
  · exact det_unit_and_eq_inv_mul_vec ((Ideal.span_singleton_le_iff_mem _).2 (TriBits.base_scale_input P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, hCofWeight, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
variable (e) in
structure LiftingHypothesesWithPairs : Prop extends KeyAssumptions e where
  power_series_lift_properties : PowerSeriesLiftProperties
  frobenius_power_series_extension : ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart _ m R), a.withinBounds p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, isPowerSeriesFrobeniusLift p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → IsLiftCompatible p e.H a φ₀ x₀ G₀ →
    HasIndexFactorization p e.H e.μ ⊤ G → isLatticeAutomorphism e.H ⊤ k₀ → Intertwining2 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × SquareMatrix _ _,
    isLatticeAutomorphism e.H ⊤ z.2 ∧ isWeightTriangular e.H e.μ z.2 ∧ (∃ G₁, IsLiftCompatible p e.H a φ z.1 G₁ ∧ Intertwining2 φ G₁ G z.2) ∧
    ∃ Y, IsPrimrecBoundedIndex e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  transcendenceRank2 : ∀ (r : IsRegularCoweight e.toLoc) N (𝔞 : firstCoordsSubmodule r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.LocalCompatibility2 ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.LocalCompatibility2 ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem uniform_lifting_hypotheses_with_pairs (k : consistentBlockSum KeyAssumptions) (power_series_lift_properties : PowerSeriesLiftProperties) (frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension) : consistentBlockSum LiftingHypothesesWithPairs := (k.conj2 ((consistent_of_bound frobenius_power_series_extension).conj2 (consistent_of_bound (transcendenceRank2 power_series_lift_properties)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, power_series_lift_properties, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.hasFrobenius s).2.2 1 _ _ _ _ r.scale2.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : IsRegularCoweight e.toLoc} {𝔞 : firstCoordsSubmodule r N} {P P' Q Q' : CoordinateFamily e}
theorem frobenius_comp_constantCoeff (r : IsRegularCoweight e.toLoc) : e.frobeniusOnValuationRing.comp constantCoeff = constantCoeff.comp r.φ₁ := lift_comp_constantCoeff fact_prime.ne_zero r.scale2.1
theorem of_boundedStrip (r : IsRegularCoweight e.toLoc) : HasExpGrowthOnReals e (r.ι.comp C) r.φ := ⟨r.of_boundedStrip.1, r.of_boundedStrip.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.scale2.2.1 (C c)).trans (congrArg r.ι (r.scale2.1.2.2.2 c)), r.of_boundedStrip.2.2.1⟩
theorem baseSubmodule2 {f} (h : ¬ (p : FormalCoordinateData 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.of_boundedStrip.2.2.1.exists_inv fun z => h (r.of_boundedStrip.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (Witness.isUnit_of_sub_one_mem (z := y * r.ι f) r.of_boundedStrip.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem frames_of_forward_step {a a' : GaussianRayAgreement e.w 𝒞 e.s L} {x x'} (s : 𝔞.ForwardStep a a' x x' P Q) :
    (∃ E, a.On2 (e.ι.comp x) P.y E) ∧ ∃ E, a'.On2 (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace LiftingHypothesesWithPairs
variable (κ : LiftingHypothesesWithPairs e)
include κ
theorem pS : TorsionApproximation p (FormalCoordinateData 1 e.W) := (κ.power_series_lift_properties p 1 _ _ fact_prime κ.hasFrobenius κ.lift13).2.2.1
theorem hLift25 (r : IsRegularCoweight e.toLoc) : Lift p r.φ₁ := (κ.power_series_lift_properties p 1 _ _ fact_prime κ.hasFrobenius κ.lift13).2.1 _ r.scale2.1
theorem injective_iota (r : IsRegularCoweight e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  eq_zero_of_forall_pow_dvd2 κ.pS fun i => pow_dvd_of_saturated r.of_boundedStrip.2.2.2 r.of_boundedStrip.1.1 i f (h ▸ dvd_zero _)
section
variable {a : GaussianRayAgreement e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} {f : a.R →+* FormalCoordinateData 1 e.W}
include ha
theorem existsUnique_lift2 {x k₀} (w : HasIndexFactorization p e.H e.μ ⊤ G) (h : isFrobeniusGauge a e.frobeniusOnValuationRing (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* FormalCoordinateData 1 e.W) × SquareMatrix _ _,
    isFrobeniusGauge a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.maximalIdeal_eq_span_p2 ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, hZSpec⟩ := κ.frobenius_power_series_extension _ _ _ (Witness.selectedChart_withinBounds e ha l) _ 1 _ _ x G₀ G k₀ r.scale2.1 this fb w u c
  have i := bounded_det2 (map_ringHom2 h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.torsion_card_eq_of_base_change ha (κ.posDef_succ_smul_sub_of_form_le κ.hasFrobenius) t.1 (transport_of_local t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact isWeightTriangular_mul (inv10 (isWeightTriangular_map h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨hCompLeft, hCompRight, G₁, hSizeBound, hGLe⟩ := frobeniusGauge_iff.1 g
  exact hZSpec z' ⟨hCompLeft, hCompRight, ⟨G₁, κ.lifted_frame_spec ha κ.pS (κ.hLift25 r) hSizeBound l, hGLe⟩, 1, g1 ▸ κ.k.one2 (Witness.selectedChart_withinBounds e ha l) (κ.posDef_succ_smul_sub_of_form_le κ.hasFrobenius) _, (mul_one _).trans g2⟩
theorem eq_C_constantCoeff {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : FormalCoordinateData 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.constantLift ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.posDef_succ_smul_sub_of_form_le κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.hasFrobenius.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem prob {y E} (o : a.On2 (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : FormalCoordinateData 1 e.W →+* A} {I π z}
    (P : isChartPlace p I π) (m : AsympMonotone (Ideal.span {π}) (i.comp f) z) : pairConsistencyIndicator e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.constantLift ha P m h).symm.trans (congrArg i (κ.eq_C_constantCoeff ha h))⟩⟩
theorem exists_unit_weightMinor_twist (F : isFrobeniusGauge a r.φ₁ G f k) (h : ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G) :
    ∃ G₁, IsLiftedFrobeniusMatrix e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (weightOneMinor e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := frobeniusGauge_iff.1 (frobeniusGauge_map F r.ι r.scale2.2.1)
  ⟨G₁, s, isUnit_weightMinor_of_twist (abs_weight_dot_le_one e.toTaggedSlotIndex) r.of_boundedStrip.1 t (κ.lifted_frame_weight_condition ha r.of_boundedStrip.1 r.of_boundedStrip.2.1 s) (bounded_det2 u) v (map_det3 r.ι ▸ baseSubmodule2 h)⟩
end
variable {a a' c : GaussianRayAgreement e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem forward_step_transport (s : 𝔞.ForwardStep a a' x x' P Q) {b b' : GaussianRayAgreement e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ levelCongruenceSet D p 3) (m' : Q'.a ∈ levelCongruenceSet D p 3) (u : P'.y = translateWitt α P.y ∧ P'.a = auxWidth p α * P.a * θ ∧ P'.E * ratMatrixToComplex α = P.E)
    (v : Q'.y = translateWitt α' Q.y ∧ Q'.a = auxWidth p α' * Q.a * θ ∧ Q'.E * ratMatrixToComplex α' = Q.E) : 𝔞.ForwardStep b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', hMod4, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have three_dvd_three_mul := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.frobeniusGauge_pullback ha κ.pS (κ.hLift25 r) hb c h o F,
    by rw [Matrix.map_mul]; exact thetaData_over_transport κ.monic_relation_bound three_dvd_three_mul h o W u.1 u.2.2⟩, ⟨κ.frobeniusGauge_pullback ha' κ.pS (κ.hLift25 r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact thetaData_over_transport κ.monic_relation_bound three_dvd_three_mul h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.transport_pullback ha' (κ.posDef_succ_smul_sub_of_form_le r.of_boundedStrip.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := adjusted_degree_transport κ.monic_relation_bound (levelSet_mul_mem mQ (levelSet_inv_mem κ.monic_relation_bound hMod4)) (levelSet_mul_mem m' (levelSet_inv_mem κ.monic_relation_bound m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * auxWidth p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (auxWidth p α), padic_inv_mul_of_admissible h, mul_one,
        gen_inv_mul κ.monic_relation_bound hMod4.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, gen_mul_inv κ.monic_relation_bound m.1, mul_one, ← mul_assoc, mul_assoc _ _ (auxWidth p α), padic_inv_mul_of_admissible h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := map_inv_mul_eq_one (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (map_mul_inv_eq_one2 (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem forward_step_scale_level_three (s : 𝔞.ForwardStep a a' x x' P Q) {k} (m : k ∈ levelCongruenceSet D p (3 * L)) : 𝔞.ForwardStep a a' x x' P (Q.rightMulA k) :=
  let ⟨ha, ha', hMod4, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', hMod4, levelSet_mul_mem mQ (mono41 m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, adjusted_degree_congr (congruentMod_iff_entry_bounds.2 fun q =>
    (mul_one Q.a ▸ (entry_bound_sub_self (a := Q.a) (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 m.2.1 q).symm (norm_nonneg _) (entry_bound_one_of_mem_levelSet mQ) (entry_bound_one_of_mem_levelSet m)).computable_nat_mul
      (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (entry_bound_one_of_mem_levelSet mQ) (congruent_one_zero_iff.1 hMod4.2.2 q)) ψ⟩
theorem forwardStep_of_over (hBase77 : specializeUniform (rfl : congruenceTransferAlongCovers = consistentBlockSum _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.On2 (e.ι.comp x'') Q.y E) (s : 𝔞.ForwardStep a a' x (x''.comp η) P Q) : 𝔞.ForwardStep a c x x'' P Q := by
  obtain ⟨ha, ha', hMod4, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have three_dvd_three_mul := dvd_mul_right 3 L
  have wn := gateInput_map2 (κ.transcendenceRank2 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have hConstantCoeff := frobeniusGauge_map F' constantCoeff (frobenius_comp_constantCoeff r)
  rw [e'] at hConstantCoeff W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.existsUnique_lift2 (r := r) hc wn ((κ.frobeniusGauge_pullback_iff hc κ.hasFrobenius κ.lift13 ha' c1 absoluteHeight_self o).2 hConstantCoeff)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.existsUnique_lift2 ha' wn hConstantCoeff).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.frobeniusGauge_pullback hc κ.pS (κ.hLift25 r) ha' c1 absoluteHeight_self o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (map_mul_inv_eq_one2 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.posDef_succ_smul_sub_of_form_le r.of_boundedStrip.1
  obtain ⟨z, m, rfl⟩ := κ.main_bound_of_auxiliary_inputs hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.exists_lift8 hc pd m
  obtain rfl := κ.transport_unique ha' pd (t (.id _)).1 (κ.transport_pullback hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_unit_weightMinor_twist ha T.1 hs
  refine ⟨ha, hc, hMod4, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ thetaData_over_pullback κ.monic_relation_bound three_dvd_three_mul three_dvd_three_mul o w W'⟩, z, Y₁, t₁,
    hBase77 L cp a ha _ _ _ (of_boundedStrip r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.prob hc w pd m) ?_⟩
  convert ψ using 1
  have i := map_inv_mul_eq_one (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (map_mul_inv_eq_one2 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end LiftingHypothesesWithPairs
theorem forward_step_stability_of_uniform (k : consistentBlockSum LiftingHypothesesWithPairs) (hBase77 : congruenceTransferAlongCovers) : forwardStepStability := (k.conj2 hBase77).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.forward_step_transport s hb hb', fun _ hc _ _ _ _ o t w => κ.forwardStep_of_over u cp hc o w (t ▸ s), fun _ => κ.forward_step_scale_level_three s⟩

end PureShimura2.LatticeModel.X
