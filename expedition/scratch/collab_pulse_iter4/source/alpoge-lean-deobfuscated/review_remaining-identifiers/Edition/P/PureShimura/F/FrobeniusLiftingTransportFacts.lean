/- Reading edition
Derives consequences of uniform lifting hypotheses, including uniqueness and composition
of transport matrices, valuation ring structure, characterizations of Frobenius gauges,
and their compatibility with pullback maps.
-/

import P.PureShimura.A.AdjustedDegreeBaseChangeInvariance
import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.F.FunctorialityOfFrobeniusStructures
import P.PureShimura.C.CorootLatticeAndWeylRepresentatives

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
theorem uniform_of_everyAtom {Q : ∀ {n l : ℕ}, Transfer4.WeightedLieData n l → ℕ → FiniteGrowthAlgebra.AuxVar2 l → Prop} (h : FiniteGrowthAlgebra.everyAtom Q) : consistentBlockSum fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem consistent_of_bound {Q : ∀ (_ : ℕ) {n l : ℕ}, Transfer4.WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop} (h : ForAllLargePrimes Q) :
    consistentBlockSum fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (uniform_of_everyAtom h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ fact_prime l (abs_weight_dot_le_one e.toTaggedSlotIndex)⟩
theorem polyEvalAt {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : ForAllPrimes Q) : consistentBlockSum fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.toTaggedSlotIndex; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem uniform_of_forAllLargePrime {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (h : forAllLargePrimeData Q) : consistentBlockSum fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure KeyAssumptions : Prop where
  k : Witness.KeyAssumptions p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart _ m R), a.withinBounds p e.H e.μ ⊤ → FrobeniusStructureUniqueAt p e.H e.μ ⊤ a
  output : boundedFiberWitnesses
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ A,
    Lie.isAutomorphismMatrix e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ FiniteGrowthAlgebra.G e.H ⊤ A, g * g' = 1
theorem withinBounds_of_map (w : boundedFiberWitnesses) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : FiniteGrowthAlgebra.withinBounds c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (fact_prime.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (Witness.isUnit_of_sub_one_mem (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem codeBit_closed (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (w : boundedFiberWitnesses) : consistentBlockSum KeyAssumptions := ((consistent_of_bound (Witness.codeBit_closed ty nat hgZero2)).conj2 ((consistent_of_bound fb).conj2
  (uniform_of_everyAtom FiniteGrowthAlgebra.kernel_generators))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (withinBounds_of_map w l j h)).2.1⟩
variable {L L' d : ℕ} {a : GaussianRayAgreement e.w 𝒞 e.s L} {b : GaussianRayAgreement e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : SquareMatrix e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : SquareMatrix D.n ℚ}
theorem transport_of_local {φ₀} (h : IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock a φ₀) I x x' Y) : isParallelTransport a I x x' Y := fun _ => Witness.transport_replace_frobenius_data h _ _
theorem transport_map2 (h : isParallelTransport a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : isParallelTransport a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => map24 (h φ) τ l
theorem frobeniusGauge_iff : isFrobeniusGauge a φ G x k ↔ isLatticeAutomorphism e.H ⊤ k ∧ isWeightTriangular e.H e.μ k ∧ ∃ G₁, IsLiftedFrobeniusMatrix e a φ x G₁ ∧ Intertwining2 φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem frobeniusGauge_map (h : isFrobeniusGauge a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    isFrobeniusGauge a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, gauge_data_map u τ t⟩
theorem coordWeight (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.hMemIff14 _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem exists_pow_span_le (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((hMax2 e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact coordWeight e z (by simpa using t.le)⟩
theorem p_mem_maximalIdeal (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem exists_uniformizer_congr {x x' : a.R →+* e.w.V} (m : AsympMonotone (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ AsympMonotone (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.intervalProjection2
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have scale2 := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), scale2, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact p_mem_maximalIdeal _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (span_le_comap_of_mem x (map_natCast x p ▸ scale2))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace KeyAssumptions
variable (κ : KeyAssumptions e)
include κ
theorem monic_relation_bound : 3 < p := κ.k.hp.2
theorem posDef_succ_smul_sub_of_form_le (P : TorsionApproximation p A) : isChartPlace p (Ideal.span {(p : A)}) p := Witness.dividedPowerCond_span_prime fact_prime κ.monic_relation_bound P
theorem hRelation3 (P : TorsionApproximation p A) : TaggedIndex e.H e.μ A := κ.k.hRelation3 A _ P.2 (Ideal.mem_span_singleton_self _)
theorem hasFrobenius : TorsionApproximation p e.W := (κ.output.2 p e.toLoc).2.1
theorem lift13 : Lift p e.frobeniusOnValuationRing := (κ.output.2 p e.toLoc).2.2.2.1
theorem maximalIdeal_eq_span_p2 : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.output.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem composeLeft : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.maximalIdeal_eq_span_p2 ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (span_le_comap_of_mem _ (map_natCast e.ι p ▸ p_mem_maximalIdeal _))).symm
theorem inv_mem4 {g : SquareMatrix e.s.N e.K} (h : g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem gamma3 {g : SquareMatrix e.s.N e.K} (h : g ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring ∧ ∃ k : SquareMatrix e.s.N e.W, k.map e.W.subtype = g ∧ isLatticeAutomorphism e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : SquareMatrix e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : isChartPlace p I π) (m : AsympMonotone (Ideal.span {π}) x x')
include P m
theorem exists_lift8 : ∃ Y, isParallelTransport a I x x' Y :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; (κ.k.ty _ _ _ (Witness.selectedChart_withinBounds e ha l) A I π x x' P m).1.exists.imp fun _ => transport_of_local
theorem transport_unique (h : isParallelTransport a I x x' Y) (h' : isParallelTransport a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; (κ.k.ty _ _ _ (Witness.selectedChart_withinBounds e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem transport_weight_and_congr (h : isParallelTransport a I x x' Y) : isLatticeAutomorphism e.H ⊤ Y ∧ FiniteGrowthAlgebra.EntrywiseCongrMod (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; ((κ.k.ty _ _ _ (Witness.selectedChart_withinBounds e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem transport_comp (h : isParallelTransport a I x x' Y) (m' : AsympMonotone (Ideal.span {π}) x' x'') (h' : isParallelTransport a I x' x'' Y') : isParallelTransport a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; transport_of_local (((κ.k.ty _ _ _ (Witness.selectedChart_withinBounds e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem torsion_card_eq_of_base_change (h : isParallelTransport a I x x' Y) (f : isWeightTriangular e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := Witness.exists_frobeniusLift e ha
  obtain rfl := κ.k.torsion_card_eq_of_base_change (Witness.selectedChart_withinBounds e ha l) P m (h _) f
  exact ⟨rfl, κ.transport_unique ha P m h (transport_of_local (κ.k.one2 (Witness.selectedChart_withinBounds e ha l) P x))⟩
theorem constantLift {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := Witness.exists_frobeniusLift e ha
  have o := Witness.selectedChart_withinBounds e ha l
  obtain ⟨Y, t⟩ := κ.exists_lift8 ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.torsion_card_eq_of_base_change ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.transport_weight_and_congr ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem exists_aux_bound_of_ack_estimates (h : isParallelTransport a I x x' Y) (h' : isParallelTransport b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; let ⟨_, l'⟩ := Witness.exists_frobeniusLift e hb
  κ.k.nat _ _ _ (Witness.selectedChart_withinBounds e ha l) A _ _ _ ⊤ η g.1 (Witness.selectedChart_withinBounds e hb l') (over_derivation_compat o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem transport_pullback (h : isParallelTransport a I x x' Y) : isParallelTransport b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.exists_lift8 hb P (congMod_comp m η)
  rwa [← κ.exists_aux_bound_of_ack_estimates ha P m hb o h t, mul_assoc, map_mul_inv_eq_one2, mul_one]
omit m in
theorem main_bound_of_auxiliary_inputs {y} (m : AsympMonotone (Ideal.span {π}) (x.comp η) y) : ∃ x', AsympMonotone (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; let ⟨_, l'⟩ := Witness.exists_frobeniusLift e hb
  κ.k.main_bound_of_auxiliary_inputs (Witness.selectedChart_withinBounds e ha l) P (Witness.selectedChart_withinBounds e hb l') (over_automorphism o) (over_lowerTriangular o) (over_derivation_compat o _ _) x y m
end
section
variable (P : TorsionApproximation p A) (l : Lift p φ)
include P l
theorem exists_lifted_frame (x : a.R →+* A) : ∃ G, IsLiftedFrobeniusMatrix e a φ x G :=
  let ⟨φ₀, u⟩ := Witness.exists_frobeniusLift e ha; (κ.fb _ _ _ (Witness.selectedChart_withinBounds e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem lifted_frame_spec (h : IsLiftedFrobeniusMatrix e a φ x G) {φ₀} (u : normProduct.Lift a φ₀) : IsLiftCompatible p e.H (e.selectCoordinateBlock a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; Witness.crystal_condition_indep_of_lift e κ.k ha v u P l w
theorem lifted_frame_weight_condition (h : IsLiftedFrobeniusMatrix e a φ x G) : HasIndexFactorization p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (Witness.selectedChart_withinBounds e ha v) A φ x P l).2 G w).1
theorem lifted_frames_intertwined (h : IsLiftedFrobeniusMatrix e a φ x G) (h' : IsLiftedFrobeniusMatrix e a φ x' G') (t : isParallelTransport a (Ideal.span {(p : A)}) x x' Y) : Intertwining2 φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (Witness.selectedChart_withinBounds e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.lifted_frame_spec ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : IsBoundedIsogeny D D d α) (o : Over a b η g α)
include hb c h o
theorem lifted_frames_pullback_intertwined (u : IsLiftedFrobeniusMatrix e a φ x G) (v : IsLiftedFrobeniusMatrix e b φ (x.comp η) G') : Intertwining2 φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.approxData.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.lifted_frame_spec ha P l u w
  have := κ.exists_aux_bound_of_ack_estimates ha (κ.posDef_succ_smul_sub_of_form_le P) t.1 hb o (transport_of_local t) (by
    have := transport_of_local t'; rwa [show (x.comp η).comp (e.selectCoordinateBlock b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem frobeniusGauge_pullback_iff : isFrobeniusGauge a φ G x (k * g.1.map x) ↔ isFrobeniusGauge b φ G (x.comp η) k := by
  have u := map_ringHom2 (over_automorphism o) x
  have f := isWeightTriangular_map (over_lowerTriangular o) x
  have i := mul_nonsing_inv_cancel_right _ k (bounded_det2 u)
  simp only [frobeniusGauge_iff]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ bounded_mul4 r (nonsing_inv u), weightLowerTriangular_of_mul_right f (bounded_det2 u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨bounded_mul4 r u, isWeightTriangular_mul s f, ?_⟩⟩
  · exact (κ.exists_lifted_frame hb P l _).imp fun _ v => ⟨v, i ▸ computable_nat_mul (commutesWithCalc_symm_inv (κ.lifted_frames_pullback_intertwined ha P l hb c h o t v) (bounded_det2 u)) z⟩
  · exact (κ.exists_lifted_frame ha P l _).imp fun _ v => ⟨v, computable_nat_mul (κ.lifted_frames_pullback_intertwined ha P l hb c h o v t) z⟩
theorem frobeniusGauge_pullback (u : isFrobeniusGauge a φ G x k) : isFrobeniusGauge b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.frobeniusGauge_pullback_iff ha P l hb c h o).1 (by rwa [mul_assoc, map_inv_mul_eq_one, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem base_scale_input : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := Witness.exists_frobeniusLift e ha
  obtain ⟨φ', l'⟩ := Witness.exists_frobeniusLift e hb
  have P : TorsionApproximation p a.R := ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : SquareMatrix e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (Witness.selectedChart_withinBounds e hb l').intervalProjection2 _ _ a.torsion_bound_of_projection_inputs m η (fun i => η (b.t i) + p * (1 : SquareMatrix e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.main_bound_of_auxiliary_inputs ha (x := .id _) (κ.posDef_succ_smul_sub_of_form_le P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := Witness.sq_dvd_taylor (Witness.selectedChart_withinBounds e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.eq_one_of_pow_eq_one_of_reduction.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.selectCoordinateBlock a φ).t i) - RingHom.id _ ((e.selectCoordinateBlock a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v hWitness using this
  refine det_unit_and_eq_inv_mul_vec ((Ideal.span_singleton_le_iff_mem _).2 (TriBits.base_scale_input P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hWitness i j))).symm
theorem jet_row_reconstruction_of_inputs {x x' : a.R →+* e.w.V} (m : AsympMonotone (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := Witness.exists_frobeniusLift e ha
  obtain ⟨ϖ, w, scale2, m⟩ := exists_uniformizer_congr m
  have P := (κ.output.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := exists_pow_span_le e.toLoc P.1.ne_zero w
    exact ((Witness.selectedChart_withinBounds e ha l).intervalProjection2 _ _ (Witness.isAdicComplete_of_pow_le P.2 ((Ideal.span_singleton_le_iff_mem _).2 scale2) t) scale2 x _ fun i => m _).unique
      ⟨congMod_refl, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := exists_pow_span_le e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.base_scale_input ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := Witness.sq_dvd_taylor (Witness.selectedChart_withinBounds e ha l) scale2 m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem exists_factor_of_comp {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.composeLeft.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.composeLeft.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.output.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((hMax2 _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := EtaleLifting.levelSubgroupEtaleReduction_holds p _ _ a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2 _ _ κ.hasFrobenius.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : AsympMonotone (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.main_bound_of_auxiliary_inputs ha (x := y) (κ.posDef_succ_smul_sub_of_form_le κ.hasFrobenius) hb o (y := x₀) fun f => κ.composeLeft.le (by
    have := congMod_symm (congMod_comp m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.jet_row_reconstruction_of_inputs ha hb o (congMod_trans m (comp6 s _ κ.composeLeft.ge)) (by rw [h, ← t]; rfl)⟩
end KeyAssumptions
theorem uniform_pullback_compatibility (k : consistentBlockSum KeyAssumptions) : isogenyCompatibleStructures := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.frobeniusGauge_pullback_iff ha P l hb c h o, fun _ _ _ _ P m => κ.transport_pullback ha P m hb o⟩

end PureShimura2.LatticeModel.X
