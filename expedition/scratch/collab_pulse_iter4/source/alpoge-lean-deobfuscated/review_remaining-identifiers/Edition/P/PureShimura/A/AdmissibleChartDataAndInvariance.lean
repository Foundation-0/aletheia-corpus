/- Reading edition
Introduces unit-detecting families of points, minimal good primes found with Nat.find, and
bundled admissible chart data, then shows that properties stable under chart morphisms
agree with their value at a base chart.
-/

import P.PureShimura.F.FrobeniusFrameReductionInputs
import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.C.CoherentCongruenceAndChartCloseness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement.N
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness
open normProduct (Place2 GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def Lower2 : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem Lower2.compare_of_coordinate_dependence (h : Lower2 p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : Lower2 p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : Lower2 p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem Lower2.factor_regular (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem Lower2.eq (c : TorsionApproximation p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (eq_zero_of_dvd_all_pow c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.factor_regular r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def rowSchedule {Q} (h : ForAllLargePrimes Q) (s : TaggedSlotIndex) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem nat_find_le_of_exists_le {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : ForAllLargePrimes Q) {s : TaggedSlotIndex} {p : ℕ} [Fact p.Prime] (l : rowSchedule h s < p) : Q p s.H s.μ ⊤ (rowSchedule h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (Witness.coe_add_le_add2 s)

structure HasLocalProductExpansion {D : Datum2} (C : D.ThetaFamilyData) (p : ℕ) [Fact p.Prime] extends TaggedSlotIndex where
  v : Place2 p
  c : Vec2 D.n ℝ
  𝔱 : RationalSubspace D.n
  δ : SquareMatrix D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (normProduct.GlobalChartModel C s K₁ N)
  𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)
  F : normProduct.BaseFamilyAxioms v C s H 𝒜 𝒢 r m c 𝔱
  wittAdditionPullback : r.Coprime p
  exists_iterated_contraction : normProduct.DiagonalFrameData v C r m c 𝔱 δ
  pad : TorsionApproximation p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  hTransfer5 : v.IsThetaFrobCongruent σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : GaussianRayAgreement v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  initialMem : a₀ ∈ 𝒜 3 ∧ a₀.On2 x₀ c E₀
  G₀ : SquareMatrix s.N v.V
  K : KeyAssumptions p H μ ⊤
  norm2 : IsPrimrecBoundedIndex.EtaleChartLiftingStatement
  mor : IsPrimrecBoundedIndex.ChartComparisonStatement
  can : IsPrimrecBoundedIndex.LiftingStatement4
  lt : rowSchedule IsPrimrecBoundedIndex.parameterFiber toTaggedSlotIndex < p ∧ rowSchedule mor toTaggedSlotIndex < p ∧ rowSchedule can toTaggedSlotIndex < p
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : HasLocalProductExpansion C p} {M M' d d' : ℕ} {a : GaussianRayAgreement e.v C e.s M} {b : GaussianRayAgreement e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : SquareMatrix D.n ℚ} {x : a.R →+* e.v.V} {k : SquareMatrix e.s.N e.v.V} {y : Vec2 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : SquareMatrix e.s.N a.R}
variable (e) in
abbrev matrixToComplex : SquareMatrix e.s.N e.v.V →+* SquareMatrix e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem matrixToComplex_injective : Function.Injective (matrixToComplex e) := Matrix.map_injective Subtype.val_injective
theorem nu2 {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem hNormLeR : ¬ IsUnit (p : e.v.V) := nu2.2 e.v.lt
variable (a φ G) in
def selectCoordinateBlock : LocalAlgebraicChart e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem hFlatRep (m : a ∈ e.𝒜 M) : IsPrimrecBoundedIndex.EtaleCoordinates3 p a.t := ⟨⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩, (e.F.dom M a m).1, a.intervalProjection2⟩
theorem paired_common_condition_proof (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.norm2 p _ _ _ Fact.out (hFlatRep m)).1
theorem withinBounds_zero (m : a ∈ e.𝒜 M) : IsPrimrecBoundedIndex.FlatConnectionData p e.H ⊤ (selectCoordinateBlock a φ G) :=
  ⟨⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩, (e.norm2 p _ _ _ Fact.out (hFlatRep m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.hgIntegrable⟩
theorem hsCompat : IsPrimrecBoundedIndex.HasUnitMinor e.H e.μ ⊤ (selectCoordinateBlock a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.hsCompat⟩
theorem selectCoordinateBlock_withinBounds (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : HasIndexFactorization p e.H e.μ ⊤ G)
    (f : ∀ i, isGaugeCompatible e.H (selectCoordinateBlock a φ G) (selectCoordinateBlock a φ G) (a.d i) (.id _) φ G) : (selectCoordinateBlock a φ G).withinBounds p e.H e.μ ⊤ :=
  have o := withinBounds_zero (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, hsCompat, fun i => by simpa [isGaugeCompatible, selectCoordinateBlock, a.dt] using f i, w⟩
theorem isWeightTriangular_iff2 {R : Type} [CommRing R] {G : SquareMatrix e.s.N R} : normProduct.isWeightTriangular G ↔ isWeightTriangular e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem diagonal_prime_pow_eq (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = hCofWeight p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem three_dvd_level (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.level2 M a m; ⟨k, h⟩
theorem model_hom_ext_of_projection (m : a ∈ e.𝒜 M) (h : a.On2 x y E) (h' : a.On2 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((mem_principalCongruence_iff.1
    (((e.exists_iterated_contraction.expTower (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (chartClose_refl (inChart_of_onChart h))).2 γ (roundedWeight_le_scaled (three_dvd_level m) g)
      (u ▸ chartClose_refl (inChart_of_onChart h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem exists_on_translate_of_over (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.On2 x y E) :
    ∃ E', b.On2 (x.comp η) (translateWitt α y) E' ∧ E' * ratMatrixToComplex α = matrixToComplex e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [model_hom_ext_of_projection m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem on_comp_of_over_one (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.On2 x y E) : b.On2 (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := exists_on_translate_of_over m o h
  rw [rat_cast_single_one, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [rational_action_one, w] at u
theorem realSquareMatrix (o : Over a b η g α) : isLatticeAutomorphism e.H ⊤ g.1 ∧ isWeightTriangular e.H e.μ g.1 ∧
    ∀ i, isGaugeCompatible e.H (selectCoordinateBlock a (.id _) 0) (selectCoordinateBlock b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, isWeightTriangular_iff2.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def TranslatedFrameRelation (α : SquareMatrix D.n ℚ) (k : SquareMatrix e.s.N e.v.V) : Prop := ∃ E, a.On2 x (translateWitt α e.c) E ∧ E * ratMatrixToComplex α = matrixToComplex e k * e.E₀
variable (a x k) in
def PolynomialAction : Prop := ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ TranslatedFrameRelation a x α k
theorem conditionAt_iff_of_over (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.On2 x (translateWitt α e.c) E) :
    TranslatedFrameRelation a x α k ↔ TranslatedFrameRelation b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := exists_on_translate_of_over m o h
  rw [← rational_action_mul] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, w, model_hom_ext_of_projection m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [model_hom_ext_of_projection m' t u, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (matrixToComplex e)).exists_left_inv
    have q : z * matrixToComplex e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem PolynomialAction.map (h : PolynomialAction a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : IsBoundedIsogeny D D d β) (o : Over a b η g β) :
    PolynomialAction b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', isogeny_trans u u', (conditionAt_iff_of_over m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def IsMorphismInvariant (P : ∀ {M} (a : GaussianRayAgreement e.v C e.s M), (a.R →+* e.v.V) → SquareMatrix e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → IsBoundedIsogeny D D d α → Over a b η g α → ∀ x k, PolynomialAction a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : GaussianRayAgreement e.v C e.s M), (a.R →+* e.v.V) → SquareMatrix e.s.N e.v.V → Prop}
theorem exists_iff_of_over (i : IsMorphismInvariant e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : IsBoundedIsogeny D D d β) (o : Over a b η g β)
    (u' : IsBoundedIsogeny D D d α) (h : a.On2 x (translateWitt α e.c) E) :
    (∃ k, TranslatedFrameRelation a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, TranslatedFrameRelation b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (conditionAt_iff_of_over m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (conditionAt_iff_of_over m m' o h).2 s, (t _ ((conditionAt_iff_of_over m m' o h).2 s)).trans q⟩
theorem exists_iff_base_of_invariant (i : IsMorphismInvariant e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : IsBoundedIsogeny D D d α) (h : a.On2 x (translateWitt α e.c) E) :
    ∃ k, TranslatedFrameRelation a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, hBMem11, j, s⟩ := e.F.level2 M a m
  have X := (inChart_of_onChart e.initialMem.2).choose_spec.1
  have u1 : IsBoundedIsogeny D D d 1 := admissible_one2 u.1
  have hCoprime := (rational_action_one e.c).symm ▸ e.initialMem.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.exists_lift_over 1 d α e.c b hBMem11 _ _ (Nat.coprime_one_left p) c u X (on_comp_of_over_one m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.exists_lift_over 1 d 1 e.c e.a₀ e.initialMem.1 _ _ (Nat.coprime_one_left p) c u1 X hCoprime
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, hMeet⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← rational_action_one e.c] at o₁ o₂ hMeet
  rw [exists_iff_of_over i m hBMem11 c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← exists_iff_of_over i m₁ hBMem11 c u v₁ u1 o₁, ← mul_one (1 : SquareMatrix D.n ℚ),
    ← exists_iff_of_over i m₃ m₁ c u1 w₁ u1 hMeet, exists_iff_of_over i m₃ m₂ c u1 w₂ u1 hMeet, mul_one (1 : SquareMatrix D.n ℚ), exists_iff_of_over i m₂ e.initialMem.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, hCoprime, by rw [rat_cast_single_one, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem iff_base_of_invariant (i : IsMorphismInvariant e P) (m : a ∈ e.𝒜 M) (h : PolynomialAction a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := exists_iff_base_of_invariant i m c u t
  rwa [matrixToComplex_injective (left_cancel_of_onChart e.initialMem.2 (s.symm.trans (model_hom_ext_of_projection m t t' ▸ s')))]
theorem exists_conditionAt (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : IsBoundedIsogeny D D d α) (h : a.On2 x (translateWitt α e.c) E) : ∃ k, TranslatedFrameRelation a x α k :=
  (exists_iff_base_of_invariant (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem PolynomialAction.isAut_unipotent_real (h : PolynomialAction a x k) (m : a ∈ e.𝒜 M) : isLatticeAutomorphism e.H ⊤ k ∧ isWeightTriangular e.H e.μ k :=
  (iff_base_of_invariant (P := fun _ _ k => isLatticeAutomorphism e.H ⊤ k ∧ isWeightTriangular e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := map_ringHom2 (realSquareMatrix o).1 x
    have f := isWeightTriangular_map (realSquareMatrix o).2.1 x
    refine ⟨fun t => ⟨bounded_mul4 u t.1, isWeightTriangular_mul f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (bounded_det2 u)]
    exact ⟨bounded_mul4 (nonsing_inv u) t.1, isWeightTriangular_mul (inv10 f (bounded_det2 u)) t.2⟩) m h).2 ⟨isLatticeAutomorphism_one, isWeightTriangular_one⟩
theorem mem_scheme_top (h : y ∈ D.X) (c) : y ∈ D.subspaceSlice ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : Lower2 p {x | ∃ k, PolynomialAction a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.level2 M a m
  obtain ⟨b, hBMem11, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b hBMem11).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.contraction2 M c a m ⊤ (.inl rfl) _ y (mem_scheme_top (inChart_of_onChart o).choose_spec.1 _) E 1 1 (fun _ => f)
    (on_comp_of_over_one hBMem11 l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (exists_conditionAt m (e.wittAdditionPullback.pow_left j) u o').imp fun _ s => ⟨_, _, e.wittAdditionPullback.pow_left j, u, s⟩, by simpa using t⟩

end PureShimura2.HeightCountStatement.N
