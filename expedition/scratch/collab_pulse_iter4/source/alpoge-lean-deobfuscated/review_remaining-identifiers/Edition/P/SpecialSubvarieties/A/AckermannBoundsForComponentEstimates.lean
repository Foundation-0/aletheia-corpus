/- Reading edition
Combines monotonicity of arithmetic and geometric bounds with an explicit Ackermann
estimate, theta relations and dimension inputs to derive the stated component bound
result.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.M.MixedShimuraInputPackages
import P.SpecialPoints.E.ExplicitBoundAssembly
import P.MixedShimura.C.CoordinateDependenceAndPolynomialCounts
import P.SpecialSubvarieties.L.LinearCoordinateFamiliesAndScaling

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Approx4
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound flagWeightsSatisfy isBoundedDatum)
open GrowthBounds (ScaleAtLeast65536 E Le le_E)
open GrowthBounds.U (A)
theorem nested_ack_le_ack_14 {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (hF : ∀ R, PureShimuraBounds2.ScaleAtLeast65536 R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((PureShimuraBounds2.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨hXLowerBound, d, t⟩ : ScaleAtLeast65536 x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.hundred_le_lam hXLowerBound)).trans (GrowthBounds.U.ack_le_ack_succ_of_le 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (PureShimuraBounds2.B.iterated_step_bound hXLowerBound (f (f (A.pairSub (k := 0) t))) 8)
  have hAckSumBound : A 6 x 20 (g₀ + g' + 65536) :=
    A.toSubmodule2 hXLowerBound (Le.add (Le.add (Le.pairSub ((Nat.le_of_add_right_le l).trans a0)) (Le.pairSub (l'.trans a0))) Le.discriminant_estimates_le_bound)
  have hIteratedStepBound : A 6 x 38 (E 9 (g₀ + g' + 65536)) := PureShimuraBounds2.B.iterated_step_bound hXLowerBound hAckSumBound 9
  have am : A 6 x 40 M := hM.trans_le (A.toSubmodule2 hXLowerBound (Le.factorial3 (Le.add (Le.pairSub hIteratedStepBound) (Le.pairSub (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.toSubmodule2 hXLowerBound (Le.add (Le.add (Le.pairSub h) (Le.pairSub (a0.mono (by omega)))) (Le.pairSub (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.toSubmodule2 hXLowerBound (Le.add (Le.pairSub a0.mono) (Le.pairSub am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.toSubmodule2 hXLowerBound (Le.add (Le.pairSub (A.pairSub d)) (Le.pairSub a1))).ack_step (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have hSumPairBound : A 6 x 52 _ := (A.toSubmodule2 hXLowerBound (Le.add (Le.add (Le.pairSub a3) (Le.pairSub am.mono)) (Le.pairSub ar.mono))).ack_step (r := 8)
  have hBaseSumBound : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans hAckSumBound.mono
  have hBoundB : A 6 x 42 b := hb.trans (A.toSubmodule2 hXLowerBound (Le.mul (Le.add (Le.mul (Le.pairSub ar) (Le.pairSub ar)) Le.discriminant_estimates_le_bound)
    (Le.pow (Le.pairSub am) (Le.add (Le.pairSub hBaseSumBound) (Le.pairSub hBaseSumBound)))))
  have hLiftedSumBound : A 6 x 58 _ := ad 15 ((A.toSubmodule2 hXLowerBound (Le.add (Le.pairSub hSumPairBound) (Le.add (Le.pairSub hBoundB.mono) (Le.of_nat2 le_rfl)))).ack_step (r := 6))
  exact ((A.toSubmodule2 hXLowerBound (Le.add (Le.pairSub hLiftedSumBound) (Le.pairSub a1.mono))).ack_step (r := 6)).mono
open Matrix PureShimura2 MixedShimura3
variable {n R R' : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {Γ : Subgroup (IntGL n)}
theorem ht {x : Fin n → ℚ} (h : HeightAtMost2 R x) (l : R ≤ R') : HeightAtMost2 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem cut2 {V} (h : CutOutInWeight2 D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight2 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem pow_bound_le_counting_bound {C C' : ℕ → ℕ} (h : HasComponentBounds D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : HasComponentBounds D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨cut2 z.1 (l δ), z.2⟩⟩⟩
theorem small_mono29 (h : Small2 D R) (l : R ≤ R') : Small2 D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem stepIndex (h : Index2 D μ₀ Γ R) (l : R ≤ R') : Index2 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem flagWeightsSatisfy_mono3 {K : Type} [CommRing K] {z : K} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : Datum2} (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => flagWeightsSatisfy_mono3 (h.2.2 j) l⟩
theorem valuationChartCover_mono2 {g : ℕ} {B : MixedDatum g} (h : IsBoundedContext B R) (l : R ≤ R') : IsBoundedContext B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => flagWeightsSatisfy_mono3 (h.2.2.2 x y z) l⟩
theorem isFormula_set_eq {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {e : CoordinateRankEmbedding D μ₀ r B 𝔲} (h : separatedImageBound e R) (l : R ≤ R') : separatedImageBound e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨small_mono29 a l, b.trans l, valuationChartCover_mono2 c l, fun x y => flagWeightsSatisfy_mono3 (d x y) l, fun x y z => flagWeightsSatisfy_mono3 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem isBoundedApproximation_of_isBoundedDatum (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) {D : Datum2} (h : isBoundedDatum D R) (l : R < R') : PureShimuraBounds2.B.IsBoundedApproximation D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (algebraic_height_properties R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : OptimalSubvarietyInputs) (go : ZilberPink3.UniformThetaBoundsAndRelations) (al : MixedShimura2.dimensionFormula 6) {g M : ℕ} (lv : ZilberPink3.logT 6 g M) (r : ℕ) :
    (∃ 𝒯, Siegel2.F.ImportedModel (MixedShimura2.siegelBlockMatrices g r) (MixedShimura2.co M) 𝒯) ∧ Siegel2.F.hasSpecialClosure (MixedShimura2.siegelBlockMatrices g r) (Siegel2.F.coordForm (MixedShimura2.co M)) (MixedShimura2.periodMatrix3.SpecialPointSystem M) := by
  have hGood := (go g M lv).good
  obtain ⟨⟨𝒯, hFinMod⟩, -⟩ := u.b.hDefMatrix g r M _ _ hGood
  obtain ⟨D₀, ε, -, d⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family u.l.hMatrixInput (u.b.hMLeB2 g r M _ _ hGood) hFinMod
  have outSlot : Siegel2.F.hasSpecialClosure _ (Siegel2.F.formsOver D₀.θ Set.univ) _ := (u.G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [MixedShimura2.periodMatrix3.homogeneous_forms_eq_of_reindex ε d] at outSlot
  exact ⟨⟨𝒯, hFinMod⟩, outSlot⟩
theorem component_bounds_of_geometric_inputs (u : OptimalSubvarietyInputs) (go : ZilberPink3.UniformThetaBoundsAndRelations) (al : MixedShimura2.dimensionFormula 6) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) : ThetaFaithfulReduction :=
    fun setup sat finiteIndex bal chooseWitnesses F graphSubgroup hF emb castValOfDvd mp up down n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := lt_growth_self graphSubgroup
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (small_mono29 h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := castValOfDvd n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, hBalancedQ, cs, hBalanceSpec⟩ := bal B.D g m₀ c₀ _ (isBoundedApproximation_of_isBoundedDatum algebraic_height_properties s1.2.2.1.1 (lt _)) s2
  choose! τ ignoreExtra using on g' _ m _ _ c B.D.mem
  replace s1 := isFormula_set_eq s1 ((lt _).le.trans (le_E 8 _))
  have hShiftedLevelBound := (lt (s + 65536)).le.trans ((lt _).le.trans (le_E 8 _))
  generalize hR : GrowthBounds.E 8 (F (F (s + 65536))) = R at s1 hShiftedLevelBound hBalancedQ cs
  obtain ⟨M, hM⟩ : ∃ M, M = (GrowthBounds.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, ZilberPink3.logT k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((GrowthBounds.E_mono_index l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, hLambdaBound, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs ignoreExtra q0 hBalancedQ hBalanceSpec (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, hFinMod⟩, outSlot⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have hShiftedFMono : Monotone fun δ => F (δ + R + M) := fun _ _ l => graphSubgroup.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := setup n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 hFinMod outSlot m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) hShiftedFMono (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (down n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs ignoreExtra q0 hBalancedQ hBalanceSpec (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs ignoreExtra q0 hBalancedQ hBalanceSpec (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := chooseWitnesses _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, PureShimuraBounds2.B.coordForm p.2.1 w, p.2.2⟩⟩
  exact pow_bound_le_counting_bound (finiteIndex n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (hShiftedLevelBound.trans r1)) (small_mono29 s1.1 r1) hLambdaBound (stepIndex h₂ (by omega))
    (fun _ _ l => hShiftedFMono (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (hShiftedFMono l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => nested_ack_le_ack_14 graphSubgroup hF hR.symm s1.2.1 cs.1 hM (ZilberPink3.ProjectiveTransfer.card_coords_le _ _ _)
end ShimuraComponentBounds.Approx4
