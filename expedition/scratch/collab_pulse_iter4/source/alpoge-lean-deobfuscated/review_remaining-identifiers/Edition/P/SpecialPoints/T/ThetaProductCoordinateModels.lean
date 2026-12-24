/- Reading edition
Bounds coordinate ratios and scaled monomial images, then combines theta product formulas
and rescaling estimates to construct coordinate models for families of maps.
-/

import P.PureShimura.W.WeightedLiftModelConstruction
import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.M.ModelProjectionFromScaledCover
import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.M.ThetaProductModels
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimuraBounds2.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [FiniteCoords ℂ α] [FiniteCoords ℂ β]
theorem isAlgebraicOverCoords_mono {a : α} {b : β} (h : firstRadius ℂ R a b) (l : R ≤ R') : firstRadius ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem reindexRat {f g : α → ℂ} (h : ArithmeticCompatibleForms ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : ArithmeticCompatibleForms ℂ R fun p : α × ℂ => p.2) (a : α) :
    firstRadius ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact dependent_of_nontrivial_root h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact dependent_of_nontrivial_root h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem bounded_coordinate_ratios (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    firstRadius ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, firstRadius ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) N 0 := ⟨l⟩
  exact ⟨reindexRat (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (bracket2 (hFrame7 b) 30) (double_ack_level_le_ack_six b 30)) (P.mono (bracket2 (hFrame7 b) 30) (double_ack_level_le_ack_six b 30)) x,
    fun v => reindexRat (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (bracket2 (hFrame7 b) 30) (double_ack_level_le_ack_six b 30))
      (P.mono (bracket2 (hFrame7 b) 30) (double_ack_level_le_ack_six b 30)) (x, v)⟩
theorem hVertical (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : coeffBound2 R S) :
    coeffBound2 (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : levelPowerOperator (hFrame7 b) N 0 := ⟨l⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) h).comp
  exact predicate_bound_ack_six b
theorem exists_nonzero_smul_subFamily {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (no : PrimeAvoidanceFiniteness F) (de : existsWeightZeroQuotient F) (un : BoundedCommonDenominator F) (mem_roots_map_of_eval_eq_zero : AlgRelTransitivity F) {T : AuxiliaryBounds} (m : T.termModel) (h : FrobeniusNorm m R) :
    ∃ c : AlgNumbers, c ≠ 0 ∧ ∀ I, SubFamily m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.selectCoordinateBlock h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := Setup6.ad (j := 0) b h2 (Setup6.constantLift (a := 1) b (by decide))
  have n := (Setup6.ad b (Setup6.segmentProfile b (Setup6.standardProductBasis h3) n') (Setup6.constantLift (a := 1) b (by decide))).trans g.iter_le_of_le_nine
  replace n' := (Setup6.scale2 b (Setup6.standardProductBasis h1) n').trans g.iter_le_of_le_nine
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.mem_const_range_iff _).2 ⟨1, _, _, m.hOneLeZ2 (I a.succ), m.hOneLeZ2 (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := bounded_coordinate_ratios (N := T.k * (T.n + 1)) (le_trans b c.2.1 : ScaleAtLeast65536 (F R)) (h1.trans c.2.1) (by omega) (hCrossIntegral m ξ)
  have a := g.iter_le_of_le_nine (R := F R) (j := 1)
  have r : ∀ I a, firstRadius ℂ (F (F R)) (hCrossIntegral m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact isAlgebraicOverCoords_mono (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.hJMem5 I, ModPFrobenius.P.homogeneous_degree_of_index I, fun I' => ?_⟩) fun x => (m.theta_tangent_eq_zero_of_proportional x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact mem_roots_map_of_eval_eq_zero _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (isAlgebraicOverCoords_mono ((q _ _).2 _) (by omega))
theorem hasLocalProductExpansion {D : Datum2} {M k r : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} (h : scaleFactor5.ExpansionTermIndex M k θ) : HasLocalProductExpansion.LaurentPoly D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, hModelSpec, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨hModelSpec, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (PrimeFiltrationFamily.arithmetic_action_mem_domain (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (DerivationTools.aeval_mul_const_of_homogeneous p _ _)
theorem symplecticGrowth_refl (D : Datum2) : SymplecticGrowth D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.partner 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [realMatrix, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end PureShimuraBounds2.M.ThetaProductModels
namespace PureShimura2.FrobeniusNorm.G
open Matrix Complex MvPolynomial PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.MatrixGroup
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey)
open PureShimuraBounds2 (isBoundedDatum ExplicitInequalities2 hxPolar)
open PureShimuraBounds2.M (Support2 SubFamily hCrossIntegral mem_boundedField)
open W (CompatibleData)
variable {D D' : Datum2} {c : ThetaCoordinateChange D} {Y : PointCountHypotheses} {integralInput2 : analyticDivisionProperty} {T : AuxiliaryBounds} (K : (chartData2 c Y integralInput2).shareChannel T) {F : ℕ → ℕ}
theorem exists_theta_product_model (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (sc : ∀ R (m : T.termModel), PureShimuraBounds2.M.FrobeniusNorm m R → ∃ c : MatrixGroup.AlgNumbers, c ≠ 0 ∧ ∀ I, SubFamily m (F^[5] R) (c • m.J I))
    (k2 : W.HasDescentConstruction K.pt K.g) (J₁ n) {α β j} (h : scaledDerivative D D' α β) (J : truncated α j) (C : D'.ThetaFamilyData) {M w e R : ℕ} (s1 : isBoundedDatum D R) (s2 : isBoundedDatum D' R)
    (lv : PureShimuraBounds2.logT M R) (nm : PureShimuraBounds2.IsPlaneNorm C M (F R)) (dot_mulVec_comm : PureShimuraBounds2.coeffBound2 (F R) (PureShimuraBounds2.scaledThetaPairs D'.X (C.θ M) fun y => C.θ M (realMatrix (1 : SquareMatrix D'.n ℚ) *ᵥ y + 0)))
    (wt : HasLocalProductExpansion.LaurentPoly D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, Support2 (hxPolar F R) (optionIdx K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((optionIdx K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (translateWitt α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := model_bound_of_growth_and_coordinates c Y integralInput2 h J C p d wt
  have relativeMass : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have hPointwiseEstimate := fun m ε s' (f : CompatibleData K.pt K.g (h.logT M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', CompatibleData K.pt K.g (h.logT M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (translateWitt α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.hOneLeZ2 i _ _).trans ((congrArg _ (hPointwiseEstimate m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.selectCoordinateBlock s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have hAdBound := (PureShimuraBounds2.Setup6.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (PureShimuraBounds2.Setup6.constantLift (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.iter_le_of_le_nine
  have hTDimLeR : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', CompatibleData K.pt K.g (h.logT M) θ (C.𝒯 M) (e := e) m ε s' → PureShimuraBounds2.M.FrobeniusNorm m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have hDegree := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (relativeMass y)) f.ev.1
    rw [Fintype.card_fin] at hDegree
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (PureShimuraBounds2.coeffBound2 _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (PureShimuraBounds2.K.P.predicate_bound_mono (PureShimuraBounds2.M.ThetaProductModels.hVertical (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (PureShimuraBounds2.K.P.predicate_bound_mono dot_mulVec_comm (by omega))) g.iter_le_of_le_nine)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, hPointCondition, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := exists_preimage_translate h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) hPointCondition)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.realMatrix_one, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, hFunctionSpec, E, e2, hPhiExists⟩ := k2 _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have hNineIteratesLe : F^[5] (F (F (F (F R)))) ≤ hxPolar F R := g.hMax2 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → ∃ Φ, T.IsFrobeniusMatrix σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.level2 N, α * (optionIdx K J₁ n).mat g = queryKey γ.1 * α → g ∈ A) →
        ∀ x x' v, C.GaloisCompatibleData σ (translateWitt α ((optionIdx K J₁ n).pr x)) (translateWitt α ((optionIdx K J₁ n).pr x')) v → sameValueAt (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.SingleStepContraction σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, hPhiSpec⟩ := hPhiExists σ _ _ a' (positivePowerValues_transport c Y integralInput2 h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := proportional_mul_const ((C.ex M σ p d a).2 _ _ v t (LinearGroup.sameValueAt_trans t' r)).2.2 ((map_ne_zero σ).2 (relativeMass y)) (relativeMass y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := hPhiSpec N A t (fun γ m => (h.mem_hom_iff_intertwines.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, hOneLeZ2, hScaledIntegral⟩ := heightSubmodule.P.exists_scalar_mul_integral_poly ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨PureShimuraBounds2.M.isBoundedDatum_mono2 s1, PureShimuraBounds2.M.isBoundedDatum_mono2 s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (hFunctionSpec I).up hNineIteratesLe⟩, h.height_properties_of_number_field_eq⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.level2 _)).trans h.mem_hom_iff_intertwines, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.ratIndicator⟩, ζ, (hOneLeZ2.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (heightSubmodule.P.galois_fix_level_three_root (hScaledIntegral _ (.inl rfl)) a) fun b t => heightSubmodule.P.galois_fix_level_three_root (hScaledIntegral _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (mem_boundedField nm.ζ)) fun b t => a _ (mem_boundedField (PureShimuraBounds2.K.P.height_bound_map (algebraMap MatrixGroup.AlgNumbers ℂ) (e2 b t)) hNineIteratesLe)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (toDomainPoint_of_mem q)).trans (hPointwiseEstimate m ε s' f ⟨y, q⟩ i)⟩
theorem theta_model_conclusions_of_estimates (Y : PointCountHypotheses) (integralInput2 : analyticDivisionProperty) (eq_one_of_pow_eq_one_of_reduction : ComponentBoundsAssembly) {S : Scheme2} (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (no : PureShimuraBounds2.M.PrimeAvoidanceFiniteness F) (de : PureShimuraBounds2.M.existsWeightZeroQuotient F)
    (un : PureShimuraBounds2.M.BoundedCommonDenominator F) (mem_roots_map_of_eval_eq_zero : PureShimuraBounds2.M.AlgRelTransitivity F) : PureShimuraBounds2.M.ExistsJointDomainModels (hxPolar F) S ∧ PureShimuraBounds2.M.ExistsThetaCoordModel (hxPolar F) S := by
  have sc := fun (T : AuxiliaryBounds) R (m : T.termModel) => PureShimuraBounds2.M.ThetaProductModels.exists_nonzero_smul_subFamily (R := R) g no de un mem_roots_map_of_eval_eq_zero m
  have dot_mulVec_comm := fun D M R (s : isBoundedDatum D R) (l : PureShimuraBounds2.logT M R) => nm.inducedMap D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ PureShimuraBounds2.M.int_of_abs_le_one s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ PureShimuraBounds2.M.int_of_abs_le_one s.1 zero_le_one])
    (fun _ => show PureShimuraBounds2.flagWeightsSatisfy R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ PureShimuraBounds2.M.int_of_abs_le_one s.1 zero_le_one) (PureShimuraBounds2.M.ThetaProductModels.symplecticGrowth_refl D)
  have hExistsNormalizedIndex : ∀ {D D' : Datum2} {α β}, scaledDerivative D D' α β → ∃ j, truncated α j ∧ (D = D' → α ≍ (1 : SquareMatrix D.n ℚ) → j = 1) := fun h =>
    h.height_properties_of_number_field_eq.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := eq_one_of_pow_eq_one_of_reduction _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : Datum2, truncated (D := D) (D' := D) 1 1 := fun D => (hExistsNormalizedIndex isInversePair_id).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : Datum2} {α β j}, scaledDerivative D D' α β → truncated α j → ∀ (C : D'.ThetaFamilyData) {M w}, 0 < M → 3 ∣ M → HasLocalProductExpansion.LaurentPoly D' M (C.θ M) w → ∀ e,
      ∃ (c : ThetaCoordinateChange D) (T : AuxiliaryBounds), c.N = complexDimension2 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (chartData2 c Y integralInput2).shareChannel T, W.HasDescentConstruction K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.height_bound_of_offdiag D) (Y.height_bound_of_offdiag D')
    obtain ⟨_, θ, -, -, m⟩ := model_bound_of_growth_and_coordinates c Y integralInput2 h J C p d wt
    obtain ⟨T, k⟩ := W.exists_model_with_galois_descent (chartData2 c Y integralInput2) _ ⟨⟨_, w, _, e, θ, m.toExpansionTermIndex, rfl⟩, exists_level_comparison c Y integralInput2 h J C⟩
    have := (Y.map_arithmeticAction2 D D' α ⊤ _ h.first_joint_of_inputs EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.left_combined_of_linear_input).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.hFinMod ⊤ D.y₀ = complexDimension2 D.L D.y₀ by rw [Datum2.hFinMod, show project2 (⊤ : RationalSubspace D.n) = ⊤ from top_unique fun _ _ => L.mem_realSpan_top, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ base_point_mem_domain)).1.trans this), k⟩
  refine ⟨fun D R l D' α M relativeMass lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, scaledDerivative D (D' i) (α i) β)
    choose j J _ using fun i => hExistsNormalizedIndex (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => PureShimuraBounds2.M.ThetaProductModels.hasLocalProductExpansion (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, k2⟩ := key (v ⟨0, relativeMass⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, relativeMass⟩)
    have ch := g.selectCoordinateBlock s.1
    exact ⟨T, optionIdx K (J₁ D) n, fun i => (exists_theta_product_model K g (sc T) k2 _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (dot_mulVec_comm _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := PureShimuraBounds2.M.ThetaProductModels.hasLocalProductExpansion wt
  obtain ⟨c, T, n, k, K, k2⟩ := key isInversePair_id (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := exists_theta_product_model K g (sc T) k2 (J₁ D) n isInversePair_id (J₁ D) _ s s l (nm.nm D M R s l) (dot_mulVec_comm D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.le_apply_self _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [rational_action_one, mul_comm])).trans (mul_right_comm t _ t'))⟩
end PureShimura2.FrobeniusNorm.G
