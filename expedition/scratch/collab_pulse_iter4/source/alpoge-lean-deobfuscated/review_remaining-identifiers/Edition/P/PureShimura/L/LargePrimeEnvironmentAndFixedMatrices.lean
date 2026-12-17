/- Reading edition
Packages large-prime hypotheses for an environment and proves closure of Frobenius-fixed
matrices under products and inverses, with membership characterizations for saturated
point sets.
-/

import P.PureShimura.S.SaturationAndCongruencesModPPowers
import P.PureShimura.C.ChevalleyGroupBruhatDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 IsLocalRing
open Ideal (mem_span_singleton)
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)

theorem finiteGrowth_of_padicRing : ForAllLargePrimes fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], TorsionApproximation p A → FiniteGrowthAlgebra.TaggedIndex H A := fun _ _ H s =>
  ⟨(killingMatrix2 H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.hRelation3 le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (isUnit_of_p_dvd_sub_unit P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : SquareMatrix n W}
theorem mul_mem_fixedMatrices (h : g ∈ frobeniusFixedGroup H μ σ) (h' : g' ∈ frobeniusFixedGroup H μ σ) : g * g' ∈ frobeniusFixedGroup H μ σ := ⟨mul_mem h.1 h'.1, by rw [Matrix.map_mul, h.2, h'.2]⟩
theorem mul21 (h : isFiberwiseGroupValued H g) (h' : isFiberwiseGroupValued H g') : isFiberwiseGroupValued H (g * g') :=
  ⟨(bounded_mul4 (diagEntryForm h.1) (diagEntryForm h'.1)).1, fun F _ f => by rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem map15 (h : isFiberwiseGroupValued H g) (z : W →+* A) : isFiberwiseGroupValued H (g.map z) := ⟨(map_ringHom2 (diagEntryForm h.1) z).1, fun F _ f => h.2 F (f.comp z)⟩
variable (γ : FiniteGrowthAlgebra.TaggedIndex H W) (h : g ∈ frobeniusFixedGroup H μ σ)
include γ h
theorem isLatticeAutomorphism_weightZero : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g := ⟨γ.mem_lieAut_of_mem_G h.1, fun i j => not_imp_comm.1 ((γ.G_le_heightSubmodule h.1).2 i j)⟩
theorem inv_mem_fixedMatrices : g⁻¹ ∈ frobeniusFixedGroup H μ σ := let ⟨_, a, e, _⟩ := γ.G_le_units h.1
  ⟨inv_eq_right_inv e ▸ a, by rw [inv_map (bounded_det2 (isLatticeAutomorphism_weightZero γ h)), h.2]⟩
theorem integralGroupPoint_of_fixed : isFiberwiseGroupValued H g := ⟨γ.mem_lieAut_of_mem_G h.1, fun _ _ f => FiniteGrowthAlgebra.map_mem_group f γ.two (FiniteGrowthAlgebra.G_mono le_top h.1)⟩
end

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D 𝒞 p)
def FieldInequalityAt {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (_ : forAllLargePrimeData Q) : Prop := ∃ c, Q e c
structure PointCountHypotheses : Prop where
  output : boundedFiberWitnesses
  auxInput5 : ThetaTruncationEstimates
  hPt : ChartSectionDensityFacts
  el : liftingProperty
  eps : EtaleDiagonalIdempotent
  frobeniusLift_package_of_inputs : frobeniusLiftsExist
  chart_frobenius_lift_theorem : FrobeniusStructureExistence
  nb : RepSubgroupConjAndIndex
  span : ModPSpanWitness
structure BoundedHypotheses (𝔥 : PointCountHypotheses) : Prop where
  h3 : 3 < p
  hRelation3 : FiniteGrowthAlgebra.TaggedIndex e.H e.W
  fb : FieldInequalityAt e (toE (toP PureShimura2.IsPrimrecBoundedIndex.parameterFiber))
  frobeniusLift_package_of_inputs : FieldInequalityAt e 𝔥.frobeniusLift_package_of_inputs
  chart_frobenius_lift_theorem : FieldInequalityAt e (toE (toP 𝔥.chart_frobenius_lift_theorem))
  nb : FieldInequalityAt e 𝔥.nb
  span : FieldInequalityAt e 𝔥.span
theorem codeBit_closed (𝔥 : PointCountHypotheses) : forAllLargePrimeData fun e _ => BoundedHypotheses e 𝔥 :=
  forAllLargePrime_bind (toE (toP finiteGrowth_of_padicRing)) <| forAllLargePrime_bind (toE (toP PureShimura2.IsPrimrecBoundedIndex.parameterFiber)) <| forAllLargePrime_bind 𝔥.frobeniusLift_package_of_inputs <| forAllLargePrime_bind (toE (toP 𝔥.chart_frobenius_lift_theorem)) <| forAllLargePrime_bind 𝔥.nb <| forAllLargePrime_bind 𝔥.span <|
    of_forall_large_prime fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.output.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩
structure LocalLiftData (k : ℕ) where
  M : ℕ
  hCoprime20 : M.Coprime p
  a : LevelStructure2 e (3 * M)
  ha : a ∈ e.𝒜 (3 * M)
  U : LocalChart4 e
  φ : a.R →+* a.R
  I : inductionData a U φ k
  ignoreExtra : normProduct.Lift a φ
  nb : levelPowerOperator a U I.x
variable {e} {k : ℕ} {J J' : LocalLiftData e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {E E' E₀ : EnvironmentMatrix e}
  {g g' c h s : MatrixGroup e} {𝔥 : PointCountHypotheses}
abbrev LocalLiftData.On2 (J : LocalLiftData e k) (z : J.U.S →+* e.W) := J.a.On2 ((e.ι.comp z).comp J.I.x)
theorem LocalLiftData.modular_uniform_below_budget (J : LocalLiftData e k) (z : J.U.S →+* e.W) : IsUnit (J.I.e.map z).det := isUnit_det2 (map15 J.I.fr.1 z).1.1
theorem eq_of_map_eq3 (u : netParams e g = netParams e g') : g = g' := Matrix.map_injective (Subtype.val_injective.comp (iota_injective2 e.toLoc)) u
theorem map_one5 : netParams e (1 : MatrixGroup e) = 1 := map_one (e.w.V.subtype.comp e.ι).mapMatrix
theorem mul42 : SubmoduleModel D p α → SubmoduleModel D p β → SubmoduleModel D p (α * β) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul_left c, isogeny_trans b d⟩
theorem admissible_inv2 : SubmoduleModel D p α → SubmoduleModel D p α⁻¹ := fun ⟨_, a, b⟩ => ⟨_, a, admissible_inv b⟩
theorem of_height_one (h : IsBoundedIsogeny D D 1 α) : SubmoduleModel D p α := ⟨1, Nat.coprime_one_left p, h⟩
theorem mem_saturation_iff2 : z ∈ SampleDomain J.I E₀ ↔ z ∈ J.U.coefficientSpace ∧ approxClosure J.U (matchingSectionSet J.I E₀ 1) z :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left ⟨fun h z _ o => h z o, fun h z o => h z o.1 o⟩)
theorem mem_diagonalEqualizer_iff : g ∈ diagonalEqualizer e k E₀ ↔ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing ∧ ∀ J : LocalLiftData e k, ∀ z ∈ matchingSectionSet J.I E₀ g, approxClosure J.U (matchingSectionSet J.I E₀ 1) z :=
  and_congr_right' ⟨fun h J _ o => (mem_saturation_iff2.1 (h _ J.hCoprime20 _ J.ha _ _ J.I J.ignoreExtra J.nb o)).2, fun h M c a m U φ I l n z o =>
    (mem_saturation_iff2 (J := ⟨M, c, a, m, U, φ, I, l, n⟩)).2 ⟨o.1, h ⟨M, c, a, m, U, φ, I, l, n⟩ z o⟩⟩

namespace BoundedHypotheses
variable (κ : BoundedHypotheses e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem hasThetaTransport : IsPadicHenselRing p e.W := exists_rat_point_near 𝔥.output e.toLoc
theorem ignoreExtra : Lift p e.frobeniusOnValuationRing := (𝔥.output.2 p e.toLoc).2.2.2.1
theorem two_pow_mono : p ≠ 2 := by have := κ.h3; omega
theorem bounded_descent_of_flatness (J : LocalLiftData e k) : (e.selectCoordinateBlock J.a J.φ).withinBounds p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.frobeniusLift_package_of_inputs; ((h _ _ J.ha).2 _ J.ignoreExtra).1
variable (P : TorsionApproximation p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : LocalAlgebraicChart e.s.N e.s.m R} (o : a.withinBounds p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, IsLiftCompatible p e.H a φ x G) ∧ ∀ G, IsLiftCompatible p e.H a φ x G → HasIndexFactorization p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : SquareMatrix e.s.N A} (b : IsLiftCompatible p e.H (e.selectCoordinateBlock J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : isWeightTriangular e.H e.μ ε)
  (t : IteratedContraction p e.H e.μ k G') (o : Intertwining2 φ G G' ε)
include b u f t o
theorem stabilizer_proj_eq_of_cond_indep : Intertwining2 φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.chart_frobenius_lift_theorem
  commutesWithFrobenius_of_uniformization κ.hasThetaTransport.1 P κ.two_pow_mono (κ.bounded_descent_of_flatness J) J.I b ((((h _ _ _ (κ.bounded_descent_of_flatness J) _ rfl _ J.U κ.hasThetaTransport κ.ignoreExtra).2 k J.I).2 A φ v G P l b).1 (lowerTriangular_of_commutesWithCalc u f (isWeightLowerTriangular_of_contraction t) o))
theorem hFlatRep (q : (pIdeal p A).IsPrime) : ∃ x : SquareMatrix _ (ZMod (p ^ k)), tailComplementSum p k (J.I.e.map v) (intMatrixCast3 A x * ε) :=
  (preserves_pairing_of_additivity κ.hasThetaTransport.1 P l (abs_weight_dot_le_one2 e.toTaggedSlotIndex) q t (contraction_map v J.I.ok.2.2) (isWeightTriangular_mul (isWeightTriangular_map J.I.fr.2.1 v) (inv10 f (isUnit_det2 u)))
    (trans9 (symm13 u o) (κ.stabilizer_proj_eq_of_cond_indep P l b u f t o))).imp fun _ h =>
      congrMod_trans (congrMod_of_eq (nonsing_inv_mul_cancel_right _ _ (isUnit_det2 u)).symm) (congrMod_mul_right ε h)
omit P l b u f t o

theorem trans (s : z ∈ J.U.coefficientSpace) (s' : z' ∈ J'.U.coefficientSpace) (hβ : SubmoduleModel D p β) (on : J.On2 z y E) (hOnTarget : J'.On2 z' (translateWitt β y) E')
    (hc : E' * ratMatrixToComplex β = netParams e c * E) (hh : tailComplementSum p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : tailComplementSum p k (h * g) g')
    (L : SameWeightHeightLe J.U (matchingSectionSet J.I E₀ g) z) : SameWeightHeightLe J'.U (matchingSectionSet J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, hFirstSpec⟩ := κ.frobeniusLift_package_of_inputs
  obtain ⟨_, cn⟩ := κ.chart_frobenius_lift_theorem
  obtain ⟨M, hCoprime20, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, hRho, hJetsCompat, t1, t2, hFirstTranslation, hSecondTranslation, rfl, rfl, hOrthOn⟩ :=
    (sp _ J.hCoprime20 _ J.ha _ J'.hCoprime20 _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on hOnTarget 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.On2 (v.comp x) y E := fun v j => b.ex _ _ _ _ hOrthOn fun r d => by
    obtain ⟨t, u⟩ := ((n M hCoprime20 b hb).1 r d).2 T.S T.j x T.pad hRho
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M hCoprime20 b hb _ J.hCoprime20 _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (of_height_one absoluteHeight_self) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨hSecondInput, -⟩, f2, -, c2, -⟩ := (sp M hCoprime20 b hb _ J'.hCoprime20 _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, hIndexCondition, hIndexSpec, -⟩ := ((cn _ _ _ (κ.bounded_descent_of_flatness J) _ rfl _ J.U κ.hasThetaTransport κ.ignoreExtra).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have ignoreExtra := I.ok.1.pad.2
  obtain ⟨⟨ψ, hPsi⟩, ok⟩ := hFirstSpec _ b hb
  obtain ⟨G₁, hFirstMatrixSpec⟩ := (κ.ex T.pad ignoreExtra (ok ψ hPsi).1 x).1
  obtain ⟨G₂, hSecondMatrixSpec⟩ := (κ.ex T.pad ignoreExtra (κ.bounded_descent_of_flatness J') (ρ.comp J'.I.x)).1
  replace c1 : Intertwining2 I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad ignoreExtra ⟨ψ, hPsi, hFirstMatrixSpec⟩ ⟨_, J.ignoreExtra, by
    rw [hIndexCondition, ← hFirstTranslation] at fb; exact fb⟩
  replace c2 : Intertwining2 I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad ignoreExtra ⟨ψ, hPsi, hFirstMatrixSpec⟩ ⟨_, J'.ignoreExtra, by
    rw [← hSecondTranslation] at hSecondMatrixSpec; exact hSecondMatrixSpec⟩
  replace hSecondInput : IsUnit (g₂.1.map x) := hSecondInput
  obtain ⟨m, hm⟩ := κ.hFlatRep T.pad ignoreExtra hSecondMatrixSpec ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 hSecondInput))
    (isWeightTriangular_mul (isWeightTriangular_mul I.fr.2.1 f1) (inv10 f2 (isUnit_det2 hSecondInput))) I.ok.2.2 (trans9 (symm13 hSecondInput c2) (trans9 c1 c0)) hRho
  have hInvMulCancel := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (isUnit_det2 hSecondInput)
  rw [mul_assoc I.e, hIndexSpec] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm hInvMulCancel
  have ev : ∀ v : T.S →+* e.W, tailComplementSum p k (J'.I.e.map (v.comp ρ)) (intMatrixCast3 _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := map22 v hm
    rwa [Matrix.map_mul, Matrix.map_mul, castMatrix_map] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.On2 ((e.ι.comp v).comp x) y E → ∃ F F', J.On2 (v.comp π) y F ∧ J'.On2 (v.comp ρ) (translateWitt β y) F' ∧
      netParams e (q.map v) * (F' * ratMatrixToComplex β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := exists_frame_over_translation κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, hFactorSpec⟩ := exists_frame_over_translation κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, hFirstTranslation, rational_action_one] at a1
    rw [RingHom.comp_assoc, hSecondTranslation] at a3
    rw [rat_cast_single_one, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, hFactorSpec, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((complexify_mul2 _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, hInvMulCancel]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ hOrthOn
  rw [onChart_matrix_unique κ.h3 (Dvd.intro _ rfl) a1 on, onChart_matrix_unique κ.h3 (Dvd.intro _ rfl) a2 hOnTarget, hc, ← Matrix.mul_assoc, ← complexify_mul2] at a3
  have m1 : tailComplementSum p k (intMatrixCast3 _ m) h := by
    have := congrMod_mul_right (J.I.e.map (w.comp π))⁻¹ (congrMod_trans (congrMod_symm (congrMod_mul_right c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, eq_of_map_eq3 (left_cancel_of_onChart on (a3.trans (by rw [map_one5, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.modular_uniform_below_budget _), mul_nonsing_inv_cancel_right _ _ (J.modular_uniform_below_budget _)] at this
  refine push κ.hasThetaTransport 𝔥.auxInput5 𝔥.hPt (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨hJetsCompat, fun _ => rfl⟩ hRho ?_ (pull κ.hasThetaTransport 𝔥.auxInput5 𝔥.hPt hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, hSwap2, e₂, c₂⟩
  obtain ⟨y₂, E₃, hLiftSpec⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ hLiftSpec
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ hSwap2).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp hJetsCompat).trans s, β * (castMap2 γ * β₀), F', ε * q.map v, mul42 hβ (mul42 (of_height_one (height_of_mem_congruence hγ)) b₀), by
    rwa [rational_action_mul, rational_action_mul, mulVec_castInt_eq], ?_, congrMod_trans (ev v) (congrMod_trans (congrMod_mul_right _ m1) (congrMod_trans (congrMod_mul_left h (congrMod_mul_right _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← complexCast_castInt, complexify_mul2, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact congrMod_mul_right _ hg
end BoundedHypotheses

end PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
