/- Reading edition
Develops congruence relations between twisted matrices modulo powers of p, torus
commutation with diagonals and complex embeddings, then combines them into the graded
forms statement.
-/

import P.PureShimura.T.TorsionFibersAndUnitPairings
import P.PureShimura.A.AdelicUnitGroupMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K LatticeModel.X GaloisTorusUnits IsLocalRing
open ChartSaturation (congr_iff_map_mk_eq congrMod_of_eq congrMod_symm congrMod_trans congrMod_mul_left congrMod_mul_right contraction_weightScaling contraction_map intMatrixCast3)
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open FiniteGrowthAlgebra (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
theorem congruence_one_of_pos {n k : ℕ} {A : Type} [CommRing A] {g h : SquareMatrix n A} (hK6 : 0 < k) (c : tailComplementSum p k g h) : tailComplementSum p 1 g h :=
  fun i j => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hK6) (c i j)
theorem swap {N : Type} [Monoid N] {h t s c c' : N} (u : IsUnit (s * c')) (a : h * s * c' = s) (b : s * c = t * s) (d : c * c' = c' * c) :
    h * t = t * h := u.mul_right_cancel (by
  rw [mul_assoc t, ← mul_assoc h, a, mul_assoc, ← mul_assoc t, ← b, mul_assoc, d, ← mul_assoc, ← mul_assoc, a])
theorem eq_of_map_eq4 {g h : MatrixGroup e} (u : netParams e g = netParams e h) : g = h := Matrix.map_injective complexEmbedding_injective u
theorem torus_commutes_diagonal {t} (h : t ∈ T e.H ⊤) (d) : t * netParams e (diagonal d : MatrixGroup e) = netParams e (diagonal d) * t := by
  obtain ⟨_, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T h
  rw [show netParams e (diagonal d) = _ from diagonal_map (map_zero (complexEmbedding3 e)), commute_diagonal]
theorem complexify_map_mul {R : Type} [CommRing R] {x : R →+* e.W} {g : SquareMatrix e.s.N R} {E E' : EnvironmentMatrix e} (h : E' = (g.map (e.ι.comp x)).map e.w.V.subtype * E) :
    E' = netParams e (g.map x) * E := h.trans (congrArg (· * E) (Matrix.ext fun _ _ => rfl))
theorem FactorialHypotheses.inner_frame_apply_eq_matrix_sum (κ : FactorialHypotheses e) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) {F t S α L} {a : LevelStructure2 e L} {ξ y E} {ε : MatrixGroup e} (f : EtaleIdentityChart e F) (ht : t ∈ T e.H ⊤)
    (al : normProduct.IsAdmissibleIsogeny D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.On2 ξ y E) (b : isAutomorphismMatrix e.H.L ε) (u : netParams e ε * E * ratMatrixToComplex α = t * netParams e F) : isFiberwiseGroupValued e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.automorphism_acts_on_chart hkLe3 e (B.mem_localPreimage_iff.1 (B.mem_preimage_of_close κ.monic_relation_bound hAlgebra2 coordStepRel_spec (mem_gen_of_admissible h) (q := ⟨⟨3, Nat.prime_three⟩, κ.monic_relation_bound.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← adelic_map_one]
      exact congruentMod_of_eqv e.local_spec_transfer.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.hPowLe45 (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.inner_frame_apply_eq_matrix_sum _ a ha _ _ E o
  have : netParams e ε * g₁ = t * g₀⁻¹ := mul_right_cancel3 o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (isUnit_det2 (κ.complex_good_structure.mem_lieAut_of_mem_G m₀).1)]
    rfl)
  refine κ.linear_theta_coordinate_comparison (κ.compare_of_coordinate_dependence b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (netParams e ε) (isUnit_det2 (κ.complex_good_structure.mem_lieAut_of_mem_G m₁).1), this]
  exact mul_mem (mul_mem (FiniteGrowthAlgebra.T_le_G ht) (inv_mem7 κ.complex_good_structure m₀)) (inv_mem7 κ.complex_good_structure m₁)

def FieldInequalityAt {X : Prop} {S : EnvironmentProperty} (_ : X = consistentBlockSum S) (e : Environment D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : LevelStructure2 e (3 * M)} {φ : a.R →+* a.R} {U J : LocalChart4 e} {S : RationalSubspace D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : SquareMatrix e.s.N ℂ}
  {y : Vec2 D.n ℝ} {E : EnvironmentMatrix e} {P : MatrixGroup e}
def truncatedSpace (I : inductionData a J φ k) (S : RationalSubspace D.n) (E₀ : EnvironmentMatrix e) : Set (J.S →+* e.W) := {z | z ∈ J.coefficientSpace ∧ ∃ α E ε, normProduct.IsAdmissibleIsogeny D e.r 3 S α ∧
  a.On2 ((e.ι.comp z).comp I.x) (translateWitt α D.y₀) E ∧ netParams e ε * E * ratMatrixToComplex α = E₀ ∧ tailComplementSum p k (I.e.map z) ε}
namespace FactorialHypotheses
variable (κ : FactorialHypotheses e)
include κ
theorem two_pow_mono : p ≠ 2 := by have := κ.monic_relation_bound; omega
theorem exists_decomposition3 (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) (el : liftingProperty) (eps : EtaleDiagonalIdempotent) (auxInput5 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (nb : FieldInequalityAt (rfl : RepSubgroupConjAndIndex = consistentBlockSum _) e) (f : EtaleIdentityChart e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : firstRadius e (t₀ * netParams e F)) (hCoprime18 : M.Coprime p) (ha : a ∈ e.𝒜 _) (ignoreExtra : normProduct.Lift a φ) (rk : normProduct.isAdaptedTripleBlock D.y₀ e.𝔱 S)
    (hy : y ∈ D.subspaceSlice S D.y₀) {x₀} (o : a.On2 (e.ι.comp x₀) y E) (hP : IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x₀ P) (hPBound14 : isWeightTriangular e.H e.μ P) (k : ℕ) :
    ∃ (U J : LocalChart4 e) (I : inductionData a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.coefficientSpace, IsUniversalChartMap I ϖ x ∧ levelPowerOperator a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ truncatedSpace I S (t₀ * netParams e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := exists_rat_point_near κ.output e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, hNbSpec⟩ := nb M hCoprime18 a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.hasFrobenius.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, hUSpec, -, -, un⟩ := (auxInput5 p _ _ U₀ w).2.2.2.2.1 (weightOneMinor e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.hasFrobenius.2 (weightMinor_map y₁ ▸ ChartSaturation.isUnit_uniformization_map w.1 κ.hasFrobenius κ.two_pow_mono (Witness.selectedChart_withinBounds e ha ignoreExtra) (κ.lifted_frame_spec ha κ.hasFrobenius κ.lift13 hP ignoreExtra)
    (isUnit_weightMinor_of_regular (abs_weight_dot_le_one e.toTaggedSlotIndex) κ.hasFrobenius.1 (κ.lifted_frame_weight_condition ha κ.hasFrobenius κ.lift13 hP) hPBound14))
  have pull : ∀ {U V : LocalChart4 e} {x π}, levelPowerOperator a U x → harm U V π → levelPowerOperator a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.comp_j_eq z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.coefficientSpace := (hm.comp_j_eq y₀).symm.trans s₁
  obtain ⟨-, hNSpec, exists_theta_specialSet⟩ := hNbSpec U _ n₁
  obtain ⟨J, I, ϖ, exists_theta_specialSet⟩ := exists_theta_specialSet φ k ignoreExtra (weightMinor_map π₁ ▸ hUSpec :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ hNSpec exists_theta_specialSet ⊢
  have hHmAux := exists_theta_specialSet.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := exists_lift_preserving_divisibility w auxInput5 e3 el exists_theta_specialSet.hm.1 exists_theta_specialSet.hm.2.2.1 (𝒪 := truncatedSpace I S (t₀ * netParams e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, hAlphaSpec, o', hRelation⟩ := hNSpec S (.inr rk) y₀ s₀ y hy E b o (isUnit_of_not_p_dvd w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, hX1Bound, hEps1Bound, hX1Spec⟩ := r.2 M hCoprime18 a ha α _ E' (subsystem_of_usesSteps al) o'
    obtain ⟨z₁, s, rfl⟩ := ChartSaturation.exists_eq_comp_of_coords el eps (κ.output.2 p e.toLoc).2.2.1 w auxInput5 (fun v => ((κ.output.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.hMax2 _ _).2) hAlphaSpec fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := ring_hom_eq_of_embed_comp_eq f1
    obtain ⟨P₁, h₁⟩ := κ.exists_lifted_frame ha κ.hasFrobenius κ.lift13 (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := exists_theta_specialSet.un _ _ z₁ P₁ _ ε₁ κ.hasFrobenius κ.lift13 (κ.lifted_frame_spec ha κ.hasFrobenius κ.lift13 h₁ ignoreExtra) (κ.inner_frame_apply_eq_matrix_sum hAlgebra2 coordStepRel_spec hkLe3 f ht₀ al ha o' f2 hEps1Bound) hX1Bound
      contraction_weightScaling (hX1Spec _ h₁)
    exact κ.auxNode hRelation (v z₂ ⟨(exists_theta_specialSet.hm.1.comp_j_eq z₂).symm.trans s, α, E', ε₁, al, hHmAux ▸ o', hEps1Bound, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, exists_theta_specialSet, hHmAux ▸ pull n₁ exists_theta_specialSet.hm.1, hHmAux ▸ rfl, cl⟩
variable {I : inductionData a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.coefficientSpace)
include sz
theorem diagonal_equalizer_stable {ϖ : U.S →+* J.S} {x} (exists_theta_specialSet : IsUniversalChartMap I ϖ x) (b : IsLiftCompatible p e.H (e.selectCoordinateBlock a φ) e.frobeniusOnValuationRing (z.comp I.x) P) (hCompat35 : Intertwining2 e.frobeniusOnValuationRing P (I.c.G.map z) (I.e.map z))
    {c} (m : c ∈ G e.H ⊤ ⊤) (f : isWeightTriangular e.H e.μ c) (cc : Intertwining2 e.frobeniusOnValuationRing P P c) : ∃ h ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, tailComplementSum p k (h * I.e.map z * c) (I.e.map z) := by
  have u := isUnit_det2 (κ.levelProduct.mem_lieAut_of_mem_G m).1
  rw [exists_theta_specialSet.hm.2.1] at b
  obtain ⟨z₂, ⟨e₅, c₂⟩, -⟩ := exists_theta_specialSet.un _ _ (z.comp ϖ) P _ _ κ.hasFrobenius κ.lift13 b (κ.linear_theta_coordinate_comparison (mul_mem (κ.compare_of_coordinate_dependence (isAutomorphism_map I.fr.1.1 z) (I.fr.1.2 ℂ ((complexEmbedding3 e).comp z)))
    (inv_mem7 κ.levelProduct m))) (isWeightTriangular_mul (isWeightTriangular_map I.fr.2.1 z) (inv10 f u)) (contraction_map z I.ok.2.2) (trans9 (symm13 (mul_nonsing_inv _ u) cc) hCompat35)
  obtain ⟨h, hMapEq49, c₃⟩ := exists_theta_specialSet.tr _ z z₂ κ.hasFrobenius κ.hMax2.isPrime e₅.symm
  rw [show z.comp J.j = _ from sz] at c₃
  exact ⟨h, hMapEq49, congrMod_trans (congrMod_mul_right _ (congrMod_trans (congrMod_symm c₃) c₂)) (congrMod_of_eq (nonsing_inv_mul_cancel_right _ _ u))⟩
theorem ultralimitFiltration (hK6 : 0 < k) (ht₀ : t₀ ∈ T e.H ⊤) (cl : ∀ b, (∀ z ∈ truncatedSpace I S (t₀ * netParams e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b) {t θ} (ht : t ∈ frobeniusFixedTorus e)
    (b2 : netParams e F * ratMatrixToComplex θ = netParams e (t * F)) (hFixes2 : ∀ x ∈ D.subspaceSlice S D.y₀, translateWitt θ x = x) (hCommute18 : ∀ α, normProduct.IsAdmissibleIsogeny D e.r 3 S α → Commute α θ)
    (hy : y ∈ D.subspaceSlice S D.y₀) (o : a.On2 (e.ι.comp (z.comp I.x)) y E) (q : HasLevelCompatibleMatrix a (e.ι.comp (z.comp I.x)) θ) :
    ∃ c, E * ratMatrixToComplex θ = netParams e c * E ∧ tailComplementSum p 1 (I.e.map z * c) (t * I.e.map z) := by
  obtain ⟨ω, Γ, hOmegaSpec, -, q⟩ := q
  have w := exists_rat_point_near κ.output e.toLoc
  have ev : ∀ z ∈ J.coefficientSpace, (I.e * Γ.map I.x - t.map J.j * I.e).map z = I.e.map z * Γ.map (z.comp I.x) - t * I.e.map z := fun z s => by
    rw [Matrix.map_sub _ (map_sub z), Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp,
      ← RingHom.coe_comp, show z.comp J.j = _ from s, RingHom.coe_id, Matrix.map_id]
  have h₂ : tailComplementSum p 1 (I.e.map z * Γ.map (z.comp I.x)) (t * I.e.map z) := fun i j => by
    rw [pow_one, ← ev z sz]
    refine mem_span_singleton.2 (ChartSaturation.prob w.2.2.1.isPrime ((cl (I.x ω * (I.e * Γ.map I.x - t.map J.j * I.e) i j)
      fun z' ⟨s, α, E', ε', al, o', u, c⟩ => ?_).trans (map_mul z _ _).dvd) (κ.auxNode hOmegaSpec))
    rw [map_mul]
    by_cases d : (p : e.W) ∣ z' (I.x ω)
    · exact d.mul_right _
    have h₃ := complexify_map_mul (q (e.ι.comp (z'.comp I.x)) _ _ o' (by
      rw [← rational_action_mul, ← (hCommute18 α al).eq, rational_action_mul, hFixes2 _ ⟨(basepoint_in_local_chart e).elim fun _ c => c.1, (sub_self D.y₀).symm ▸ zero_mem _⟩])
      ((isUnit_of_not_p_dvd w.2.1 w.2.2.1 d).map e.ι))
    have h₄ : ε' * Γ.map (z'.comp I.x) = t * ε' := eq_of_map_eq4 (mul_right_cancel3 o' (mul_right_cancel_of_hom al.1.choose_spec (by
      obtain ⟨_, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T ht.1
      rw [complexify_mul2, complexify_mul2, Matrix.mul_assoc _ _ E', ← h₃, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ratMatrixToComplex _), ← rat_cast_int_matrix_mulVec, ← (hCommute18 α al).eq, rat_cast_int_matrix_mulVec,
        ← Matrix.mul_assoc, u, Matrix.mul_assoc _ _ E', Matrix.mul_assoc _ _ (ratMatrixToComplex α), u, Matrix.mul_assoc, b2, complexify_mul2, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, torus_commutes_diagonal ht₀])))
    have := congruence_one_of_pos hK6 (congrMod_trans (congrMod_mul_right _ c) (congrMod_trans (congrMod_of_eq h₄) (congrMod_mul_left t (congrMod_symm c)))) i j
    rw [pow_one, ← ev z' s] at this
    exact (mem_span_singleton.1 this).mul_left _
  exact ⟨_, complexify_map_mul (q _ _ _ o (hFixes2 y hy) hOmegaSpec), h₂⟩
omit sz in
theorem mul_vec_eq_of_cm_fixed_torsion {h n π : MatrixGroup e} {l j} (hNormSmul : n ∈ G e.H ⊤ ⊤) (hDiagUnit3 : IsUnit (diagonal l)) (fj : RestIndex e.H π j) (hUnitPow4 : IsUnit (l j ^ (2 * (p - 1)) - 1))
    (hCongr7 : tailComplementSum p 1 (h * n * diagonal l) n) : ∃ (x : e.W) (v : Vec2 e.s.N e.W), IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧
      π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j := by
  obtain ⟨b, hb⟩ := ((Pi.isUnit_iff.1 (isUnit_diagonal.1 hDiagUnit3)) j).exists_left_inv
  refine ⟨b, n *ᵥ Pi.single j 1, ?_, ?_, by rw [mulVec_mulVec, (lieCenter (κ.exists_factorial_bound2 (.id _)).2 fj.2.1 hNormSmul).eq, ← mulVec_mulVec, fj.2.2], fun a => ?_⟩
  · have := (((IsUnit.of_mul_eq_one _ hb).pow (2 * (p - 1))).mul hUnitPow4).neg
    rwa [mul_sub, ← mul_pow, hb, one_pow, mul_one, neg_sub] at this
  · obtain ⟨a, -, h⟩ := exists_of_isUnit_sum (s := Finset.univ) (f := fun a => n⁻¹ j a * n a j)
      (((congrFun₂ (nonsing_inv_mul _ (isUnit_det2 (κ.levelProduct.mem_lieAut_of_mem_G hNormSmul).1)) j j).trans (one_apply_eq j)).symm ▸ isUnit_one :)
    exact ⟨a, by simpa using isUnit_of_mul_isUnit_right h⟩
  have := (mem_span_singleton.1 (hCongr7 a j)).mul_left b
  rw [pow_one, Matrix.sub_apply, mul_diagonal, mul_sub, mul_left_comm, hb, mul_one] at this
  rw [mulVec_mulVec]
  simpa using this
end FactorialHypotheses

theorem graded_forms_assembly (k : consistentBlockSum KeyAssumptions) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) (el : liftingProperty) (eps : EtaleDiagonalIdempotent) (auxInput5 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (chart_frobenius_lift_theorem : FrobeniusStructureExistence)
    (nb : RepSubgroupConjAndIndex) (torusElement2 : heightsStatementFromUniform) (twisted_torsion_assembly : DiagonalFrameGaugeLift) (conclusion_of_hypotheses : AdmissibleSetClosure) : AdmissibleEigenvectorWitness := ((consistent_extension k aut).conj2 ((consistent_of_bound chart_frobenius_lift_theorem).conj2 (consistentBlockSum.conj2 nb (consistentBlockSum.conj2 torusElement2 (consistentBlockSum.conj2 twisted_torsion_assembly conclusion_of_hypotheses))))).mono
    fun {D _ p _} e 𝔥 k E₀ hK6 r i wi hwi2 => by
  obtain ⟨κ, ⟨_, chart_frobenius_lift_theorem⟩, nb, torusElement2, twisted_torsion_assembly, conclusion_of_hypotheses⟩ := 𝔥
  replace conclusion_of_hypotheses := (conclusion_of_hypotheses k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, hRkSpec, sr, ⟨j, fj, hUnitPow4⟩, hθ⟩ := torusElement2 F f i wi hwi2
  have w := exists_rat_point_near κ.output e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : SquareMatrix e.s.N (ZMod (p ^ 1)) → SquareMatrix D.n ℚ → Prop := fun x θ => ∃ t ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧ netParams e F * ratMatrixToComplex θ = netParams e (t * F) ∧ tailComplementSum p 1 t (intMatrixCast3 _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.subspaceSlice S D.y₀, translateWitt θ x = x) ∧ ∀ α, normProduct.IsAdmissibleIsogeny D e.r 3 S α → Commute α θ
  choose! ϑ hStepData4 using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, hCoprime18, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.exists_iterated_contraction.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := hStepData4 x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.inner_frame_apply_eq_matrix_sum _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * netParams e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (isUnit_det2 (κ.complex_good_structure.mem_lieAut_of_mem_G m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, hEpsilonAux, hX0Spec, e₃, h⟩ := twisted_torsion_assembly M hCoprime18 a ha θ' y E l ξ _ (mul_mem hg (inv_mem7 κ.complex_good_structure m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, ignoreExtra⟩ := Witness.exists_frobeniusLift e ha
  have ok := Witness.selectedChart_withinBounds e ha ignoreExtra
  obtain ⟨P, hP⟩ := κ.exists_lifted_frame ha κ.hasFrobenius κ.lift13 x₀
  obtain ⟨u, hUMem, hUBound, du⟩ := h P hP
  have hPBound14 := lowerTriangular_of_commutesWithCalc hEpsilonAux.1.1 hX0Spec (isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (ChartSaturation.isWeightLowerTriangular_of_weightZero hUMem)) hUBound
  have hKappaAux := κ.lifted_frame_spec ha κ.hasFrobenius κ.lift13 hP ignoreExtra
  obtain ⟨U, J, I, ϖ, x, z, sz, exists_theta_specialSet, hZSpec, rfl, cl⟩ := κ.exists_decomposition3 hAlgebra2 coordStepRel_spec hkLe3 el eps auxInput5 e3 nb f ht₀ r hCoprime18 ha ignoreExtra rk hy o hP hPBound14 k
  have hCompat35 := ChartSaturation.commutesWithFrobenius_of_uniformization w.1 κ.hasFrobenius κ.two_pow_mono ok I hKappaAux ((((chart_frobenius_lift_theorem _ _ _ ok _ rfl _ J w κ.lift13).2 k I).2 _ _ z P κ.hasFrobenius κ.lift13 hKappaAux).1 hPBound14)
  clear chart_frobenius_lift_theorem nb torusElement2 twisted_torsion_assembly h
  obtain ⟨ω, Γ, hOmegaSpec, hGammaSpec, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := complexify_map_mul (hΓ _ _ _ o sr.2.1 hOmegaSpec)
  replace hGammaSpec := (map_ringHom2 hGammaSpec (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ hGammaSpec
  have e₄ : ε * c' = diagonal l * ε := eq_of_map_eq4 (mul_right_cancel3 o (by
    rw [complexify_mul2, complexify_mul2, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (netParams e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, torus_commutes_diagonal ht₁, Matrix.mul_assoc]))
  have hLeftAux := isUnit_det2 hEpsilonAux.1.1
  have hDiagUnit3 : isAutomorphismMatrix e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) hLeftAux, ← e₄]; exact isAutomorphism_mul (isAutomorphism_mul hEpsilonAux.1 hGammaSpec) (isAutomorphism_inv hEpsilonAux.1)
  have δ := (κ.exists_factorial_bound2 (.id _)).2
  have hKappaSpec := κ.compare_of_coordinate_dependence hEpsilonAux.1 (hEpsilonAux.2 ℂ (complexEmbedding3 e))
  have ge := κ.compare_of_coordinate_dependence (isAutomorphism_map I.fr.1.1 z) (I.fr.1.2 ℂ ((complexEmbedding3 e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ hLeftAux]
  obtain ⟨h, hMapEq49, c₄⟩ := κ.diagonal_equalizer_stable sz exists_theta_specialSet hKappaAux hCompat35 (mul_mem (inv_mem7 κ.levelProduct hKappaSpec) (mul_mem (FiniteGrowthAlgebra.T_le_G (tor δ hDiagUnit3 theta_lift_bound_of_scaled_pairs)) hKappaSpec))
    (isWeightTriangular_mul (inv10 hX0Spec hLeftAux) (isWeightTriangular_mul (diagonal_isWeightLowerTriangular l) hX0Spec)) (trans9 (trans9 hUBound (by
      rw [Intertwining2, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, hCofWeight, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (symm13 (mul_nonsing_inv _ hLeftAux) hUBound))
  refine ⟨h, conclusion_of_hypotheses M hCoprime18 a ha J φ I ignoreExtra hZSpec z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, subsystem_of_usesSteps al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h hMapEq49 sr.1 sr.2.1 o hΓ c₄, π, hRkSpec, fun ν v tensor hVSpec => ?_,
    κ.mul_vec_eq_of_cm_fixed_torsion (mul_mem ge (inv_mem7 κ.levelProduct hKappaSpec)) hDiagUnit3.1 fj hUnitPow4
      (congrMod_trans (congrMod_of_eq (by simp only [mul_assoc, mul_nonsing_inv _ hLeftAux, mul_one])) (congrMod_mul_right ε⁻¹ (congruence_one_of_pos hK6 c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, hThetaRel⟩ := hθ ν v tensor hVSpec
  obtain ⟨n, hn⟩ := ChartSaturation.preserves_pairing_of_additivity (k := 1) (f := s) w.1 κ.hasFrobenius κ.lift13 (abs_weight_dot_le_one e.toTaggedSlotIndex) w.2.2.1.isPrime contraction_weightScaling contraction_weightScaling (let ⟨_, z⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T hs.1; z ▸ diagonal_isWeightLowerTriangular _) (by
    obtain ⟨_, z⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T hs.1
    rw [Intertwining2, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, hThetaRel⟩
  obtain ⟨t, ht, -, b2, hFirstIndexCardLe, hIndexAux, hFixes2, hCommute18⟩ := hStepData4 n ex
  obtain ⟨c, h₁, h₂⟩ := κ.ultralimitFiltration sz hK6 ht₀ cl ht b2 hFixes2 hCommute18 hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ hGammaSpec c₄
  have h₅ : c * c' = c' * c := eq_of_map_eq4 (mul_right_cancel3 o (by
    rw [complexify_mul2, complexify_mul2, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, hIndexAux.eq, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := congr_iff_map_mk_eq.1 (congrMod_trans (congrMod_symm a3) (congrMod_trans hn (congrMod_symm hFirstIndexCardLe)))
  have h₇ := congr_iff_map_mk_eq.1 (congruence_one_of_pos hK6 c₄)
  replace h₂ := congr_iff_map_mk_eq.1 h₂
  rw [congr_iff_map_mk_eq, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.levelProduct.mem_lieAut_of_mem_G ge).1.map _).mul (hGammaSpec.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul])

end PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
