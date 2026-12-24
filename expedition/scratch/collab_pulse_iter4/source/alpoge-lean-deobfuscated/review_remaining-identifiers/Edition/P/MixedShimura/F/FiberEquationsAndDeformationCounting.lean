/- Reading edition
Describes theta-coordinate fibers inside the period domain by homogeneous polynomial
equations, including after arithmetic translation. It then bounds how many pairwise
non-proportional fiber points can fail to deform along a nonconstant analytic disc.
-/

import P.MixedShimura.R.RankEquationsForProjectedSpans
import P.MixedShimura.H.HomogeneousIdealAndTranslateLemmas
import P.MixedShimura.T.ThetaTransportAndModelSpecAssembly
import P.MixedShimura.P.PolynomialDegreeAndAlgebraicDescriptions
import P.MixedShimura.L.LevelCosetsAndCoordinatePullbacks

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SymmetricOrbitExtensions
open Matrix Complex Siegel2 Filter Topology Metric MvPolynomial MixedShimura2.N
open ZilberPink3 (JordanSl2Decomposition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev derivCoeffs3 (n : ℕ) := (SymplecticIndex n × SymplecticIndex n) × SymplecticIndex n × SymplecticIndex n
def box (n Y : ℕ) : Finset (derivCoeffs3 n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def hermitianDomain2 (H : derivCoeffs3 (g + r) → ℤ) : Set (CoordinateFamily (g + r)) := {T ∈ siegelBlockMatrices g r | inducedMap T ∈ chartData2 fun x => (H x : ℂ)}
def HasSmallLieGenerators (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, JordanSl2Decomposition T → IsAdmissibleExtension 𝔥 T → SizeAtMost2 𝔥 N →
  ∃ h : SymplecticIndex (g + r) × SymplecticIndex (g + r) → MatrixFamily (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    degreeBlock 𝔥 = Submodule.span ℂ (Set.range fun k => toC (intToRat (h k)))
def PointsDeformStatement (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (CoordinateFamily (g + r))) (f : β → MvPolynomial (PreservesUpper g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ EuclideanPlane (g + r)) ℂ), (∀ k, GrowthBounds.CoordDual Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, JordanSl2Decomposition p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (pairEntry p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → CoordinateFamily (g + r), IsAdmissibleDisc2 T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (pairEntry (T t))) (Q l) = 0
theorem toValueContext2 (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) : MixedShimura2.B.ThetaTransformationHypotheses :=
  ⟨G.f.hLTwo, G.f.hSecondAux2, G.f.hTangentLift, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth, b.hScaledBasis, b.hB1, b.scaledBound2⟩

section
variable (D : AsympMonotone g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : coefficientSpace g r M 𝔲)
def parameterFiber : Set (CoordinateFamily (g + r)) := {T ∈ Z.CoordPolynomial ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.embed2 D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem exists_homogeneous_description : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (PreservesUpper g r M) ℂ) (u : β' → MvPolynomial (PreservesUpper g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ siegelBlockMatrices g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ parameterFiber D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, MixedShimura2.C.eval_monomial_eq_mul, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, hMulLeftLe, hSecondBound⟩ => ⟨⟨⟨hT, fun i => ⟨hMulLeftLe i, hSecondBound i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, hMulLeftLe⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun hMulLeftLe i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem exists_homogeneous_equations_translate (X : MixedShimura2.B.ThetaTransformationHypotheses) (hM : 0 < M) (h2 : 2 ∣ M) {γ : SubFamily (g + r)} (h : FixesLowVectors γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (PreservesUpper g r M) ℂ) (u : β' → MvPolynomial (PreservesUpper g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ siegelBlockMatrices g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ act2 γ.1 T ∈ parameterFiber D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := exists_homogeneous_description D c₀ j s Z d1 d2
  choose n n1 neg_one_zpow_mul_self3 using a1
  choose m rho_inv_mul_rho using a2
  choose f' b1 b2 using fun k => X.exists_homogeneous_action_pullback hM h2 h (neg_one_zpow_mul_self3 k)
  choose u' _ first_index_card_le_two_pow_T using fun k => X.exists_homogeneous_action_pullback hM h2 h (rho_inv_mul_rho k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, b1 k⟩, fun T hT => (and_congr (forall_congr' fun k => b2 k T hT)
    (forall_congr' fun k => (first_index_card_le_two_pow_T k T hT).not)).trans (a3 _ (X.arithmeticAction_mem_of_terms h hT))⟩
variable {D c₀ j s Z}
theorem mem_fiber_of_proportional_coords {T T' : CoordinateFamily (g + r)} (h : T ∈ parameterFiber D c₀ j s Z) (h' : T' ∈ siegelBlockMatrices g r) (p : NonzeroScalarProportional (co M T) (co M T')) :
    T' ∈ parameterFiber D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := exists_homogeneous_description D c₀ j s Z d1 d2
  obtain ⟨b1, b2⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (eq_zero_iff_of_proportional (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (b1 k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (eq_zero_iff_of_proportional (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (b2 k)
theorem parameter_fiber_countable (b : factorization3) {c : ℝ} {𝒯} (hg : Good g M c 𝒯) {S : Set (CoordinateFamily (g + r))}
    (hc : (F.embed2 D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.embed2 D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ parameterFiber D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ parameterFiber D c₀ j s Z | F.embed2 D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.embed2 D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ parameterFiber D c₀ j s Z | F.embed2 D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := SubFamily (g + r))).image2 ((b.degBound3 g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => act2 γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, b1, T', b2, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.embed2, Pi.smul_apply, smul_eq_mul, AsympMonotone.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨b2, (mem_fiber_of_proportional_coords d1 d2 a2 b2.1
    (projectively_equivalent_symm ((((b.hMLeB2 g r M c 𝒯 hg).mem _).1 b1).2 T' b2.1))).1.2⟩, rfl⟩
end

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯)
  {e N : ℕ} (ms : HasSmallLieGenerators g r e) {Γ : Finset (SubFamily (g + r))} (hΓ : ∀ γ, FixesLowVectors γ → ∃ γ' ∈ Γ, FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ degree_closure_realization g r M)
  (D : AsympMonotone g r M 𝔲)
include G l b prod_pow_bounds hg ms hΓ
theorem norm2 {S : Set (CoordinateFamily (g + r))} (h : D.KernelTestBounds S N) {q : CoordinateFamily (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    FixesLowVectors δ ∧ JordanSl2Decomposition y ∧ y ∈ hermitianDomain2 H ∧ DefiningMatrices Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (chartData2 fun x => (H x : ℂ)) ∧
      NonzeroScalarProportional (co M q) (co M (act2 δ⁻¹.1 y)) ∧ S = orbitSet (degree_closure_realization g r M) (act2 δ⁻¹.1 '' hermitianDomain2 H) := by
  have blockSumEmbedding := b.hMLeB2 g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.mem_lie_domain_iff_admissible.1 hx
  rw [← a₀.lie_domain_eq_of_admissible a]
  obtain ⟨γ, hγ, red⟩ := MixedShimura2.ParabolicLieAlgebraBounds.exists_low_fixing_reduction G.f.hLTwo l.hML2 l.hOptimalInput l.hSymmetricInput prod_pow_bounds a.1
  obtain ⟨hGammaSpec, hPowAct⟩ := exists_conjugate_lie2 G γ 𝔥
  obtain ⟨t1, -, t⟩ := eq_zero_of_posDef_adjoint_trace G l hγ hPowAct
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : chartData2 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = degreeBlock hGammaSpec := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have hImageEq : hermitianDomain2 (fun x => h x.1 x.2.1 x.2.2) = act2 γ.1 '' lieLocus 𝔥 x := by
    rw [(t x a.1).2.2.1, hermitianDomain2, dt]
    exact Set.ext fun y => ⟨fun b => a'.mem_lie_domain_iff_admissible.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.mem_lie_domain_iff_admissible.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), act2 γ.1 x, i, red, hImageEq.ge ⟨x, mem_own_lie_domain _ a.1, rfl⟩, dt ▸ lieSpan_cutOut_degree_bound l _ a', ?_, ?_⟩
  · rw [← arithmeticAction_mul_apply G l hγ (fixes_low_inv l i) a.1]
    exact MixedShimura2.C.projectively_equivalent_trans (projectively_equivalent_symm (((blockSumEmbedding.mem _).1 e1).2 x a.1)) (((blockSumEmbedding.mem _).1 m).2 x a.1)
  · rw [hImageEq, Set.image_image, Set.image_congr fun y (h : y ∈ lieLocus 𝔥 x) => (arithmeticAction_mul_apply G l hγ (fixes_low_inv l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (MixedShimura2.C.orbit_is_invariant_family G l (fun _ h => h.1) ?_) (MixedShimura2.C.orbit_is_invariant_family G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (arithmetic_action_inv_apply2 G l (fixes_low_of_mem_level_group l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l m) hy.1]

theorem card_special_sets_le (N : ℕ) : {S | D.SpecialSet2 S ∧ D.KernelTestBounds S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => orbitSet (degree_closure_realization g r M) (act2 x.1⁻¹.1 '' hermitianDomain2 x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := norm2 G l b prod_pow_bounds hg ms hΓ D h.2 (e.ge (mem_orbit_hull _ (mem_own_lie_domain _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem special_count_bound {δ K w : ℕ} (left_independent_input_proof : PointsDeformStatement g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (CoordinateFamily (g + r))} (cl : F.Closed2 (siegelBlockMatrices g r) D.coordForm S) (h : D.KernelTestBounds S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.embed2 D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.embed2 D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (CoordinateFamily (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.embed2 D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, NonzeroScalarProportional (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (UpperIndex r → LayeredIndex g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have blockSumEmbedding := b.hMLeB2 g r M c 𝒯 hg
  choose Z hOneLeZ2 dvd_of_hat_eq_zero using MixedShimura2.C.exists_linear_coordinate_chart (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (hOneLeZ2 o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := MixedShimura2.C.exists_common_monomial_degree D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, FixesLowVectors γ ∧ JordanSl2Decomposition y ∧ y ∈ hermitianDomain2 H ∧
      DefiningMatrices Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (chartData2 fun x => (H x : ℂ)) ∧ S = orbitSet (degree_closure_realization g r M) (act2 γ⁻¹.1 '' hermitianDomain2 H) ∧
      act2 γ⁻¹.1 y ∈ parameterFiber D c₀ j s (Z o) ∧ NonzeroScalarProportional (D.θ p) (D.θ (act2 γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := subset_of_closed6 cl a1
    choose o ho using (blockSumEmbedding.off p m).2
    obtain ⟨first_index_card_le_two_pow_T, -, -, _, -, hIndexSpec⟩ := (b.degBound3 g r M c 𝒯 hg 𝔲 D).2 _ p (dvd_of_hat_eq_zero o p m ho)
    obtain ⟨-, -, -, neg_one_zpow_mul_self3⟩ := ((l.hMatrixInput g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ : ∃ q ∈ lieLocus (modular_uniform_below_budget g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, neg_one_zpow_mul_self3.ge ⟨_, (hIndexSpec.self_of_nhdsWithin m).1, rfl⟩, (hIndexSpec.self_of_nhdsWithin m).2⟩
    have hThetaSep : NonzeroScalarProportional (D.θ p) (D.θ q) := (D.sep p m q cartanForm_map_one.1).2 (mem_orbit_hull _ cartanForm_map_one)
    obtain ⟨γ, hγ, H, hH, y, i, hOneLeY, y2, hCubeAux, hDeltaFourthPow, hAuxiliary⟩ := norm2 G l b prod_pow_bounds hg ms hΓ D h (mem_closed_of_proportional cl a1 cartanForm_map_one.1 hThetaSep)
    refine ⟨o, γ, hγ, H, hH, y, i, hOneLeY, y2, hCubeAux, hAuxiliary, mem_fiber_of_proportional_coords d1 (d2 o) ⟨⟨first_index_card_le_two_pow_T cartanForm_map_one, complement_mul_add⟩, ?_⟩ (arithmeticAction_mem_of_terms G l (fixes_low_inv l i) hOneLeY.1) hDeltaFourthPow,
      MixedShimura2.C.projectively_equivalent_trans hThetaSep (MixedShimura2.C.proportional_homogeneous_monomials hn hDeltaFourthPow)⟩
    obtain ⟨t, t0, e⟩ := hThetaSep
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.embed2, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ k1_2 H k2 y hLower8 hPowEq19 hMulLe18 hWitness34 hMulLe19 hMatch3 hEquiv6 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := UpperIndex r → LayeredIndex g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨k1_2 p, k2 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, cartanForm_map_one, complement_mul_add⟩ := hWitness34 p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := exists_homogeneous_equations_translate D c₀ j s (Z (o p₁)) d1 (d2 _) (toValueContext2 G l b) hg.grading_rep.1
    (dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1) (fixes_low_inv l (hLower8 p₁))
  have hMemImage := fun p hp => (f2 _ (hPowEq19 p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact hMatch3 p)
  obtain ⟨_, a, T, t1, t2, ⟨t, hAdSumZero, hZilberPink⟩, hAllStatements⟩ := left_independent_input_proof 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (cartanForm_map_one P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨hPowEq19 p, (hMemImage p hp).1,
      fun d P => (complement_mul_add d _ (hPowEq19 p).1).2 (by rw [← (hU p hp).2.2]; exact (hMulLe18 p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (MixedShimura2.C.projectively_equivalent_trans (hEquiv6 p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact projectively_equivalent_symm (hEquiv6 p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine hZilberPink ((const_of_countable_values t1.1 ((parameter_fiber_countable d1 (d2 (o p₁)) b hg hc).image (act2 (γ p₁).1)) ?_ t hAdSumZero).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (analytic_on_nhd_eval (theta_holomorphic_of_disc b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (hMemImage p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, hMulLeftLe⟩ := hAllStatements t a1
  have := arithmetic_action_inv_apply2 G l (fixes_low_inv l (hLower8 p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(hMulLe19 p₁).ge (mem_orbit_hull _ ⟨_, ⟨m, (complement_mul_add d _ m).1 fun P h => hMulLeftLe ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end MixedShimura2.SymmetricOrbitExtensions
