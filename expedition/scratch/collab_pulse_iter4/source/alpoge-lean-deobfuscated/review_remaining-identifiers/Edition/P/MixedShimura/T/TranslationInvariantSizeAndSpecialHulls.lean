/- Reading edition
Defines translation invariant size for sequences of complex matrices, shows it transfers
under conjugation and holds for commutator spans, and computes special hulls and
dimensions of block Lie algebras.
-/

import P.MixedShimura.M.MatrixCastsAndBlockTransportLemmas
import P.Siegel.F.FlattenedProjectorsAndRationalSubspaces
import P.Siegel.D.DyadicThetaDependenceHypotheses
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.G
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints (complexEquality L tripleNormLimit AffineThetaData integralSymplecticBlock hInitialBound3 ValuationFieldModels extendedForm BlockMatrix matrixCentralizer realPeriodCoords hMem8 intToComplex3 integerLattice4 congr_iff_limMatrix_eq congruent_iff_map_eq theta_datum compatibleLift_iff_transport IsAsymptoticallyDivisible HasBoundedDenominator4 topRightBlock bottomRightBlock standard_J_symplecticForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u : ℕ → MatrixFamily (g + r) ℤ}

def ApproximateIntertwining {G : ℕ} (P : ℕ → MatrixFamily G ℂ) (U U' : Set (MatrixFamily G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → MatrixFamily G ℚ, (∀ K, A' K ∈ U') ∧
  (HasBoundedDenominator4 fun K => ratMatrixToComplex (A' K)) ∧ IsAsymptoticallyDivisible fun K => P K * ratMatrixToComplex A - ratMatrixToComplex (A' K) * P K
theorem rat_matrix_to_complex_one {G : ℕ} : ratMatrixToComplex (1 : MatrixFamily G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem maps_integer_steps_of_approx_intertwining {G : ℕ} {u w : ℕ → MatrixFamily G ℤ} (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N'))
    (hw : ∀ N, 0 < N → CongruentMod N (w N * u N) 1) {U U' : Set (MatrixFamily G ℚ)} (h : ApproximateIntertwining (fun K => hMem8 (u K)) U U') : IsModularlyIntertwined u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have hProductEstimate := GaloisActionOnDomainPoints.isAsymptoticallyIntegral_sub_one (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using congr_iff_limMatrix_eq.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (GaloisActionOnDomainPoints.boundedDenom_intMatrixCast w)).add (b.mul_of_divisible hProductEstimate) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := congr_iff_limMatrix_eq.1 (action_entry_compatible N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : ratMatrixToComplex (intToRat A) = hMem8 A := ratCast_intCast_eq A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : hMem8 (u K * A * w K - Z) = ratMatrixToComplex (A' K) := by
    rw [map_sub, map_mul, map_mul, show hMem8 Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (rat_matrix_to_complex_injective ((ratCast_intCast_eq _).trans f) : intToRat _ = _) ▸ a K, congr_iff_limMatrix_eq.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact congr_iff_limMatrix_eq.1 (GaloisActionOnDomainPoints.matrixModEq_of_cast_sub_eq_smul e')
theorem approx_intertwining_of_maps_integer_steps {G : ℕ} {u : ℕ → MatrixFamily G ℤ} {U U' : Submodule ℚ (MatrixFamily G ℚ)} (h : IsModularlyIntertwined u U U') : ApproximateIntertwining (fun K => hMem8 (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := GaloisActionOnDomainPoints.exists_integral_matrix_multiple A
  have : ∀ K, ∃ B, intToRat B ∈ U' ∧ (0 < K → CongruentMod K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B b1 b2 using this
  have q : ∀ X : MatrixFamily G ℤ, ratMatrixToComplex ((D : ℚ)⁻¹ • intToRat X) = (D : ℂ)⁻¹ • hMem8 X := fun X => by
    rw [ratCast_smul3, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (ratCast_intCast_eq X)
  refine ⟨fun K => (D : ℚ)⁻¹ • intToRat (B K), fun K => U'.smul_mem _ (b1 K), by simp only [q]; exact (GaloisActionOnDomainPoints.boundedDenom_intMatrixCast B).isBetweenAt_of_affine hD,
    ((GaloisActionOnDomainPoints.sub_of_congruent b2).isBetweenAt_of_affine hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, GaloisActionOnDomainPoints.intToComplex_mul, GaloisActionOnDomainPoints.intToComplex_mul, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem translationSize_of_conj {G : ℕ} {P Q : ℕ → MatrixFamily G ℂ} {α α' β β' : MatrixFamily G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : IsAsymptoticallyDivisible fun K => Q K * ratMatrixToComplex α - ratMatrixToComplex β * P K) {U U' V V' : Set (MatrixFamily G ℚ)} (h : ApproximateIntertwining Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : ApproximateIntertwining P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : ratMatrixToComplex α' * ratMatrixToComplex α = 1 := by rw [← rat_matrix_to_complex_mul, ha, rat_matrix_to_complex_one]
  have hb' : ∀ z, ratMatrixToComplex β' * (ratMatrixToComplex β * z) = z := fun z => by rw [← mul_assoc, ← rat_matrix_to_complex_mul, hb, rat_matrix_to_complex_one, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [rat_matrix_to_complex_mul]; exact ((isLinearApproach_const β').mul b).mul (isLinearApproach_const β),
    ((isLinearApproach_const β').mul_of_divisible (((c.mul (isLinearApproach_const α)).sub2 (e.mul (isLinearApproach_const A))).add (b.mul_of_divisible e))).congr fun K _ => ?_⟩
  simp only [rat_matrix_to_complex_mul, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem bounded_of_shared_interval {G : ℕ} {u u' : ℕ → MatrixFamily G ℤ} {α β : MatrixFamily G ℚ} (h : IsRationallyIntertwined u u' α β) :
    IsAsymptoticallyDivisible fun K => hMem8 (u' K) * ratMatrixToComplex α - ratMatrixToComplex β * hMem8 (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((GaloisActionOnDomainPoints.sub_of_congruent c).isBetweenAt_of_affine hD).congr fun K _ => ?_
  rw [GaloisActionOnDomainPoints.intToComplex_mul, GaloisActionOnDomainPoints.intToComplex_mul, show intToComplex3 A = (D : ℂ) • ratMatrixToComplex α from (ratCast_intCast_eq A).symm.trans ((congrArg ratMatrixToComplex a).trans (ratCast_smul3 _ _)),
    show intToComplex3 B = (D : ℂ) • ratMatrixToComplex β from (ratCast_intCast_eq B).symm.trans ((congrArg ratMatrixToComplex b).trans (ratCast_smul3 _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def derivedSubmodule (𝔥 : Lie g) : Submodule ℚ (MatrixFamily g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem mem_of_mem_derived_lie {𝔥 : Lie g} {a : MatrixFamily g ℚ} (h : a ∈ derivedSubmodule 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem commutes_of_partner_lie (hUniformization7 : LocalUniformization) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {𝒯 : Set (MatrixFamily g ℚ)} (h : ∀ X ∈ 𝒯, hcLe2 τ * toR X = toR X * hcLe2 τ) :
    ∀ a ∈ Siegel2.partner τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (hUniformization7 g).2.2.2.1 𝒯
  (p a).1 (((hUniformization7 g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem translationSize_of_commutators (hUniformization7 : LocalUniformization) (minLie : MinimalLieDomainProperties) (hDoubleG : ThetaAndLieBounds.PeriodMatrixStructure) (hGaloisTransport : GaloisTransportOfLieDomains) {τ τ' : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData σ τ τ' u) :
    ApproximateIntertwining (fun K => hMem8 (u K)) (derivedSubmodule (Siegel2.partner τ)) (derivedSubmodule (Siegel2.partner τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := hDoubleG g τ m.src
  obtain ⟨sourceParam, t', c, -, -, le, -⟩ := (hGaloisTransport g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := approx_intertwining_of_maps_integer_steps (U := 𝔩.toSubmodule) (U' := sourceParam.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, hXApprox⟩ := h 𝔩 H X x
    obtain ⟨Y', hYPrime, y2⟩ := h 𝔩 H Y y
    have e1 := commutes_of_partner_lie hUniformization7 m.src (𝒯 := {X - X'}) (by simpa using hXApprox) Y y _ rfl
    have e2 := commutes_of_partner_lie hUniformization7 m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 hYPrime) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((minLie g sourceParam τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L₀ 𝔲 : Sub r}
theorem mem_mk_iff (m1 : LieBlockAlgebraStatement) (t : IsSplitGadget 𝔥 B L₀) {c a v S} : toSubmodule2 c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem mem_toSubmodule_mk_iff (m1 : LieBlockAlgebraStatement) (t : IsSplitGadget 𝔥 B L₀) {A} :
    A ∈ castBlockCommutatorPreimage (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ derivedSubmodule 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = toSubmodule2 c a v S := by
  have p : ∀ c a (v : IsPowerProductForm g r ℚ) S, castBlock (toSubmodule2 c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : IsPowerProductForm g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      castBlock (toSubmodule2 c a v S * toSubmodule2 c' a' v' S' - toSubmodule2 c' a' v' S' * toSubmodule2 c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = castBlock (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨toSubmodule2 0 a 0 0,
      (mem_mk_iff m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, toSubmodule2 0 b 0 0, (mem_mk_iff m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [castBlockCommutatorPreimage, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, hWitness, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, hWitness, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(mem_mk_iff m1 t).2 ⟨mem_of_mem_derived_lie x, y, z⟩, (p c a v S).symm ▸ x⟩
def IsCompatibleSplitPresentation (𝔲 : Sub r) (T : CoordinateFamily (g + r)) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L₀ : Sub r) : Prop :=
  IsSplitGadget (Siegel2.partner (tau2 T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ lowerUnit T ∈ baseChangeSubmodule ℝ B ∧ hSignSq T ∈ baseChangeSubmodule ℂ L₀
theorem mk_le_iff3 (hUniformization7 : LocalUniformization) (m1 : LieBlockAlgebraStatement) (hSlotBound7 : MumfordTateAlgebraStatement) (hAdmissible43 : UnipotentDecompositionStatement) (hT : T ∈ siegelBlockMatrices g r) (s : IsCompatibleSplitPresentation 𝔲 T B L₀) :
    specialHull 𝔲 T ≤ mk true (Siegel2.partner (tau2 T)) B L₀ ∧ 2 * hFinMod (mk true (Siegel2.partner (tau2 T)) B L₀) T =
      2 * sd (tau2 T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((hAdmissible43 g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((hUniformization7 g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((hSlotBound7 g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (mem_mk_iff m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((hAdmissible43 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((mem_mk_iff m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((hSlotBound7 g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem exists_split_presentation_of_mem_partner (hUniformization7 : LocalUniformization) (m1 : LieBlockAlgebraStatement) (hSlotBound7 : MumfordTateAlgebraStatement) (hAdmissible43 : UnipotentDecompositionStatement) (hT : T ∈ siegelBlockMatrices g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : lowerRightBlock2 g r ∈ partner T) : ∃ B L₀, IsCompatibleSplitPresentation 𝔲 T B L₀ ∧ specialHull 𝔲 T = mk true (Siegel2.partner (tau2 T)) B L₀ := by
  have a := (((hSlotBound7 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : lowerRightBlock2 g r ∈ specialHull 𝔲 T := (le_sup_left : partner T ≤ specialHull 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (hAdmissible43 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨b1, b2⟩ := ((hAdmissible43 g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((hUniformization7 g).2.2.2.2 _ b1.1).2 _ b1.2.2
  have s : IsCompatibleSplitPresentation 𝔲 T (weight_polynomial_matrix_bound (specialHull 𝔲 T)) (two_pow_mono (specialHull 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), b2⟩
  refine ⟨_, _, s, le_antisymm (mk_le_iff3 hUniformization7 m1 hSlotBound7 hAdmissible43 hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, hWitness, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (mem_mk_iff m1 t).2 ⟨le hx, hWitness, hS⟩
theorem isLowFixingSymplectic_lift (hRouting4 : JacobiGroupLiftStatement) (b : IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (hc : c.IsSymm) : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) :=
  (((hRouting4 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem inv_mul_and_mul_inv {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem unipotent_mul_lie_block (hRouting4 : JacobiGroupLiftStatement) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) (t : ℚ) {a : MatrixFamily g ℚ} (ha : IsInfinitesimallySymplectic a) (v S) : jacobiBlockMatrix 1 b c * toSubmodule2 t a v S =
    toSubmodule2 t a (v - a * b + t • b) (S + scaledBoxBudget b v - (2 : ℚ)⁻¹ • scaledBoxBudget b (a * b) + (2 * t) • c) * jacobiBlockMatrix 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((hRouting4 g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem eq_split_of_dimension_le (routing_lower_bound : GramDeterminantBounds) (hUniformization7 : LocalUniformization) (hTransport9 : LieDomainTransportByIsomorphism) (m1 : LieBlockAlgebraStatement) (hRouting4 : JacobiGroupLiftStatement) (hHeightBound41 : MixedCoordinateStatement) (hSlotBound7 : MumfordTateAlgebraStatement) (hTransferRow : ConjugationTransportStatement) (hAdmissible43 : UnipotentDecompositionStatement)
    (hT : T ∈ siegelBlockMatrices g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : IsCompatibleSplitPresentation 𝔲 T B L₀)
    (h : hFinMod (mk true (Siegel2.partner (tau2 T)) B L₀) T ≤ hFinMod (specialHull 𝔲 T) T) : specialHull 𝔲 T = mk true (Siegel2.partner (tau2 T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (hAdmissible43 g r T hT).1
  obtain ⟨a1, a2, -⟩ := symplectic_block_action_coordinates routing_lower_bound hHeightBound41 hT (one_mem _) b hc
  rw [((routing_lower_bound g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := exists_split_presentation_of_mem_partner hUniformization7 m1 hSlotBound7 hAdmissible43 a1 hu w
  obtain ⟨-, -, c1, c2⟩ := hTransferRow g r _ (isLowFixingSymplectic_lift hRouting4 b hc)
  obtain ⟨d1, d2⟩ := mk_le_iff3 hUniformization7 m1 hSlotBound7 hAdmissible43 hT s
  have d3 := (mk_le_iff3 hUniformization7 m1 hSlotBound7 hAdmissible43 a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - scaledBoxBudget b v ∈ L₀ := fun v hWitness S hS => ((mem_mk_iff m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [unipotent_mul_lie_block hRouting4 b c 0 (by simp [IsInfinitesimallySymplectic]), mul_assoc, (inv_mul_and_mul_inv (isLowFixingSymplectic_lift hRouting4 b hc)).2, mul_one, e]
      exact (mem_mk_iff m1 s₁.1).2 ⟨zero_mem _, by simpa using hWitness, by simpa [scaledBoxBudget] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v hWitness => (f v hWitness 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [scaledBoxBudget] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((hTransport9 _ _ (isLowFixingSymplectic_lift hRouting4 b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end MixedShimura2.G
