/- Reading edition
Proves analyticity and derivative rules for precomposition, sum eliminations and block
diagonal matrices, plus block identities, and uses them to assemble chart data and
describe the product representation.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.C.ComplexStructureProjectorAlgebra
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
import P.Siegel.M.MatrixDerivativeFunctionals
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.A
open Matrix Complex PureShimura2 Filter Topology Metric MvPolynomial MixedDatum
open Siegel2 (CoordinateFamily SymplecticIndex)
open Siegel2.AnalyticUniformization (archimedeanSum sym upperTriangularCoords matrixAnalyticOn hNoPrimeFactor)
open MixedShimura2.AnalyticUniformization (HasEqualityFactorization)
open PureShimura2.FunctionalTranscendence (ActionDatum IsCompatibleChartData)

structure Gate : Prop where
  (hFirstCond : Siegel2.AnalyticUniformization.hOneLeJ) (action_identities_hold : Siegel2.AnalyticUniformization.ActionCocycleIdentities) (hStep53 : Siegel2.AnalyticUniformization.hJCube) (hWitness : MixedShimura2.AnalyticUniformization.StandardRepresentations) (hBound55 : MixedShimura2.AnalyticUniformization.LiftGrowthBound) (hFrame33 : EntrywiseAnalyticAt.existsEquivariantMatrixForm)

section
variable {a b : Type} [Fintype a] [Fintype b]
def rhoLinear (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem analyticAt_comp_right (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (rhoLinear φ).analyticAt v
theorem analyticAt_comp_precomp {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (analyticAt_comp_right φ v)
theorem analyticAt_sum_elim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem fderiv_comp_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (rhoLinear φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem deriv_fromBlocks (v w : E) : hNoPrimeFactor 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (hNoPrimeFactor 𝕜 A v w) 0 0 (hNoPrimeFactor 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [hNoPrimeFactor]
theorem analyticOn_fromBlocks {s : Set E} (h : matrixAnalyticOn 𝕜 A s) (h' : matrixAnalyticOn 𝕜 A' s) : matrixAnalyticOn 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem one_sub_fromBlocks {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem fromBlocks_diag_mul {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem inv_fromBlocks_diag {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [fromBlocks_diag_mul, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem exists_hom_compatible (a : OptimalSubvarietyInputs) (j : Gate) (g r L : ℕ) : ∃ π : MixedShimura2.degree_closure_realization g r L →* Siegel2.SubFamily g, ∀ γ, (π γ).1 = MixedShimura2.castBlock γ.1.1 ∧ ∀ v ∈ HasEqualityFactorization g r,
    (Siegel2.den γ.1.1 (sym v)).det ≠ 0 ∧ Siegel2.AnalyticUniformization.act5 γ.1 v ∈ HasEqualityFactorization g r ∧
      MixedShimura2.tau2 (sym (Siegel2.AnalyticUniformization.act5 γ.1 v)) = Siegel2.act2 (π γ).1 (MixedShimura2.tau2 (sym v)) := by
  have hLeftProp := a.l.hOptimalInput g r
  have hLeftAux := a.l.hSymmetricInput g r
  have hMapProp := a.G.f.hLTwo
  have ex : ∀ γ : MixedShimura2.degree_closure_realization g r L, ∃ (γ₀ : Siegel2.SubFamily g) (b : MixedShimura2.IsPowerProductForm g r ℚ) (c : MixedShimura2.ReducedFourVertexData r ℚ), γ₀.1 = MixedShimura2.castBlock γ.1.1 ∧ c.IsSymm ∧
      Siegel2.intToRat γ.1.1 = MixedShimura2.jacobiBlockMatrix (Siegel2.intToRat γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := hLeftProp.2.2.1 γ.1 (MixedShimura2.fixes_low_of_mem_level_group a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((hLeftProp.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show Siegel2.intToRat (MixedShimura2.castBlock γ.1.1) = MixedShimura2.castBlock (Siegel2.intToRat γ.1.1) from rfl, h5, ((hLeftProp.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 e3 using ex
  have sp := fun γ : Siegel2.SubFamily g => ((hMapProp g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v hWitness => ?_⟩⟩
  · have := congrArg MixedShimura2.castBlock ((e3 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (e3 γ) (e3 δ)).trans (((hLeftProp.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((hLeftProp.1 ℚ).2.2 _ (sp _) _ _).1, ((hLeftProp.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (Siegel2.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [hLeftAux.2.2.1 _ (MixedShimura2.fixes_low_of_mem_level_group a.l γ.2), ← e1]
      exact (((hMapProp g).2.1 _).2 _ hWitness.2).1
    obtain ⟨a0, a1, -⟩ := hLeftAux.1 _ hWitness
    have a2 := (hLeftAux.2.1 (MixedShimura2.tau2 _) hWitness.2 (MixedShimura2.lowerUnit (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← e3] at a2
    obtain ⟨b1, b2, -⟩ := hLeftAux.2.1 _ (((hMapProp g).2.2.2 _ (sp (π γ))).2 (MixedShimura2.tau2 _) hWitness.2).1
      (Siegel2.toR (Siegel2.intToRat (π γ).1) * MixedShimura2.lowerUnit (sym v) + MixedShimura2.realMatrix (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.hML2 g r).1 ℝ 0 0 0 0 0 (MixedShimura2.realMatrix (b γ)) (Siegel2.toR (Siegel2.intToRat (π γ).1) * MixedShimura2.lowerUnit (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [HasEqualityFactorization, Set.mem_setOf, ((j.action_identities_hold _ _).2 _ d).2.1, (hMapProp _).1, a2, (hMapProp g).1]
    exact ⟨b1, b2⟩

open PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial in
theorem exists_action_data {D : Datum2} (c : FunctionalTranscendence.ThetaCoordinateChange D) (M : ℕ) : ∃ a ρ WeightControlled AdmissibleSubspaceSequence, IsCompatibleChartData c M a ρ WeightControlled AdmissibleSubspaceSequence ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ AdmissibleSubspaceSequence * WeightControlled = 1 ∧ D.bracket2 D.y₀ * D.bracket2 D.y₀ = D.bracket2 D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : Vec2 D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : Vec2 D.n P → SquareMatrix D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, Datum2.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have hEvalZ : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (hEvalZ v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (hEvalZ v i))))
  refine ⟨fun γ v => c.cd (act2 γ.1 (c.pt v)), (Units.coeHom _).comp (D.level2 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, antiholoProj_idempotent D.mem⟩
  · exact (congrArg c.cd (congrFun HermitianTransfer.ExponentVector.arithmeticAction_one_apply _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.holomorphic _ (isAut_of_mem_congruence γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (HermitianTransfer.ExponentVector.arithmeticAction_mul_apply _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact e2_neg_mul_self D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact adjoint_holoProj_eigen D.mem _)
    exact congrFun (congrFun this p) q

theorem assemble_chart_data (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) : FamilyExistsForCharacter := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.chartBound_scale B.D
  obtain ⟨a₂, ρ₂, WeightControlled, AdmissibleSubspaceSequence, hRhoAux, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := exists_hom_compatible a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (archimedeanSum (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (Siegel2.AnalyticUniformization.stepIndex i k))
  have e : ∀ v (T : SquareMatrix B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := archimedeanSum (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have hEvalS : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (Siegel2.AnalyticUniformization.sym_apply_eq_coord (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (Siegel2.AnalyticUniformization.act5 γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (WeightControlled.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (AdmissibleSubspaceSequence.map (rename .inr)),
    ((a.hMax2 g r).1.preimage (rhoLinear Sum.inl).continuous).inter (c.op.1.preimage (rhoLinear Sum.inr).continuous), fun v hWitness => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(hRhoAux.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ hWitness.2).1]
    exact (congrArg (Sum.elim · _) (j.action_identities_hold _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨b1, b2, -⟩ := (hπ γ.1).2 _ hWitness.1
    obtain ⟨hFirstProp, -, -, hLastProp⟩ := (j.action_identities_hold _ _).2 _ b1
    obtain ⟨hGammaFirst, hGammaMiddle, hGammaLast⟩ := (h₁ _ hWitness.2).2 γ.2
    exact ⟨⟨b2, hGammaFirst⟩, analyticAt_sum_elim (analyticAt_comp_precomp _ hFirstProp) (analyticAt_comp_precomp _ hGammaMiddle), fun δ => congrArg₂ Sum.elim (hLastProp _).2 (hGammaLast _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → archimedeanSum (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (hRhoAux.2 _).1, (hRhoAux.2 _).2, Matrix.map_neg _ (map_neg (eval v)), hEvalS,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : MixedDatum g} (G : UniformizingFamily B r L M)
theorem action_apply (γ : FunctionalTranscendence.SubFamily G.interp) {v : FunctionalTranscendence.Point3 G.interp} (h : v ∈ G.interp.X) :
    FunctionalTranscendence.act5 γ v = Sum.elim (Siegel2.AnalyticUniformization.act5 γ.1.1 (v ∘ .inl)) (G.c.cd (act2 γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (FunctionalTranscendence.act_of_mem γ h).trans (G.ha γ v).1
theorem rep_eq_fromBlocks (R : Type) [CommRing R] (γ : FunctionalTranscendence.SubFamily G.interp) :
    FunctionalTranscendence.repMatrix R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • Siegel2.AnalyticUniformization.repMatrix R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [FunctionalTranscendence.repMatrix, show G.interp.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [Siegel2.AnalyticUniformization.repMatrix, -zsmul_eq_mul]
end MixedShimura3.A
