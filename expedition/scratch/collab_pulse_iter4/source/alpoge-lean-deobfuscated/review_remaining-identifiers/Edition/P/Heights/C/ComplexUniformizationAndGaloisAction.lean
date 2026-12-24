/- Reading edition
Extends compatible rational coordinate maps to real-linear maps and constructs
differentiable projective coordinates detecting the Galois action under the supplied
uniformization hypotheses.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.P.ProportionalityUnderConjugation
import P.Heights.S.SimultaneousThetaImageRecognition
import P.Heights.R.RationalPeriodMapsAndGroupHomomorphisms
import P.Heights.F.FiniteThetaCoordinatesForComplexTori
import P.Heights.S.SchemePointDescentAndChartEvaluation
set_option autoImplicit false

namespace CanonicalHeights2.P.ComplexUniformization2
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix CategoryTheory AlgebraicGeometry CanonicalHeights2.P.ThetaPairRecognition
variable {g h : ℕ}

theorem extended_group_law_consequences {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (hPowLe10 : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ X) : approxClosure Λ X := by
  intro I _ β ⟨d, n0, hdSpec⟩ p p0 p' hpRel h
  obtain ⟨K, hKCompact, hK⟩ := hPowLe10.hCompact2
  have co : MultiCone (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => hAnalytic2 hPowLe10.diff, fun u _ _ => hPowLe10.ne u, ⟨K, hKCompact, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (hPowLe10.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact hPowLe10.hFderivInj u v c r
  obtain ⟨S, hS⟩ := MultiCone.exists_defining_polynomials_of_auxiliary (ι := fun _ : Bool => J ⊕ I) (f := fun b z => selectCoordinateBlock (X z) (β z) b) co (fun b => hAnalytic2 (differentiable_select_coordinate_block hPowLe10.diff d b))
    (fun u _ => select_coordinate_block_ne_zero (hPowLe10.ne u) (n0 u)) ⟨K, hKCompact, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := hdSpec w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, block_proportional_iff.2 ⟨(hPowLe10.inj _ _).2 l, this⟩, fun _ => (hPowLe10.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (selectCoordinateBlock p p') (select_coordinate_block_ne_zero p0 hpRel)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (selectCoordinateBlock (X z) (β z)) (select_coordinate_block_ne_zero (hPowLe10.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, block_proportional_iff.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : CellAssignment Ω) (o' : CellAssignment W) {f : RatCharSpace (Fin g) → RatCharSpace (Fin h)} (l : IsPeriodLinear Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (withTensor a) = withTensor (f a)) ∧ ∀ b, remaining_condition W (L b) = N *ᵥ remaining_condition Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := InducedByPeriodMap.ofList2 o
  obtain ⟨P', hP'⟩ := InducedByPeriodMap.ofList2 o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ remaining_condition Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem complex_action_map_geometric_point {K : ComplexSubfield} (A : AbelianVariety3 K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : absoluteGaloisGroup K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : Hypotheses.GeometricPoint2 A) :
    conjugateMap A k (Hypotheses.CoordinateFamily.map A e rfl P) = Hypotheses.CoordinateFamily.map A e rfl (γ • P) := by
  refine Hypotheses.CoordinateFamily.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.schemeHom = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.schemeHom
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem exists_uniformization_with_galois_action (period_matrices_of_integral_pairing : IntegralPolarizationPeriodReduction) {K : Ground2} [NumberField K] {A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K} {m : ℕ} (c : ImportedEmbedding A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ KernelTestBounds (mollify A) e} (t : ExplicitRepresentation (mollify A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (remaining_condition Ω a) = κ • Θ (remaining_condition Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', IsConjugateProportional σ (Θ (remaining_condition Ω a)) (Θ (remaining_condition Ω a')) ↔ conjugateMap (mollify A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : KernelTestBounds (mollify A) e → Fin m → Prop := fun P j => ⊤ ≤ P.schemeHom ⁻¹ᵁ c.U j
  let val : KernelTestBounds (mollify A) e → Fin m → Fin m → ℂ := fun P j i => Hypotheses.ev P.schemeHom (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => SchemeChartsAndPeriods.cast_val_of_dvd P.schemeHom c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (Hypotheses.ev P.schemeHom (c.U j)) (c.self j)).trans (SchemeChartsAndPeriods.ev_one_of_mem_open P.schemeHom _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => SchemeChartsAndPeriods.mem_chart_of_ev_ne_zero P.schemeHom p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, hThetaSpec, -, t2, -, hTail⟩ :=
    SchemeChartsAndPeriods.tor period_matrices_of_integral_pairing u (Hypotheses.exponential_kernel_is_lattice K (mollify A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.holomorphic (c.U j) (c.s j i)
  have hThetaScalar : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ remaining_condition Ω a)) = κ • val (j a) i := fun a i => by
    have := hTail (N⁻¹ *ᵥ (N₀ *ᵥ remaining_condition Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), hThetaSpec.diff.comp ((differentiable_mulVec _).comp (differentiable_mulVec _)), fun _ => t2 _,
    fun a a' o => (conjugate_proportional_iff_map_eq (σ := .refl ℂ) h0 h1 h2 h4 hThetaScalar (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => conjugate_proportional_iff_map_eq h0 h1 h2 h4 hThetaScalar (S := conjugateMap (mollify A) k) fun P i p => (SchemeChartsAndPeriods.map_mem_open_and_eval (mollify A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := SchemeChartsAndPeriods.exists_mulVec_eq_of_det_ne_zero d₀ w
  obtain ⟨P, hP⟩ := InducedByPeriodMap.ofList2 t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end CanonicalHeights2.P.ComplexUniformization2
