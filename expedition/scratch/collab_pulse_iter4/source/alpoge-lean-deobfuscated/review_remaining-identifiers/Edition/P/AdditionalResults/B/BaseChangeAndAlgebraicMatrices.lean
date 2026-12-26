/- Reading edition
Proves that base-change maps of points compose correctly, finds an algebraic matrix
describing algebraic point maps in normalized exponential coordinates, and shows certain
linear maps killing torsion vanish.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.F.FiniteFieldDataForGeometricPoints
import P.AdditionalResults.E.ExponentialCoordinatesAndUniqueness
import P.AdditionalResults.F.FiniteSupportOfGeometricPoints
import P.AdditionalResults.G.GeometricBaseChangePointLifts
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements
import P.AdditionalResults.P.ProjectiveEmbeddingAndDiscreteKernel

namespace diagonalEqualizer.FixingAutomorphisms

open ThetaFunctions
open AbelianVarietyArithmetic Hypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem map_map_of_comp_eq2 {K : ComplexSubfield} {A : AbelianVariety3 K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : CoordinateFamily A i) :
    CoordinateFamily.map A ψ' h' (CoordinateFamily.map A ψ h P) = CoordinateFamily.map A χ h'' P := by
  subst w
  apply CoordinateFamily.ext
  show CategoryTheory.CategoryStruct.comp (specMap2 ψ')
    (CategoryTheory.CategoryStruct.comp (specMap2 ψ) P.schemeHom) = _
  rw [← CategoryTheory.Category.assoc, PointMorphisms.specMap_comp]
  rfl

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits TorsionInertia ComplexPoints TensorProduct ComplexUniformization
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_algebraic_matrix_of_point_map {F : ComplexSubfield} {B : AbelianVariety3 F} {φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 B} (h : IsAlgebraicPointMap φ) (a : CoordinateChart A) (b : CoordinateChart B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) AlgNumbers, ∀ (e : AlgNumbers →+* ℂ) σ σ' (p : e.comp (algebraMap K AlgNumbers) = σ)
      (p' : e.comp (algebraMap F AlgNumbers) = σ') (u : _ →+ CoordinateFamily A σ) (v : _ →+ CoordinateFamily B σ'), IsNormalizedExponential a.t u → IsNormalizedExponential b.t v →
        ∀ z, GeometricBaseChange.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := nonempty_etale_chart_of_dim A
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, hU⟩ := a.exp (e₀.comp (algebraMap K AlgNumbers))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F AlgNumbers))
  obtain ⟨c, hc⟩ := C.exists_matrix_derivative_relation (C.zero_mem_iff_chart_origin_mem.1 (u₀.map_zero ▸ hU.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] AlgNumbers)) ⟶ GeometricBaseChange.baseChangedScheme A := pullback.lift
    (specMapOfRingHom (includeLeft (R := K) (S := K) (B := AlgNumbers)).toRingHom ≫ hasCompatibleGaloisLift C.θ)
    (specMapOfRingHom (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show hasCompatibleGaloisLift C.θ ≫ A.X.hom = specMapOfRingHom (algebraMap K C.S) from Over.w C.θ,
        ← specMap_comp3, ← specMap_comp3]
      exact congrArg specMapOfRingHom (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : AlgNumbers →+* Ω) (P : CoordinateFamily A (e.comp (algebraMap K AlgNumbers)))
      (w : C.S ⊗[K] AlgNumbers →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.schemeHom = specMapOfRingHom z ≫ hasCompatibleGaloisLift C.θ → (GeometricBaseChange.ext h e rfl rfl P).schemeHom = specMapOfRingHom w ≫ j ≫ GeometricBaseChange.pointMapMorphism h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ GeometricBaseChange.pointMapMorphism h) (pullback.hom_ext ?_ ?_)
    · rw [GeometricBaseChange.point_lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← specMap_comp3, h3]
      exact congrArg (specMapOfRingHom · ≫ _) (RingHom.ext h1).symm
    · rw [GeometricBaseChange.point_lift_snd, Category.assoc, pullback.lift_snd, ← specMap_comp3]
      exact congrArg specMapOfRingHom (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (specMapOfRingHom (productMap ((Algebra.ofId K AlgNumbers).comp C.o) (AlgHom.id K AlgNumbers)).toRingHom ≫
      j ≫ GeometricBaseChange.pointMapMorphism h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id AlgNumbers) 0 _ ((Algebra.ofId K AlgNumbers).comp C.o).toRingHom (by simp) (by simp)
      (congrArg hasCompatibleGaloisLift C.one_eq_translate_comp), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (CoordinateFamily.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (specMapOfRingHom e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    exists_section_deriv_coefficients (combination_tensor_base_change C.o fun a => derivation_span_of_standard_etale (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K AlgNumbers), ?_⟩
  rintro e _ _ rfl rfl u v hu hHolo z
  obtain ⟨L, M, l1, hLSpec, hRest⟩ := hc _ _ u (holomorphic_at_identity_of_exp hu)
  obtain rfl := hu.deriv.unique hLSpec
  obtain ⟨-, c2⟩ := det_unit_and_eq_inv_mul_vec hRest
  obtain ⟨Z, z0, hZSpec, hZDiff, hZRest⟩ := C.exists_differentiable_chart_lift (holomorphic_at_identity_of_exp hu)
  obtain ⟨Y, hYTensorOne, y2⟩ : ∃ Y : _ → C.S ⊗[K] AlgNumbers →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K AlgNumbers)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, hZSpec x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have hYTensor : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← hYTensorOne, ← y2 x, ← map_mul]
    simp
  have hDiff : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [hYTensor] using (hZDiff a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have hYZero : Y 0 = e.comp (productMap ((Algebra.ofId K AlgNumbers).comp C.o) (AlgHom.id K AlgNumbers)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hYTensor, z0]
      | add a b h k => simp only [map_add, h, k]
  have hEventually : ∀ᶠ x in 𝓝 0, (((GeometricBaseChange.ext h e rfl rfl).comp u) x).schemeHom = specMapOfRingHom (Y x) ≫ j ≫ GeometricBaseChange.pointMapMorphism h :=
    hZRest.mono fun x hx => key e _ _ _ (hYTensorOne x) (y2 x) hx
  have hw : IsHolomorphicAtIdentity ((GeometricBaseChange.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨hFirst, hSecond⟩ := eventually_mem_and_eval_diff_at_zero _ hDiff (hEventually.self_of_nhds ▸ hs) s
    exact ⟨(hFirst.and hEventually).mono fun x hx => hx.2 ▸ hx.1,
      hSecond.congr_of_eventuallyEq (hEventually.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.holomorphic _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact hHolo.mem)).2.hasFDerivAt
  refine ((ComplexUniformization.reduction_main hHolo).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (hZRest.mono fun x hx => by simp only [hx, C.eval_coordinate_section])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (hEventually.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y hYZero y2 hDiff, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, hYTensorOne, ← k, EtaleIdentityChart.t]

theorem linearMap_eq_zero_of_torsion {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : Coordinates5.HasDiscreteKernel u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end diagonalEqualizer.FixingAutomorphisms
