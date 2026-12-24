/- Reading edition
Proves coordinate uniqueness, holomorphicity, and lattice countability for complex torus
uniformizations of abelian varieties, lifts uniformizations linearly to exponential maps
to identify dimensions, and characterizes algebraic points and Galois action via
projective coordinates.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.S.SchemeSectionEvalAndCoords
import P.AdditionalResults.M.MultihomogeneousPolynomialEval
import P.AdditionalResults.U.UniformizationAndLatticeConsequences
import P.AdditionalResults.S.SpectrumCompositionAndPointStructure
import P.AdditionalResults.P.PointBaseChangeAndTorsionLifting

namespace Torsion5

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AbelianVarietyArithmetic Hypotheses
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : AlgNumbers →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {c : ProjectiveCoordCover A.X ι} {c' : ProjectiveCoordCover B.X κ}
  {u : E →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} {u' : E' →+ CoordinateFamily B (e.comp (algebraMap F AlgNumbers))}
set_option linter.unusedSectionVars false
namespace IsLevelStructure

open Filter Topology

theorem coords_ne_zero {σ : K →+* ℂ} {P : CoordinateFamily A σ} {x : ι → ℂ} (h : c.FieldInequalityAt P.schemeHom x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem eq_iff_exists_smul_coords {σ : K →+* ℂ} {P Q : CoordinateFamily A σ} {x y : ι → ℂ} (h : c.FieldInequalityAt P.schemeHom x) (k : c.FieldInequalityAt Q.schemeHom y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => coords_ne_zero h (by rw [e, z, zero_smul])
    exact CoordinateFamily.ext (congrArg (·.left) (ProjectiveCoordCover.FieldInequalityAt.ext c (P := P.hom) (Q := Q.hom) h
      ((ProjectiveCoordCover.FieldInequalityAt.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem optionVariable {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = specMap2 Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem holomorphic (h : ThetaCoordinateProperties e Λ f) (k : ProjectiveUniformization e A c Λ f u) : ComplexUniformization.IsHolomorphicAtIdentity u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).schemeHom ⁻¹ᵁ c.U j := fun z hz =>
    (ProjectiveCoordCover.FieldInequalityAt.chart2 c (k.co z) j).1.2 hz.isUnit
  choose Z hzMem14 hMulVec8 using fun z hz => optionVariable (c.isAffineOpen_chart j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).schemeHom (c.U j) s) ∧
      (u z).schemeHom = specMap2 (Z' z) ≫ (c.isAffineOpen_chart j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨hzMem14 z hz, hMulVec8 z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K AlgNumbers))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (ComplexUniformization.differentiable_at_zero_div (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(ProjectiveCoordCover.FieldInequalityAt.chart2 c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨hEvMem, hEvalDiff⟩ := ComplexUniformization.eventually_mem_and_eval_diff_at_zero (c.isAffineOpen_chart j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(hEvMem.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    hEvalDiff.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem left_independent_input_proof {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem jet_block_map_eq_top {G : Type} [AddCommGroup G] {v : E' →+ G} (hWitness : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := left_independent_input_proof (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem countable_lattice (h : ThetaCoordinateProperties e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.exists_standard_lattice_form
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem exists_surjective_linear_lift {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ CoordinateFamily A σ} (hWitness : IsNormalizedExponential t v) {w : E →+ CoordinateFamily A σ} (hw : ComplexUniformization.IsHolomorphicAtIdentity w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (ComplexUniformization.reduction_main hWitness).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.holomorphic _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact hWitness.mem)).2.hasFDerivAt)
  have := (ComplexUniformization.reduction_main hWitness).1.1
  exact ⟨_, jet_block_map_eq_top (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem exists_differential_equiv_rat (h : ThetaCoordinateProperties e Λ f) (k : ProjectiveUniformization e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} (hWitness : IsNormalizedExponential t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := exists_surjective_linear_lift hWitness (holomorphic h k) k.surj
  have := countable_lattice h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := left_independent_input_proof (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end IsLevelStructure

open IsLevelStructure

theorem map_injective_of_injective2 (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) :
    Function.Injective fun P : GeometricPoint2 A => CoordinateFamily.map A e rfl P :=
  map_injective_of_field A e rfl

theorem ProjectiveUniformization.exists_geometric_point_iff_algebraic_coords (k : ProjectiveUniformization e A c Λ f u) (z : E) : (∃ P : GeometricPoint2 A, CoordinateFamily.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → AlgNumbers), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.exists_coords_of_local_ring P.schemeHom
    obtain ⟨a, ha⟩ := (eq_iff_exists_smul_coords (k.co z) (Q := CoordinateFamily.map A e rfl P) (ProjectiveCoordCover.FieldInequalityAt.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => coords_ne_zero (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (algebraMap K AlgNumbers) e (P := (u z).hom) (x := y)
      ((ProjectiveCoordCover.FieldInequalityAt.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, CoordinateFamily.ext h2⟩

theorem ProjectiveUniformization.is_galois_of_algebraic_alg_closed (k : ProjectiveUniformization e A c Λ f u) {g : absoluteGaloisGroup K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : GeometricPoint2 A} {z : E} (hP : CoordinateFamily.map A e rfl P = u z) (w : E) :
    CoordinateFamily.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine eq_iff_exists_smul_coords ?_ (k.co w)
  have := ProjectiveCoordCover.FieldInequalityAt.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, map_point_morphism, ← Category.assoc, PointMorphisms.specMap_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : AlgNumbers →+* AlgNumbers) from RingHom.ext hσ, ← PointMorphisms.specMap_comp,
    Category.assoc] at this
  exact this

theorem ProjectiveUniformization.dim (h : ThetaCoordinateProperties e Λ f) (k : ProjectiveUniformization e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := exists_uniformization_coordinates K A
  obtain ⟨v, hWitness⟩ := a.exp (e.comp (algebraMap K AlgNumbers))
  obtain ⟨M, -⟩ := exists_differential_equiv_rat h k hWitness
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem ProjectiveUniformization.exp (h : ThetaCoordinateProperties e Λ f) (k : ProjectiveUniformization e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} (hw : IsNormalizedExponential t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := exists_uniformization_coordinates K A
  obtain ⟨v, hWitness⟩ := a.exp (e.comp (algebraMap K AlgNumbers))
  obtain ⟨M, hM⟩ := exists_differential_equiv_rat h k hWitness
  obtain ⟨N, h1, h2⟩ := exists_surjective_linear_lift hWitness (ComplexUniformization.holomorphic_at_identity_of_exp hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end Torsion5
