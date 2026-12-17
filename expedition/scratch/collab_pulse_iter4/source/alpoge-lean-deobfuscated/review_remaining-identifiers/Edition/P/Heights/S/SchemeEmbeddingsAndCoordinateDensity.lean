/- Reading edition
Reindexes scheme charts into a finite embedding, compares geometric coordinates up to
scalar, and derives density of scheme points from a coordinate closure hypothesis.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.P.ProjectiveChartEvaluationAndDescent
import P.Heights.P.ProjectiveGroupActionsAndDifferenceLaws
import P.AdditionalResults.S.SchemeSectionEvalAndCoords
import P.AdditionalResults.A.AbelianVarietyFromGaloisPoints
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.CoordIndex
open CategoryTheory AlgebraicGeometry AbelianVarietyArithmetic Torsion5 Additive
open ArithmeticCore.AbelianHeights2 (AbelianVariety2)
open ArithmeticCore.AbelianHeights2.AbelianVariety2 (sectionValue2)
theorem sectionValues {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : sectionValue2 P U s = Hypotheses.ev P U s := rfl
variable {K : Ground2} {A : AbelianVariety2 K} {ι G : Type} (c : ProjectiveCoordCover A.toOver ι)
theorem chart_values_represent_point {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.FieldInequalityAt P fun i => Hypotheses.ev P (c.U j) (c.t j i) :=
  have o : Hypotheses.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← sectionValues, RepresentsEmbeddingCoordinates.section_value_eq_ev_of_mem P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * Hypotheses.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def copyIndex {m : ℕ} (σ : Fin m ≃ ι) : ImportedEmbedding A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => Hypotheses.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => Hypotheses.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact ProjectiveCoordCover.FieldInequalityAt.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (chart_values_represent_point c h) ((congrArg (c.FieldInequalityAt (toMul P').left) w).mpr (chart_values_represent_point c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : GeometricPoint2 A ≃+ G) (co : ∀ P : GeometricPoint2 A, c.FieldInequalityAt P.schemeHom (x (θ P)))
include co
theorem proportional_of_representsEmbeddingCoordinates {m : ℕ} (σ : Fin m ≃ ι) (y : GeometricPoint2 A → Fin m → Q) (hy : RepresentsEmbeddingCoordinates (copyIndex c σ) y) (P : GeometricPoint2 A) : NonzeroScalarProportional (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := ProjectiveCoordCover.FieldInequalityAt.chart2 (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem embed2 (a : G) (h : Corresponds K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, hYSpec, r, hRSpec, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (ProjectiveCoordCover.FieldInequalityAt.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r hRSpec)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, hYSpec i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (Hypotheses.CoordinateFamily.ext w)⟩
theorem den [Fintype ι] (S : Set (RationalPoints A)) (hS : ∀ b, b ∈ valClosure x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, IsDefinedOn P O := by
  obtain ⟨z, hZMem⟩ := n
  obtain ⟨j, hZInU⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, hBasicLe⟩ := (c.isAffineOpen_chart j).exists_basicOpen_le (V := O) ⟨z, hZMem⟩ hZInU
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := alg_closed_points_very_dense (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, hBasicLe⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := tripleForm (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : GeometricPoint2 A, q ⬝ᵥ tensorPower e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.schemeHom ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := ProjectiveCoordCover.FieldInequalityAt.chart2 (c := c) (co P) j
    have w : ⊤ ≤ P.schemeHom ⁻¹ᵁ c.U j → (q ⬝ᵥ tensorPower e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.schemeHom ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (SchemePointEval.preimage_basic_open_iff_is_unit m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (RepresentsEmbeddingCoordinates.mono P.schemeHom (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (RepresentsEmbeddingCoordinates.mem_up_iff2 P O).1 (RepresentsEmbeddingCoordinates.mono (up A P).schemeHom le ((key _).1 n))⟩
end CanonicalHeights2.P.CoordIndex

open CanonicalHeights2.P.CoordIndex in
theorem CanonicalHeights2.P.coord3 : CanonicalHeights2.AbelianVarietyOfProjectiveGroup := by
  intro k _ ι G _ _ x L hAddLaw iL inj hCompat hEmbed ex
  obtain ⟨_, scaleChain⟩ := act2 (L := L) hAddLaw.ne hAddLaw.add (AbelianVarietyArithmetic.absoluteGaloisGroup k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := Torsion5.GaloisProjVariety.exists_abelian_variety_of_sub_law (k := k) (x := x) ⟨⟨0⟩, hAddLaw.ne, fun a b r e => inj a b ⟨r, fun z => hAddLaw.ne a (by rw [e, z, zero_smul]), e⟩, scaleChain,
    fun y n h => (hCompat y n h).imp fun a u => u.imp fun _ v => v.2, hEmbed⟩ (exists_bihomogeneous_sub_law (L := L) hAddLaw.ne hAddLaw.add)
  let A : ArithmeticCore.AbelianHeights2.AbelianVariety2 k := ⟨X, g, p, i⟩
  exact ⟨A, copyIndex (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, proportional_of_representsEmbeddingCoordinates (A := A) c θ co _, embed2 (A := A) c θ co, den (A := A) c θ co⟩
