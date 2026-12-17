/- Reading edition
Proves transformation laws for differential basis changes, substitutions, jets, and
Wronskians, and establishes algebraicity of special-point theta and twisted-Wronskian
ratios via Galois equivariance.
-/

import P.PureShimura.A.AlgebraicityFromBoundedConjugates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.P
open Matrix Complex MvPolynomial HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing sameValueAt_trans sameValueAt_symm congr_refl2)
open PureShimura2.LinearGroup.FunctionalRelations (eval_mvPolynomial_mem)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock det_matrixBlock)
open Siegel2.F (AlgNumbers embed2)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : PointedDifferentialAlgebra A N) {ψ : A →ₐ[ℂ] A} {T T' P : SquareMatrix N ℂ}
def quarterMin (P : SquareMatrix N ℂ) : PointedDifferentialAlgebra A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem basis_change_deriv_apply (P : SquareMatrix N ℂ) (a : Fin N) (x : A) : (quarterMin R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def evalWronskianMatrix (f : Fin (N + 1) → A) : SquareMatrix (N + 1) ℂ := (R.cVar f).map R.ev
theorem ev_wronskian_det_eq (f : Fin (N + 1) → A) : R.ev (R.cVar f).det = (evalWronskianMatrix R f).det := R.ev.map_det _
theorem basis_change_wronskian_eq (P : SquareMatrix N ℂ) (f : Fin (N + 1) → A) : (quarterMin R P).cVar f = R.cVar f * (matrixBlock 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [PointedDifferentialAlgebra.cVar, matrixBlock, basis_change_deriv_apply, Algebra.smul_def, mul_comm]
theorem basis_change_wronskian_det (P : SquareMatrix N ℂ) (f : Fin (N + 1) → A) : ((quarterMin R P).cVar f).det = P.det • (R.cVar f).det := by
  rw [basis_change_wronskian_eq, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, det_matrixBlock, one_mul, Algebra.smul_def, mul_comm]
theorem basis_change_eval_wronskian (P : SquareMatrix N ℂ) (f : Fin (N + 1) → A) : evalWronskianMatrix (quarterMin R P) f = evalWronskianMatrix R f * matrixBlock 1 0 P := by
  rw [evalWronskianMatrix, basis_change_wronskian_eq, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem wronskian_smul2 (z : ℂ) (f : Fin (N + 1) → A) : (R.cVar fun i => z • f i) = z • R.cVar f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem exists_minor_basis (f : Fin (N + 1) → A) (g : A) : (R.cVar f).det * g = ∑ r, (R.cVar (Function.update f r g)).det * f r ∧
    ∀ a, (R.cVar f).det * R.d a g = ∑ r, (R.cVar (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.cVar f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.cVar f).updateRow r (Fin.cons g fun p => R.d p g) = R.cVar (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.cVar f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem jets_smul (z : ℂ) : ∀ w x, R.jets w (z • x) = z * R.jets w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.jets w) ((R.d a).map_smul z x)).trans (jets_smul z w _)
variable {R}
theorem sub_basis_change (h : R.Sub ψ T) (e : T * P = P * T') : (quarterMin R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [basis_change_deriv_apply, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem eval_wronskian_comp_sub (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (evalWronskianMatrix R fun i => ψ (f i)) = evalWronskianMatrix R f * matrixBlock 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [evalWronskianMatrix, PointedDifferentialAlgebra.cVar, matrixBlock, (h _).1, (h _).2, mul_comm]
theorem jet_comp_sub_diagonal {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.jets w (ψ x) = (w.map Λ).prod * R.jets w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [PointedDifferentialAlgebra.jets, PointedDifferentialAlgebra.jets, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      jets_smul, jet_comp_sub_diagonal h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem map_aeval14 {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ AlgNumbers), l n = 1 ∧
    (∀ x a, flagWeightsSatisfy a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map AlgNumbers.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, flagWeightsSatisfy (v i)) → eval v (map AlgNumbers.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton AlgNumbers ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton AlgNumbers n0)
  have m : ∀ x a, flagWeightsSatisfy a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, mem_algebraicNumbers_iff3.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (mem_algebraicNumbers_iff3.1 (prod_mem fun i _ => _root_.pow_mem (mem_algebraicNumbers_iff3.2 (h i)) _))]
  rfl

variable {D : Datum2} {C : D.ThetaFamilyData} (c : ThetaCoordinateChange D) {k k' M : ℕ} {α : SquareMatrix D.n ℚ} {x y : Vec2 D.n ℝ} {ζ z : ℂ}
  (a2 : Siegel2.F.GaloisTransitivity) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness)
  (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (sl : SL) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws)
include frameworkInput
include c overflow_le_bucket_capacity in
theorem den {f d : Vec2 D.n ℝ → ℂ} (a : f ∈ relMatrix D) (b : d ∈ relMatrix D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.IsSpecialPoint p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.IsSpecialPoint x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (continuousOn_of_holomorphic2 c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((frameworkInput D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩)) hx).resolve_right fun q => n (q y hy)
include a2 inertia_of_inputs pc hk
theorem isAlgebraic_of_galois_equivariant (p : 0 < M) (d : 3 ∣ M) (h : D.IsSpecialPoint x) (a : D.EquivariantBasisChanges D α) (Ψ : SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, flagWeightsSatisfy a → σ a = a) → C.GaloisCompatibleData σ x x' u → sameValueAt M (u M) 1 → D.EquivariantBasisChanges D β → 0 < M' →
    (∀ y y', C.IsConjugateAtLevel σ u M' y y' → ∃ v, C.GaloisCompatibleData σ (modularAction D α y) (modularAction D β y') v) → σ (Ψ α x) = Ψ β x') : flagWeightsSatisfy (Ψ α x) := by
  haveI : Countable (SquareMatrix D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine isAlgebraic_coe ((a2 AlgNumbers algebraicNumbers_countable4).2.1 _ (((Set.countable_univ.prod (frameworkInput D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (mem_algebraicNumbers_iff3.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (LinearGroup.correspondenceOfDatum C).tot M _ _ _ _ p d m _ (action_mem_domain a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (LinearGroup.correspondenceOfDatum C) (LinearGroup.correspondenceOfDatum C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (inertia_of_inputs D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (mem_algebraicNumbers_iff3.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem isAlgebraic_projectiveEmbedding (p : 0 < M) (d : 3 ∣ M) (h : D.IsSpecialPoint x) (a : D.EquivariantBasisChanges D α) (i j : Fin (C.r M)) : flagWeightsSatisfy (embed2 (C.θ M) i x j) :=
  isAlgebraic_of_galois_equivariant (C := C) a2 frameworkInput inertia_of_inputs pc hk p d h a (fun _ x => embed2 (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [embed2, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv overflow_le_bucket_capacity wo wz disjoint_center in
theorem exists_homogeneous_form (p : 0 < M) (d : 3 ∣ M) (w : HasLocalProductExpansion.LaurentPoly D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, flagWeightsSatisfy (Q.coeff ν)) ∧
      ∀ y ∈ D.X, chartJetDet c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, hz, -, z0, H⟩ := exists_integral_generator_scaling C c a2 overflow_le_bucket_capacity wo wz disjoint_center p d w
  obtain ⟨l, Λ, l1, hlSpec, hLambda⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (D.level2 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have hFin := automorphic_pow (automorphic_wronskian c wo (F := automorphyFactor4 C M ∘ I) fun _ => automorphic_of_tuple_coord w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 hFin
  obtain ⟨i, hi⟩ : ∃ i, automorphyFactor4 C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ base_point_mem_domain)
  refine ⟨_, (hLambda R).1 _ r1, fun ν => by rw [coeff_map]; exact mem_algebraicNumbers_iff3.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c overflow_le_bucket_capacity frameworkInput (f := fun x => chartJetDet c (automorphyFactor4 C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map AlgNumbers.subtype (Λ R))) (d := automorphyFactor4 C M i)
      (sub_mem hFin.1 ((relMatrix D).smul_mem (eval_mvPolynomial_mem (C.base M p d).1.holomorphic _) z⁻¹)) (automorphic_of_tuple_coord w i).1 base_point_mem_domain hi (fun x h n => ?_) y hy)⟩
  have al := isAlgebraic_of_galois_equivariant (C := C) a2 frameworkInput inertia_of_inputs pc hk p d h o (fun _ x => z * chartJetDet c (automorphyFactor4 C M ∘ I) x ^ k / automorphyFactor4 C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (hz.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • embed2 (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : chartJetDet c (automorphyFactor4 C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (TranscendenceData.toFiltration_smul2 q _ _)
  rw [e1, hs _ r1, mul_div_assoc, automorphyFactor4, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := hlSpec z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((hLambda R).1 _ r1), (hLambda R).2 _ (isAlgebraic_projectiveEmbedding a2 frameworkInput inertia_of_inputs pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def logHeight2 (α : SquareMatrix D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → Vec2 D.n ℝ → ℂ := Sum.elim (exceptionRateNNReal C) fun i => exists_lattice_matrix_factorization α k (exceptionRateNNReal C i)
variable (C k M) in
def twistedBlock (α : SquareMatrix D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : Vec2 D.n ℝ) : ℂ := automorphyFactor4 C M p.1 x * logHeight2 C k α p.2 x
theorem isAlgebraic_special_section_ratios (g : ConjugationCompatible C c k ζ z) (h : D.IsSpecialPoint x) (a : D.EquivariantBasisChanges D α) (i : Fin (C.r 3)) : (∀ j, flagWeightsSatisfy (logHeight2 C k α j x / exceptionRateNNReal C i x)) ∧
    ∀ j, flagWeightsSatisfy (z * wronskianProductTerm C c k α j x / exceptionRateNNReal C i x ^ ((c.N + 1) * k + 1)) := by
  have az : flagWeightsSatisfy ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => isAlgebraic_of_galois_equivariant (C := C) a2 frameworkInput inertia_of_inputs pc hk three_pos dvd_rfl h a (fun α x => logHeight2 C k α j x / exceptionRateNNReal C i x) ?_, fun j =>
    isAlgebraic_of_galois_equivariant (C := C) a2 frameworkInput inertia_of_inputs pc hk three_pos dvd_rfl h a (fun α x => z * wronskianProductTerm C c k α j x / exceptionRateNNReal C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, congr_refl2⟩
  · have : logHeight2 C k β j x' = s * σ (logHeight2 C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit frameworkInput a2 inertia_of_inputs pc hk in
include hc ce cn in
theorem wronskian_product_left_factor (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (w' : HasLocalProductExpansion.LaurentPoly D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    chartJetDet c (twistedBlock C k M α ∘ fun r => (t, .inl (I r))) x = automorphyFactor4 C M t x ^ (c.N + 1) * chartJetDet c (automorphyFactor4 C 3 ∘ I) x :=
  wronskian_mul c hc ce cn (F := automorphyFactor4 C 3 ∘ I) hx (automorphic_of_tuple_coord w' t).1.1 fun _ => (automorphic_of_tuple_coord w _).1.1
include hc ce cn lv wo wz disjoint_center sl
theorem isAlgebraic_special_wronskian_ratio (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : HasLocalProductExpansion.LaurentPoly D M (C.θ M) k') (g : ConjugationCompatible C c k ζ z) (h : D.IsSpecialPoint x)
    (a : D.EquivariantBasisChanges D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    flagWeightsSatisfy (chartJetDet c (twistedBlock C k M α ∘ J) x / chartJetDet c (twistedBlock C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine isAlgebraic_of_galois_equivariant (C := C) a2 frameworkInput inertia_of_inputs pc hk p d h a (fun α x => chartJetDet c (twistedBlock C k M α ∘ J) x / chartJetDet c (twistedBlock C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := exists_level_wronskian_automorphic c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := exists_level_wronskian_automorphic c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have hDvd : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => homogeneousCoeffs_of_level_dvd lv d₃ (automorphic_of_tuple_coord w i)
  have E := disjoint_center D C c σ x x' u _ (k' + k) _ (twistedBlock C k M α) (twistedBlock C k M β) p₃ d₃ m (fun q => ⟨homogeneous_mul (homogeneousCoeffs_of_level_dvd lv hDvd (automorphic_of_tuple_coord w' _))
    (Sum.rec (motive := fun j => D.IsAutomorphicForm _ k (logHeight2 C k α j)) f₀ (fun i => homogeneousCoeffs_of_level_dvd lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    homogeneous_mul (homogeneousCoeffs_of_level_dvd lv hDvd (automorphic_of_tuple_coord w' _)) (Sum.rec (motive := fun j => D.IsAutomorphicForm _ k (logHeight2 C k β j)) f₀
      (fun i => homogeneousCoeffs_of_level_dvd lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have hP := ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := hP M hDvd
      obtain ⟨s, r, q⟩ := degree_scaleCols_le C c wz disjoint_center p d w' e' ⟨v, m₁, sameValueAt_trans g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (hP M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : logHeight2 C k β j.2 y' = s' * σ (logHeight2 C k α j.2 y) := Sum.rec (motive := fun j => logHeight2 C k β j y' = s' * σ (logHeight2 C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, twistedBlock, twistedBlock, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := degree_scaleCols_le C c wz disjoint_center p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, hR, -, q'⟩ := degree_scaleCols_le C c wz disjoint_center three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : chartJetDet c (twistedBlock C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (chartJetDet c (twistedBlock C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [wronskian_product_left_factor c hc ce cn w w' t I h.1, wronskian_product_left_factor c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : chartJetDet c (twistedBlock C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [eq_mul_conj_of_cross_ratio E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) hR), map_div₀]

end PureShimura2.heightSubmodule.P
