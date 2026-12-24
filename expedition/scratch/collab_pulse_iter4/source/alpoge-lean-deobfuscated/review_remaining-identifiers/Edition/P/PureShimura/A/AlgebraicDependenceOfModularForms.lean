/- Reading edition
Shows coefficient spaces of forms are closed under powers and linear combinations, then
produces nonzero polynomials of bounded degree annihilating a form over generating
sections, bounding minimal polynomial degree.
-/

import P.PureShimura.I.IntegralExtensionsOfSections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int IsNondegenerate2 isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData ExpansionTermIndex CoordinateRankEmbedding norm2 IsReduced2 approxClosure IsTrivialOn isLieEmbeddingWithBasepoint IsGenericPair reindexRat realSquareMatrix hasBoundedDenominator)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open Siegel2.FrobeniusProjectiveFiltration
variable {D : Datum2} {w k c δ Y : ℕ} {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} {f g : Vec2 D.n ℝ → ℂ} {Γ : Subgroup (IntGL D.n)}
abbrev HasBoundedProjectiveCoords (D : Datum2) := MvPolynomial (Fin (domainComplexDimension D + 1)) ℂ

theorem exists_finset_coset_reps {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem coefficientSpace_mul {k' : ℕ} (a : coefficientSpace D Γ 1 k f) (b : coefficientSpace D Γ 1 k' g) : coefficientSpace D Γ 1 (k + k') fun x => f x * g x :=
  mem_coefficientSpace_iff2.2 ⟨(relMatrix D).mul_mem (mem_coefficientSpace_iff2.1 a).1 (mem_coefficientSpace_iff2.1 b).1, fun γ i y m => by
    simp only [(mem_coefficientSpace_iff2.1 a).2 γ i y m, (mem_coefficientSpace_iff2.1 b).2 γ i y m]; ring⟩
theorem pow_mem_coefficientSpace (a : coefficientSpace D Γ 1 k f) (n : ℕ) : coefficientSpace D Γ 1 (n * k) fun x => f x ^ n :=
  mem_coefficientSpace_iff2.2 ⟨(relMatrix D).pow_mem (mem_coefficientSpace_iff2.1 a).1 n, fun γ i y m => by simp only [(mem_coefficientSpace_iff2.1 a).2 γ i y m]; ring⟩
theorem sum_mem_coefficientSpace {ι : Type} [Fintype ι] {F : ι → Vec2 D.n ℝ → ℂ} (a : ∀ i, coefficientSpace D Γ 1 k (F i)) (u : ι → ℂ) :
    coefficientSpace D Γ 1 k fun x => ∑ i, u i * F i x :=
  mem_coefficientSpace_iff2.2 ⟨adjustedPlaceLogSum _ fun i => (relMatrix D).smul_mem (mem_coefficientSpace_iff2.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (mem_coefficientSpace_iff2.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem mem_of_level_three_form (l : Γ ≤ D.level2 3) (h : D.IsAutomorphicForm 3 k f) : coefficientSpace D Γ 1 k f := mem_coefficientSpace_iff2.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem certificate_eq_of_coset (cn : ProjectiveThetaImageInvariance) (l : Γ ≤ D.level2 3) (a : coefficientSpace D Γ 1 k f) {γ β : IntGL D.n} (i : β ∈ D.level2 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    EntrywiseAnalyticAt.certificateBoxes D γ k f x = EntrywiseAnalyticAt.certificateBoxes D β k f x := by
  have m' := arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) m
  rw [← inv_mul_cancel_right γ β, ← scaleFactor5.K.intSlash_slash_eq_slash_mul cn _ i m, EntrywiseAnalyticAt.certificateBoxes, EntrywiseAnalyticAt.certificateBoxes, EntrywiseAnalyticAt.certificateBoxes, (mem_coefficientSpace_iff2.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (l q)) m').1)]

theorem exists_annihilating_polynomial2 (fs : ∀ i, D.IsAutomorphicForm 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, D.IsAutomorphicForm 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * domainComplexDimension D + 1))
    (hδ : δ = C * (w * (c + domainComplexDimension D) + 1) ^ (2 * domainComplexDimension D + 1)) (h : D.IsAutomorphicForm 3 (w * c) f) : ∃ P : Polynomial (HasBoundedProjectiveCoords D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (domainComplexDimension D) → Fin (δ + 1)) → Fin (domainComplexDimension D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + domainComplexDimension D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have hDegreeEq : ∀ α, (t α).degree + c * α.1 = (c + domainComplexDimension D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + domainComplexDimension D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← hDegreeEq ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact homogeneous_mul (homogeneous_coefficients_eval fs (hm _ 1)) (automorphic_pow h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + domainComplexDimension D) * δ) + 1 ≤ (w * (c + domainComplexDimension D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + domainComplexDimension D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ domainComplexDimension D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * domainComplexDimension D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + domainComplexDimension D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, TranscendenceData.toFiltration_smul2 (hm α _), ← hDegreeEq α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (HasBoundedProjectiveCoords D) B] [IsScalarTower ℂ (HasBoundedProjectiveCoords D) B] [Algebra.IsIntegral (HasBoundedProjectiveCoords D) B]
  [FaithfulSMul (HasBoundedProjectiveCoords D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (HasBoundedProjectiveCoords D) B Q) = eval (t ^ w • s x) Q) (w0 : 0 < w)
  (e3 : ∀ k f, coefficientSpace D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : GradingRep D Γ Y)
include e2 in
theorem eval_aeval_homogeneous {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (HasBoundedProjectiveCoords D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 w0 e3 l
theorem eval2 (hSeparating3 : ∀ y ∈ D.X, ∃ f, D.IsAutomorphicForm 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, Siegel2.NonzeroScalarProportional (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.level2 3, x = act2 γ y)
    (re : ∀ f, D.IsAutomorphicForm 3 (w * c) f → ∃ P : Polynomial (HasBoundedProjectiveCoords D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (domainComplexDimension D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.level2 3, (x b).1 = act2 γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 hCombined3 using fun a : T => hSeparating3 _ (x a).2
  have o := mem_coefficientSpace_iff2.1 (sum_mem_coefficientSpace (fun a => mem_of_level_three_form le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := e3 _ _ (mem_of_level_three_form l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (HasBoundedProjectiveCoords D)) b
  refine (Finset.card_le_card (t := ((minpoly (HasBoundedProjectiveCoords D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (eval_aeval_homogeneous (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) w0
  have := eval_aeval_homogeneous (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (HasBoundedProjectiveCoords D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((hCombined3 a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem minpoly_degree_le_mul (lv : F.CanonicalHeights2) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) (fs : ∀ i, D.IsAutomorphicForm 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.level2 3, (x b).1 = act2 γ (x a) → b = a) → T.card ≤ δ) (a : coefficientSpace D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (HasBoundedProjectiveCoords D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := hDistLe6 D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, HasLocalProductExpansion.LaurentPoly D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => e3 _ _ (mem_of_level_three_form l.1 (automorphic_of_tuple_coord wt i))
  have hEvAeval : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (map_aeval14 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := exists_finset_coset_reps l.2.1
  have a' : coefficientSpace D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact coefficientSpace_mul a (pow_mem_coefficientSpace (mem_of_level_three_form l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := hyPolar D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (EntrywiseAnalyticAt.certificateBoxes D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((automorphic_forms_closure_holds cn height_bound_of_offdiag lv D).2.2 β _ _
      (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (d2 β q))).1 (mem_coefficientSpace_iff2.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((scaleFactor5.K.intSlash_slash_eq_slash_mul cn β i x.2).trans (certificate_eq_of_coset cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := eval_homogeneous_scaling (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have hStep16 : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (HasBoundedProjectiveCoords D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => hEvAeval Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (certificate_eq_of_coset cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from cast_integral_matrix_one, matrixPointMap_one cn x.2, one_pow, div_one]
  choose Q cartanForm_map_one complement_mul_add using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact homogeneous_mul (automorphic_pow (fs 0) _) (fs i))
  have hQSpec : ∀ i, algebraMap (HasBoundedProjectiveCoords D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, hEvAeval, TranscendenceData.toFiltration_smul2 (cartanForm_map_one i), ← complement_mul_add i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.ratIndicator _ base_point_mem_domain
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ base_point_mem_domain)
  obtain ⟨v, S, s1, s2⟩ := bilin_reduction (e := domainComplexDimension D) b (h := algebraMap (HasBoundedProjectiveCoords D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := hEvAeval (.X i₀ * ∏ i ∈ T, .X i) ⟨_, base_point_mem_domain⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.level2 3, a = u ^ k * EntrywiseAnalyticAt.certificateBoxes D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (map_aeval14 ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [hEvAeval, TranscendenceData.toFiltration_smul2 q, z x x.2, mul_zero, map_zero], map_zero])
    have hPsiAeval : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (map_aeval14 ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have hVScale : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (hQSpec i)
      rw [c, hPsiAeval, TranscendenceData.toFiltration_smul2 (cartanForm_map_one i), ← complement_mul_add i x m] at this
      simpa using this
    have hMuPowNeZero : μ ^ w ≠ 0 := left_ne_zero_of_mul ((hVScale 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ hStep16).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext hPsiAeval, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ hMuPowNeZero)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ hMuPowNeZero), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← hVScale, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (act2 β x) * s (act2 β x) 0 ^ (k₀ * k) / D.idx5 (domainActionMatrix D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (act2 β x) 0 = D.idx5 (domainActionMatrix D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ hMuPowNeZero), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (act2 β x) / D.idx5 (domainActionMatrix D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, base_point_mem_domain⟩⟩
  choose! x u v0 hWitness γ g1 g2 using key
  have hOrbitEq : ∀ y y', orbitSet (D.level2 3) {y'} = orbitSet (D.level2 3) {y} → ∃ γ ∈ D.level2 3, y' = act2 γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (PrimeFiltrationFamily.subset_arithmetic_saturation _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, hImageEq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => orbitSet (D.level2 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => orbitSet (D.level2 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => orbitSet (D.level2 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * EntrywiseAnalyticAt.certificateBoxes D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (hImageEq ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [hWitness a (t1 m), z, zero_smul]; rfl), hWitness a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := hOrbitEq _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (hWitness a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (hWitness a₁ m₁) 0
    rw [e, show s (act2 β (x a₀)) 0 = D.idx5 (domainActionMatrix D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← certificate_eq_of_coset cn l.1 a (d2 _ q') r (x a₀).2, ← scaleFactor5.K.intSlash_slash_eq_slash_mul cn _ i (x a₀).2, EntrywiseAnalyticAt.certificateBoxes, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, arithmeticAction_mul_apply]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← arithmeticAction_mul_apply, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) (hDistLe6 : ThetaBaseExistence) (bp : finiteCover) (fs : ModularFunctionBounds.LinearProjectiveEmbedding) (hSeparating3 : DerivationFromBoundedRelations)
    (d0 : formDimensionSquareBound) (h0 : E.GlobalSections2) : coordinateDependenceTransfer := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := hSeparating3 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : encodedChartWitness fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f hFCondition hn hInputProperties l a li => ?_⟩
  obtain ⟨w, r, w0, hRCondition, z, f₁, b₁⟩ := H₁ D X hn hFCondition hInputProperties.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, hSConstruction, hSProperty⟩ := exists_integral_generating_sections lv fs three_pos dvd_rfl w0 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, e3⟩ := exists_integral_extension_eval overflow_le_bucket_capacity w0 (fun i => (s1 i).1) s2
  replace e3 := fun k f (q : coefficientSpace D Γ 1 k f) => e3 k f (mem_coefficientSpace_iff2.1 q).1 (hSConstruction Γ Y k _ l (pow_mem_coefficientSpace q w))
  have dg := fun f => @minpoly_degree_le_mul D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 w0 e3 l lv cn height_bound_of_offdiag hDistLe6 hyPolar s1 (eval2 e1 e2 w0 e3 l (c := c₂) (fun y m =>
    (H₂ D X hn hFCondition hInputProperties.2.2.2.2.1 3 w s three_pos dvd_rfl w0 s1 (fun k f => hSProperty 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((relMatrix D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => exists_annihilating_polynomial2 s1 (fun k j f => H₃ D ι X k j f hFCondition hn hInputProperties) rfl)
  have en : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | hJCastNonneg
  · exact Nat.zero_le _
  have a' : ∀ i, coefficientSpace D Γ 1 (w * k) fun x => f i x * f ⟨0, hJCastNonneg⟩ x ^ (w - 1) := fun i => by
    rw [mul_eq_add_pred_mul w0]; exact coefficientSpace_mul (a i) (pow_mem_coefficientSpace (a _) _)
  choose b hb using fun i => e3 _ _ (a' i)
  have hEvalLinearCombination : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, hJCastNonneg⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (hRankLe3 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity _ (mem_coefficientSpace_iff2.1 (sum_mem_coefficientSpace a u)).1 _ (mem_coefficientSpace_iff2.1 (pow_mem_coefficientSpace (a ⟨0, hJCastNonneg⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (hEvalLinearCombination u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, hJCastNonneg⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sum_mem_coefficientSpace a' u) (hEvalLinearCombination u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (hRCondition.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, hStep16⟩ := hSConstruction Γ Y k _ l (sum_mem_coefficientSpace a' u)
  have := e1 _ 0 fun x t => (eval_aeval_homogeneous (f := fun x => ∑ i, u i * (f i x * f ⟨0, hJCastNonneg⟩ x ^ (w - 1))) e2 (hEvalLinearCombination u) P x t).trans
    ((eval_homogeneous_scaling (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (hStep16 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end PureShimura2.SubdataAndModularForms.J
