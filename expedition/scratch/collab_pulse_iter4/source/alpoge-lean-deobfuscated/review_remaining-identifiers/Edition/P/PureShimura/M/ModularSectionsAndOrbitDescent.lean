/- Reading edition
Develops weighted invariant sections for congruence subgroups, slash actions, coset traces
and orbit vanishing, and transfers dependence bounds from finite unions of translates to
subgroup sections.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.PureShimura.D.DimensionBoundsForFunctionSpaces
import P.PureShimura.P.ProjectiveThetaClosurePoints
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open MvPolynomial hiding funext
open Matrix Complex PureShimura2.Z.logT PureShimura2.scaleFactor5.K
open PureShimura2.L (hgZero2 cast_integral_matrix_mul cayley_param_bijection lie_domain_chart_structure canonical_heights_holds3 ratMatrixToReal_mul)
open PureShimura2.LinearGroup (roundedWeight_le_scaled arithmetic_action_inv_apply2 sameValueAt_mul2 congr_refl2 congr_iff_reduce_eq2)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mul_apply arithmeticAction_one_apply)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.scaleFactor5 (certificateBoxes)
open Siegel2.F (coordForm embed2)
variable {D : Datum2} {Γ Γ' : Subgroup (IntGL D.n)} {M N k j : ℕ} {f : Vec2 D.n ℝ → ℂ} {g g' : SquareMatrix D.n ℝ} {β γ δ : IntGL D.n}
  {x y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {B : Set (Vec2 D.n ℝ)}

theorem inducedMap (D : Datum2) (Γ : Subgroup (IntGL D.n)) : IsGradedFunctionAlgebra (modularFormSet D Γ) :=
  ⟨fun c => ⟨(relMatrix D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(relMatrix D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(relMatrix D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(relMatrix D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem weighted_sections_antitone (h : Γ ≤ Γ') : modularFormSet D Γ' k ⊆ modularFormSet D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem exists_graded_framework {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, GradedFunctionFramework D.X θ 𝒯 (modularFormSet D (D.level2 M)) k₀ :=
  h.full.imp fun k a => ⟨inducedMap _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem irreducible_of_analyticallyIrreducible (h : D.IsAnalyticallyIrreducible B) (n : B.Nonempty) : IsIntegralZeroSet (modularFormSet D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem mem_orbit_self2 (h : y ∈ B) : y ∈ orbitSet Γ B := ⟨1, one_mem _, y, h, (arithmeticAction_one_apply y).symm⟩
theorem self_mem_slice (h : y ∈ D.X) : y ∈ D.subspaceSlice U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem vanish_on_orbit2 (h : f ∈ modularFormSet D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ orbitSet Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem mem_level_one3 (h : γ ∈ D.level2 M) : γ ∈ D.level2 1 := roundedWeight_le_scaled (one_dvd M) h
theorem conj_mem_principal (b : β ∈ D.level2 N) (h : γ ∈ D.level2 M) : β * γ * β⁻¹ ∈ D.level2 M :=
  (mul_inv_mem_iff_congr (mul_mem (mem_level_one3 b) (mem_level_one3 h)) (mem_level_one3 b)).2 (by simpa only [mul_one, Units.val_mul] using sameValueAt_mul2 (congr_refl2 (A := β.1)) (congr_one_of_mem_congruence h))
theorem eq_of_action_eq (h : γ ∈ D.level2 3) (h' : δ ∈ D.level2 3) (m : y ∈ D.X) (e : act2 γ y = act2 δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion canonical_heights_holds3 dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [arithmeticAction_mul_apply, ← e, arithmetic_action_inv_apply2])))
theorem exists_finite_coset_representatives3 (M0 : 0 < M) (h : D.level2 M ≤ Γ) (h' : Γ' ≤ D.level2 N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → IntGL D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((mul_inv_mem_iff_congr (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (congr_iff_reduce_eq2.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem exists_separating_section (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (h : D.TorsionMatrixCompatibility U x) (m : y ∈ D.X) (n : y ∉ orbitSet (D.level2 M) (D.subspaceSlice U x)) :
    ∃ j, ∃ f ∈ modularFormSet D (D.level2 M) j, (∀ z ∈ orbitSet (D.level2 M) (D.subspaceSlice U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := hDistLe6 D M M0 hCubeMul
  obtain ⟨K, G⟩ := exists_graded_framework b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (closed_iff.1 (al D M _ θ 𝒯 M0 hCubeMul b U x h).1.1).2 y m n
  exact ⟨_, _, doubleCoverPoly G.inducedMap G.hFinMod.2.2 p, a⟩
theorem slotDegree (b : β ∈ D.level2 N) (h : D.TorsionMatrixCompatibility U x) : ∃ U', D.TorsionMatrixCompatibility U' (act2 β x) ∧ act2 β '' D.subspaceSlice U x = D.subspaceSlice U' (act2 β x) := by
  have := L.lie_domain_transport_by_isomorphism2 D D _ U x (basisChange_of_mem_congruence b) h
  rw [show realMatrix (castMap2 β) *ᵥ x = act2 β x from actOn_intCast_eq_arithmeticAction β x, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at this
  exact ⟨_, this.1, this.2.1⟩

theorem algebraicIndependent_of_no_relations (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (overflow_le_bucket_capacity : F.SpecialLieStructure) : InducedHomFamilyExists := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, hCubeMul, hPosData, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := hDistLe6 D M M0 hCubeMul
  obtain ⟨K, G⟩ := exists_graded_framework b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 hCubeMul b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have hMemSelf : x ∈ D.subspaceSlice U x := self_mem_slice h.1
  obtain ⟨J, hJSpec⟩ := ((k1_2 _ _ (((k2 _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, mem_orbit_self2 hMemSelf, n⟩).1).1 _).1
    (d.symm.trans ((tensor2 _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, mem_orbit_self2 hMemSelf, n⟩)).le
  have ir := (overflow_le_bucket_capacity D U x h).2.2.2.2.2.2.2.1
  have hSubset35 : D.subspaceSlice U x ⊆ D.X := fun _ a => a.1
  generalize D.subspaceSlice U x = B at *
  generalize D.hFinMod U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : Vec2 D.n ℝ → relMatrix D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (relMatrix D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) hMemSelf)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : relMatrix D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → relMatrix D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → relMatrix D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := exists_indices_algebraically_independent (π ∘ fun i => ⟨_, (E.coordForm i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.holomorphic (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    hPosData G.hFinMod.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (degree_scaleCols_le p _ u))
      have z := hJSpec (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (vanish_on_orbit2 (doubleCoverPoly G.inducedMap (fun i => G.hFinMod.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) hSubset35 a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, hStep16⟩ := E.int M K _ M0 (mul_comm K w ▸ scale2 G.inducedMap (G.hFinMod.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (hStep16 y (hSubset35 m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.coordForm (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem slash_equivariance (a : hasFamilySizeWithAdvice D g) (a' : hasFamilySizeWithAdvice D g') (c : γ ∈ D.level2 N) (e : g * hgZero2 ℝ γ = hgZero2 ℝ δ * g')
    (h : ∀ y ∈ D.X, f (act2 δ y) = D.idx5 (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    certificateBoxes D g k f (act2 γ y) = D.idx5 (γ.1.map Int.cast) y ^ k * certificateBoxes D g' k f y := by
  have z : ∀ γ : IntGL D.n, (hgZero2 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((spliceComm cn (realAut_of_intAut cn c) m).2 _).symm.trans ((congrArg (D.idx5 · y) e0).trans ((spliceComm cn a' m).2 _))
  have e2 : D.idx5 (g.map ofReal) (act2 γ y) * D.idx5 (γ.1.map Int.cast) y =
      D.idx5 (δ.1.map Int.cast) (g' *ᵥ y) * D.idx5 (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have hActionIntertwine : g *ᵥ act2 γ y = act2 δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold certificateBoxes
  rw [hActionIntertwine, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (spliceComm cn a (action_mem_domain2 c m)).1)
    (pow_ne_zero _ (spliceComm cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem certificateBoxes_eq_zero_iff (a : hasFamilySizeWithAdvice D g) (m : y ∈ D.X) : certificateBoxes D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (spliceComm cn a m).1))
theorem sections_ground_relation_framework (ch : FunctionalTranscendence.PeriodCoordinateTopology) : ModularFormSpaceAxioms := fun D => ⟨inducedMap D, fun M κ _ θ 𝒯 => exists_graded_framework, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show SubdataAndModularForms.hMem8 α = (realMatrix α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨slash_mem_growthFunctions cn cayley_param_bijection lie_domain_chart_structure c (isGood_realMatrix_of_rational i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact slash_equivariance cn (isGood_realMatrix_of_rational i) (isGood_realMatrix_of_rational i) (l b) (show realMatrix α * _ = _ * realMatrix α by
    rw [← realMatrix_evalPolynomial_eq_cast, ← realMatrix_evalPolynomial_eq_cast, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul]; exact congrArg realMatrix e.symm) (a.2 δ d) m⟩
variable (c : ThetaCoordinateChange D)
include c
theorem slash_mem_sections (b : β ∈ D.level2 N) (h : f ∈ modularFormSet D (D.level2 M) k) : certificateBoxes D (hgZero2 ℝ β) k f ∈ modularFormSet D (D.level2 M) k :=
  ⟨slash_mem_growthFunctions cn cayley_param_bijection lie_domain_chart_structure c (realAut_of_intAut cn b) h.1, fun γ a y m => slash_equivariance cn (realAut_of_intAut cn b) (realAut_of_intAut cn b) a
    (by rw [← cast_integral_matrix_mul, ← cast_integral_matrix_mul, inv_mul_cancel_right]) (h.2 _ (conj_mem_principal b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → IntGL D.n} (l : Γ' ≤ D.level2 N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (hPowLe45 : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ modularFormSet D Γ k) :
    (fun y => ∑ q, certificateBoxes D (hgZero2 ℝ (r q)) k f y) ∈ modularFormSet D Γ' k := by
  refine ⟨EntrywiseAnalyticAt.P.adjustedPlaceLogSum _ fun q => slash_mem_growthFunctions cn cayley_param_bijection lie_domain_chart_structure c (realAut_of_intAut cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => hPowLe45 q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => slash_equivariance cn (realAut_of_intAut cn (l (r1 q)))
    (realAut_of_intAut cn (l (r1 _))) (l a) (by rw [← cast_integral_matrix_mul, ← cast_integral_matrix_mul, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem dependence_transfer_finite_union (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (hDistLe6 : ThetaBaseExistence) : ∀ (D : Datum2) Γ Γ' M B Z y₀ (s : Finset (IntGL D.n)), GradingRep D Γ M → GradingRep D Γ' M →
    B ⊆ D.X → IsIntegralZeroSet (modularFormSet D (D.level2 M)) B → y₀ ∈ B → LinearGroup.approxClosure D M Z → orbitSet Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ act2 a y₀ ∉ Z) →
    (∀ γ ∈ Γ', act2 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, DimensionAtMost (modularFormSet D Γ' (k + C)) B m →
      DimensionAtMost (modularFormSet D Γ k) (⋃ a ∈ s, act2 a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, hCubeMul, l1, hIndexBound⟩ ⟨-, -, -, hIndexCountLe⟩ hSubset35 ir hyPos cl inv hs cast_val_of_dvd
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, hPowLe45⟩ := exists_finite_coset_representatives3 M0 l1 hIndexCountLe
  obtain ⟨p1, p2, hStep16⟩ := hOrderAux D Γ fun _ a => mem_level_one3 (hIndexBound a)
  obtain ⟨_, θ, 𝒯, b⟩ := hDistLe6 D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := exists_graded_framework b
  have hBoundedQ := fun q => action_mem_domain2 (hIndexCountLe (r1 q)) (hSubset35 hyPos)
  have hClosedQ := fun q => realAut_of_intAut cn (hIndexCountLe (r1 q))
  have hZInvariant : ∀ γ ∈ Γ, ∀ y, act2 γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (arithmetic_action_inv_apply2 γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ act2 (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (cast_val_of_dvd _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (hPowLe45 _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have hSeparating : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ modularFormSet D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (act2 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (act2 (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, hfSpec⟩ := (closed_iff.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (hBoundedQ i) fun m => (hs _ (a1 i)).2
      (hZInvariant _ (a2 i) _ (by rwa [← arithmeticAction_mul_apply, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, hgSpec⟩ := hStep16 _ (hBoundedQ i) ((fun q => act2 (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => hBoundedQ q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (hPowLe45 _ _ ?_).symm
        rwa [eq_of_action_eq (hIndexCountLe (r1 i)) (mul_mem (hIndexBound u) (hIndexCountLe (r1 q))) (hSubset35 hyPos) (e.trans (arithmeticAction_mul_apply _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (hBoundedQ i))
    exact ⟨_, Nat.add_pos_right _ G.hFinMod.2.1, _, mul (inducedMap D Γ) (mul (inducedMap D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (weighted_sections_antitone hIndexBound (G.hFinMod.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero hfSpec g2) ht,
      fun q v => by rw [hgSpec _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j hDegPos7 χ₀ b1 b2 first_index_card_le_two_pow_T hNormPowLe2 using hSeparating
  have k1_2 : ∀ i : {q // p q}, ∃ χ ∈ modularFormSet D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (act2 (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (act2 (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => hDegPos7 l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ scale2 (inducedMap D Γ) (b1 i) _, fun y m => by rw [b2 i y m, zero_pow this],
      pow_ne_zero _ (first_index_card_le_two_pow_T i), fun q v => by rw [hNormPowLe2 i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at k1_2
  choose χ c1 c2 finiteness_branch_of_auxiliary_results slotLabels using k1_2
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := exists_common_relation_of_card_gt h _ (fun i t => trace cn c hIndexCountLe r1 r2 hPowLe45 (mul (inducedMap D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := trivial_of_quartic_vanish (inducedMap D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (action_mem_domain2 (hIndexCountLe (r1 q₀)) (hSubset35 m'))
  rw [← arithmeticAction_mul_apply, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((certificateBoxes_eq_zero_iff cn (hClosedQ q₀) (hSubset35 m')).1 ((ir.2 _ _ _ (det (inducedMap D _) fun i q : {q // p q} =>
    slash_mem_sections cn c (hIndexCountLe (r1 q)) (weighted_sections_antitone l1 (c1 i))) _ (slash_mem_sections cn c (hIndexCountLe (r1 q₀)) (weighted_sections_antitone l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => certificateBoxes D (hgZero2 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => certificateBoxes D (hgZero2 ℝ (r q)) C (χ i) y *
        certificateBoxes D (hgZero2 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((certificateBoxes_eq_zero_iff cn (hClosedQ q) (hSubset35 m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [certificateBoxes, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, hyPos, rfl⟩, by rw [← arithmeticAction_mul_apply, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ hyPos
    rw [show (of fun i q : {q // p q} => certificateBoxes D (hgZero2 ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      certificateBoxes D (hgZero2 ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((certificateBoxes_eq_zero_iff cn (hClosedQ q) (hSubset35 hyPos)).2 (slotLabels i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (certificateBoxes_eq_zero_iff cn (hClosedQ i.1) (hSubset35 hyPos)).1 (finiteness_branch_of_auxiliary_results i)) this
theorem subgroup_bound_of_coset_cover (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (hDistLe6 : ThetaBaseExistence) : BoundTransferStatement := fun D Γ Γ' M B Z y₀ s l l' _ hSubset35 ir hyPos cl inv hs n0 cast_val_of_dvd => by
  obtain ⟨a, a1, a2⟩ := (cast_val_of_dvd 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, hyPos, arithmeticAction_one_apply y₀⟩)
  rw [one_mul] at a2
  refine (dependence_transfer_finite_union cn ch hOrderAux hDistLe6 D Γ Γ' M B Z y₀ s l l' hSubset35 ir hyPos cl inv hs cast_val_of_dvd).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (trivial_of_quartic_vanish (inducedMap D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (action_mem_domain2 (l'.2.2.2 (hs a a1).1) (hSubset35 n))
  rw [arithmetic_action_inv_apply2] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
