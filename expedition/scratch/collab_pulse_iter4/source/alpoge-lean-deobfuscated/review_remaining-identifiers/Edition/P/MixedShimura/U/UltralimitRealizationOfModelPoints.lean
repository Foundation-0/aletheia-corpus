/- Reading edition
Shows that algebraic ultralimits of normalized model points are realized by actual points,
using homogeneous vanishing relations and eventual nonvanishing, and assembles these into
the ultralimit specialization and finiteness statements.
-/

import P.MixedShimura.D.DefectInductionForHeightBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem normalized_coords_eq_inv_smul (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.embed2 θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.embed2, div_eq_inv_mul]
theorem exists_point_of_vanishing_relations {𝒯 : Finset (Finset κ)} (hm : F.ImportedModel X θ 𝒯) (hd : F.idealDefinedOver θ F.AlgNumbers X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.AlgNumbers P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.embed2 θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [normalized_coords_eq_inv_smul, e, (eq_inv_of_mul_eq_one_left h2)]
theorem over_finset_prod {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  over_iff_exists_map.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem IsAlgebraicUltralimit.discriminant_ne_zero_of_adjoint {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : IsAlgebraicUltralimit K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem ultralimit_realized {𝒯 : Finset (Finset κ)} (hm : F.ImportedModel X θ 𝒯) (hd : F.idealDefinedOver θ F.AlgNumbers X) (hK : F.AlgNumbers ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : IsAlgebraicUltralimit K 𝒰 (fun m => F.embed2 θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.embed2 θ c₀ q = ξ := by
  refine exists_point_of_vanishing_relations hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (over_iff_exists_map.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.embed2, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.discriminant_ne_zero_of_adjoint (over_finset_prod K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.embed2]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [normalized_coords_eq_inv_smul, toFiltration_smul2 a, c _ (hp m), mul_zero]
theorem exists_nonvanishing_eventually [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.ImportedModel X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.ratIndicator _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem eval_homogeneous_iff_eventually {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : IsAlgebraicUltralimit K 𝒰 (fun m => F.embed2 θ c₀ (p m)) (F.embed2 θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.embed2 θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.embed2 θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.embed2, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, toFiltration_smul2 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.discriminant_ne_zero_of_adjoint (over_X K c₀)).1 (by simp [F.embed2, h0])).mono fun m y z => by simp [F.embed2, z] at y
  have := h.polynomial_eval (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (over_X K _).mul (over_C (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem exists_finite_defining_subset2 {𝓕 : Set (A → ℂ)} (hN : F.NoetherianClosedSystem X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem ultralimit_specialization_holds (G : GeometricAndArithmeticHypotheses) (k : Inputs2) (b : factorization3) : UltralimitSpecializationStatement := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨hgMem, hm⟩, hd⟩ := b.hDefMatrix g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.tagged_limit_fiber_unique h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := exists_nonvanishing_eventually hm 𝒰 hp
    obtain ⟨indexAlt, T', hT', hEvalZero⟩ := exists_nonvanishing_eventually hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.optimalAlg _ K 𝒰 (fun m => Sum.elim (F.embed2 (co M) c₀ (p m)) (F.embed2 (co M) indexAlt (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := ultralimit_realized hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', hqFirst, hTagCap, hqLast⟩ := ultralimit_realized hm hd hQ hp' hT' hEvalZero (hξ.comp Sum.inr)
    refine ⟨q, a1, q', hqFirst, c₀, indexAlt, a2, hTagCap, ?_⟩
    rw [a3, hqLast]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.hBoundInput3 g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using eval_homogeneous_iff_eventually h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, hsSpec⟩ := exists_finite_defining_subset2 (D.closed_set_dimension_axioms G) (T := {f ∈ F.formsOver D.θ K | f q = 0})
      fun f hf => homogeneous_forms_mono _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => hsSpec _ (hp m) y f ⟨hf, h0⟩⟩

theorem exists_countable_closed_field (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem theta_finiteness_holds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (hAux68 : UltralimitSpecializationStatement) (em : boundedSectionSpan) : optFiniteOfCoreAndLift := by
  intro cls st hBase g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (EventuallyOnPositiveMultiples.conj2 (b.stabilizer2 g) (EventuallyOnPositiveMultiples.conj2 (b.frobStep g) (EventuallyOnPositiveMultiples.conj2 (em g) (hBase g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, hsMem⟩ := ((G.f.hBinaryInput _ _ (siegelBlockMatrices g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, hAdjoint, hkAddTwo, hLower, hWeighted, hMulLe, hLeMulL⟩ := exists_countable_closed_field s
  have hBounded : F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ K) V := closed_of_coeff_set_subset (Subfield.closure_le.2 hLeMulL) hsMem
  have VX : V ⊆ siegelBlockMatrices g r := by obtain ⟨T, -, rfl⟩ := hBounded; exact fun _ h => h.1
  have hModel := G.f.binaryTag _ _ _ D.θ D.𝒯 D.model
  have hData := b.hBoundInput3 g r M c 𝒯 hg
  have sub : ∀ T ∈ siegelBlockMatrices g r, F.Subvariety2 (siegelBlockMatrices g r) D.coordForm (D.pointClosureOver K T) := fun T hT => (hModel.2 (hData 𝔲 D).1 K hkAddTwo T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.pointClosureOver K T → D.specialDefect (D.pointClosureOver K T) ≤ D.specialDefect (W m).1 → (W m).1 = D.pointClosureOver K T :=
    fun m T hT h1 h2 => by
      by_contra hNonzero
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne hNonzero) (point_closure_subset_of_mem_closed hBounded hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => hModel.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 hLower)
  have hPMemV : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ siegelBlockMatrices g r := fun m => VX (hPMemV m)
  have hWEq : ∀ m, (W m).1 = D.pointClosureOver K (p m) := fun m => opt m _ (hPMemV m) (p2 m) (by
    have e1 : D.specialDefect (W m).1 = D.complexDimension2 (D.toFamily2 (p m)) - D.complexDimension2 (W m).1 :=
      ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hkAddTwo _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.complexDimension2 (W m).1 ≤ D.complexDimension2 (D.pointClosureOver K (p m)) := D.dim_mono8 G (p2 m)
    rw [e1, AsympMonotone.defect_eq_dim_sub_of_least G hs K (hp m)]
    omega)
  have pl := hAux68 g r M c 𝒯 hg K (hyperfilter ℕ) p hLower (algebraic_numbers_le_alg_closed K) hp
  obtain ⟨q₀, hq₀, hqZeroSpec, -, c₀, hBaseProp, n0, -, hLimit⟩ := pl.1 p hp
  have hLimLeft : IsAlgebraicUltralimit K (hyperfilter ℕ) (fun m => F.embed2 (co M) c₀ (p m)) (F.embed2 (co M) c₀ q₀) := hLimit.comp Sum.inl
  have hEventuallyBound3 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 hLimLeft).mem_hom_iff_intertwines hBounded (Eventually.of_forall hPMemV)
  let φ : ReducedFourVertexData r ℚ →ₗ[ℚ] ReducedFourVertexData (r + n) ℚ :=
    { toFun := fun S => (leftProjMatrix r n)ᵀ * S * leftProjMatrix r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (leftProjMatrix r n)ᵀ * S * leftProjMatrix r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, hFinal⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (symm_of_unipotentLie_le l a2 a1.2.1)
  obtain ⟨γ, hγ, hGammaSpec⟩ := hFinal q₀ ⟨hEventuallyBound3, hq₀⟩
  have hq := arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l hγ) hq₀
  obtain ⟨t, t0, htSpec⟩ := (((b.hMLeB2 g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize act2 γ.1 q₀ = q at hGammaSpec hq htSpec
  have n1 : co M q c₀ ≠ 0 := by rw [htSpec]; exact mul_ne_zero t0 n0
  have hProjEq : F.embed2 (co M) c₀ q₀ = F.embed2 (co M) c₀ q := by
    ext i; simp only [F.embed2, htSpec, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [hProjEq] at hLimLeft
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 hLimLeft
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => hAdjoint.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu hAdjoint K w hkAddTwo hWeighted hMulLe hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, hPiSpec, hLimSpec⟩ := e1 k
  have lim' : D'.HasTaggedMatrixLimit F.AlgNumbers (hyperfilter ℕ) (fun m => copyIndex (p m) (w k)) (copyIndex q (w k)) := ⟨(hLimSpec q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.hBoundInput3 g (r + n) M c 𝒯 hg _ D').2.1 F.AlgNumbers).1 hf
    have x := eval_homogeneous_iff_eventually hLimLeft n1 h1 (fun m => algebraic_numbers_le_alg_closed K (h2 m)) π hPiSpec
    simp only [funext (hLimSpec q hq).2, fun m => funext (hLimSpec _ (hp m)).2]
    exact x⟩
  have cS := AsympMonotone.special_set_closed_over_algebraics G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.SpecialSet2 _)
  have key := core _ _ D' _ _ _ (fun m => (hLimSpec _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (point_closure_subset_of_mem_closed cS (mem_orbit_hull _ (a1.mem_lie_domain_iff_admissible.2 (hGammaSpec _)))))
  have hGrowthEq : ∀ T ∈ siegelBlockMatrices g r, D.complexDimension2 (D.pointClosureOver K T) = growthRate K (D.θ T) := fun T hT => (((hData 𝔲 D).2.1 K).2.2 T hT).2.2.1 hkAddTwo
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.pointClosureOver K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.mem_hom_iff_intertwines hBounded (Eventually.of_forall hPMemV)) (by rw [hWEq]; exact point_closure_subset_of_mem_closed (locus_closed _ _ _ _) y) ?_
    rw [defect_eq_dim_sub_finrank G l (al _ _ D') (hLimSpec q hq).1, defect_eq_dim_sub_finrank G l (al _ _ D') (hLimSpec _ (hp m)).1] at x
    obtain ⟨hyFirst, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, hySecond⟩ := (e2 _ (hp m)).1 k
    have hAsympQ := AsympMonotone.fiber_dim_add_finrank_eq l (al r 𝔲 D) hq
    have hAsympP := AsympMonotone.fiber_dim_add_finrank_eq l (al r 𝔲 D) (hp m)
    rw [hWEq, AsympMonotone.defect_eq_dim_sub_of_least G hs K hq, AsympMonotone.defect_eq_dim_sub_of_least G hs K (hp m), hGrowthEq q hq, hGrowthEq _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end MixedShimura2
