/- Reading edition
Shows that proportional vectors have equal coordinate ratios and matching nonvanishing,
that solutions of invertible matrix equations stay in a field, and that transport
relations respect intersections of Lie algebras.
-/

import P.MixedShimura.A.AnalyticGermCoordinates

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem div_eq_of_proportional {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem coordinate_ne_zero_of_proportional {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem proportional_normalized_coords {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : NonzeroScalarProportional (θ a) (F.embed2 θ c a) :=
  ⟨_, inv_ne_zero h0, normalized_coords_eq_inv_smul θ c a⟩
theorem IsPolynomialOver.mem_hom_iff_intertwines {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : IsPolynomialOver K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem entry_mem_of_mul_eq {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem ratio_entry_preserves_subfield {M n ω : ℕ} {𝒥 : AnalyticCoordinateData g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    IsPolynomialOver K fun x : ExtendedGermCoordIndex 𝒥 n ω → ℂ => ratio_scalar_descends x ε i j := (IsPolynomialOver.coord3 _).add (IsPolynomialOver.sum2 _ fun _ => (IsPolynomialOver.coord3 _).mul (IsPolynomialOver.coord3 _))
theorem transport_inf {G : ℕ} {α : MatrixFamily G ℚ} {𝔩 liePrime 𝔨 kPrime : Lie G} (h : HasBoundedDuplicationModel α 𝔩 liePrime) (h' : HasBoundedDuplicationModel α 𝔨 kPrime) : HasBoundedDuplicationModel α (𝔩 ⊓ 𝔨) (liePrime ⊓ kPrime) :=
  fun A => and_congr (h A) (h' A)

theorem tangent_relation_of_polynomial_relation (k : Inputs2) {M n ω : ℕ} {𝒥 : AnalyticCoordinateData g r M} {x : ExtendedGermCoordIndex 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (derivs : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, derivs j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, derivs j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => derivs j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ transcendenceDegreeOver C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (PreservesUpper g r M)) ℂ), Over F.AlgNumbers Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * derivs j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose derivs d1 d2 using fun j => k.growth2.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := k.growth2.2 n derivs
  have d3 : ∀ j i, derivs j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => derivs j (x (inl (inl (inr (inl i)))))) :=
    linearIndependent_iff_exists_dual.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨derivs, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    slotLabels _ _ li, fun y Q o h j => ?_⟩
  have := finiteness_branch_of_auxiliary_results _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (algebraic_numbers_le_alg_closed C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem orbit_slice_statement_of_inputs (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hReduction19 : AnalyticChartCoverStatement) (hAux68 : UltralimitSpecializationStatement) (hStep60 : GermExistenceStatement) : boundedThetaComparisonData := by
  intro g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (EventuallyOnPositiveMultiples.conj2 (b.frobStep g) (EventuallyOnPositiveMultiples.conj2 (b.modelPairs g) (hReduction19 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, hFamilySpec7, hFamilyBound7, mul_mul_of_mul_eq⟩ := as r
  obtain ⟨S, S1, hSSpec, hSRest⟩ := exists_rational_basis_complex_indep 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have hbBase := b.hMLeB2 g r M c 𝒯 hg
  have hbStepSpec := b.hBoundInput3 g r M c 𝒯 hg
  obtain ⟨⟨hgMem, hm⟩, hd⟩ := b.hDefMatrix g r M c 𝒯 hg
  have pl := fun p : ℕ → CoordinateFamily (g + r) => hAux68 g r M c 𝒯 hg F.AlgNumbers 𝒰 p inferInstance le_rfl
  have hGrowthRateEq : ∀ 𝔲 (D : AsympMonotone g r M 𝔲), ∀ T ∈ siegelBlockMatrices g r, D.algebraicCoordinateDimension T = growthRate F.AlgNumbers (D.θ T) := fun 𝔲 D T hT =>
    (((hbStepSpec 𝔲 D).2.1 F.AlgNumbers).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ degree_closure_realization g r M, ∀ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (co M T) (co M (act2 γ.1 T)) := fun γ h => ((hbBase.mem γ).1 h).2
  obtain ⟨𝒥, hJMem, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (hFinMod 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) hFamilySpec7).1 (Eventually.of_forall fun m => by
    have := hStep60 hg hs hu mul_mul_of_mul_eq S1 hSRest (hp m).1
    rwa [(hp m).2, (hp 0).1.mixed_dim_eq_kernel_add_projected l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, hXEventually⟩ := exists_choice_of_eventually_exists (α := CoordinateFamily (g + r) × (ExtendedGermCoordIndex 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ siegelBlockMatrices g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT hXEventually
  clear ev
  have hJSpec := 𝒥.left_independent_input_proof.2
  have hEmbedEq : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.embed2 (co M) 𝒥.c₀ (T m) :=
    hXEventually.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.pointClosureOver F.AlgNumbers (T m) = D.pointClosureOver F.AlgNumbers (p m) ∧
      growthRate F.AlgNumbers (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (hXEventually.and hEmbedEq).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, hFrameBound, -⟩ := tangent_relation_of_polynomial_relation k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at hFrameBound
    have r1 := hFrameBound.trans (trdeg_ratios_le_projTrdeg k.hRK C n0)
    have r2 := ((k.hRK _ _ F.AlgNumbers _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (algebraic_numbers_le_alg_closed C)).1
    have hProps5 := (((hbStepSpec 𝔲 D).2.1 F.AlgNumbers).2.2 _ (hT m)).2.1
    have sub : D.pointClosureOver F.AlgNumbers (T m) ⊆ D.pointClosureOver F.AlgNumbers (p m) := point_closure_subset_of_mem_closed (locus_closed _ _ _ _) h.loc
    have hDegLe38 : D.algebraicCoordinateDimension (T m) ≤ D.algebraicCoordinateDimension (p m) := D.dim_mono8 G sub
    have hGrowth41 := hGrowthRateEq _ D _ (hT m)
    have hSecond14 := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra hNonzero
    have hModel := (G.f.binaryTag _ _ _ D.θ D.𝒯 D.model).2 (hbStepSpec 𝔲 D).1 F.AlgNumbers inferInstance
    have : D.algebraicCoordinateDimension (T m) < D.algebraicCoordinateDimension (p m) := ((G.f.hNSucc _ _ _ (D.closed_set_dimension_axioms G)).2.2.2.2 _ (hModel _ (hT m)).1).2 _ (hModel _ (hp m).1.1).1
      (sub.ssubset_of_ne hNonzero)
    omega
  obtain ⟨⟨ξ, hξ⟩, hLimit⟩ := k.optimalAlg _ 𝒥.k₀ 𝒰 x 𝒥.left_independent_input_proof.1
  obtain ⟨derivs, C, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, hFrameDeriv, hFrameGrowth, -, hFrameTail⟩ := tangent_relation_of_polynomial_relation k (x := ξ) (fun P o h j =>
    ((IsPolynomialOver.sum2 _ fun i => (IsPolynomialOver.ev (o.pderiv2 i) fun _ => IsPolynomialOver.coord3 _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [IsPolynomialOver.coord3 _, IsPolynomialOver.const (zero_mem _)])).eq_zero_iff_eventually_eq_zero hξ).2
      ((hXEventually.and (((IsPolynomialOver.ev o fun _ => IsPolynomialOver.coord3 _).eq_zero_iff_eventually_eq_zero hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((IsPolynomialOver.sum2 _ fun _ => (IsPolynomialOver.coord3 _).mul (IsPolynomialOver.coord3 _)).eq (IsPolynomialOver.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (hXEventually.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, hnEq, hDegLe, ⟨T₀, hT0Mem, t0⟩, hPeriod⟩ := hFamilyBound7 𝒥 hJMem _ (fun i => ξ (inl (inl i))) derivs C c1 finiteness_branch_of_auxiliary_results (by omega)
    (fun P o hP j => by
      simp only [slotLabels]
      refine ((IsPolynomialOver.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact IsPolynomialOver.coord3 _).eq_zero_iff_eventually_eq_zero hξ).2 (hXEventually.mono fun m y => ?_)
      obtain ⟨Δ, theta_mem_projective_cone, y2⟩ := y.exists_symm_witness j
      simp only [y.val, y2]
      exact hP _ y.mem Δ theta_mem_projective_cone) hFrameGrowth
  obtain ⟨hOneLeI1, hThreeLePow, -⟩ := 𝒥.op _ m1
  have hProjectiveRelation : IsAlgebraicUltralimit F.AlgNumbers 𝒰 (fun m => F.embed2 (co M) 𝒥.c₀ (T m)) (F.embed2 (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono hJSpec)]
    exact eventually_congr (hEmbedEq.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ hOneLeI1 _ hThreeLePow hProjectiveRelation
  have cS := AsympMonotone.special_set_closed_over_algebraics G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.SpecialSet2 _)
  obtain ⟨γ, hγ, 𝔟, hPowAct, le, hGrowth⟩ := hPeriod 𝔮 (p 0) (hp 0).1 (point_closure_subset_of_mem_closed (closed_of_coeff_set_subset (algebraic_numbers_le_alg_closed C)
    ((((hbStepSpec 𝔲 D).2.1 F.AlgNumbers).2.1 _).1 cS).1) (L1.mem_hom_iff_intertwines cS (hXEventually.mono fun m y => mem_orbit_hull _ ((hp 0).1.mem_lie_domain_iff_admissible.2 y.adm))))
  have hGammaLevel := fixes_low_of_mem_level_group l hγ
  obtain ⟨-, t1, t2⟩ := eq_zero_of_posDef_adjoint_trace G l hGammaLevel hPowAct
  obtain ⟨hT1Mem, -, hImageEq, hT1Spec⟩ := t2 T₁ hOneLeI1
  choose Δ hDeltaApply hDeltaValue using hnEq
  obtain ⟨Λ, l1, hLambda⟩ := exists_injective_derivative b.hB1 hbBase hOneLeI1 hThreeLePow
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hLeN : modular_uniform_below_budget g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.hML2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, hSpec61⟩ := hSSpec Y hY
    refine (l.hPartitionInput g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [hSpec61]
    change lowerBlockLinear g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have hSymm : (idempotent_combination_mul g ((Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix (S i)))).IsSymm := by
      simpa using (add_symm_block_coords l hOneLeI1 (S := (Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub hOneLeI1.1
    have := hLambda _ ((symm_of_mem_tangent l n1 (hDeltaApply (Fin.natAdd z i))).sub hSymm) (by
      rw [map_sub, ← l1, ← l1, hDeltaValue, sub_eq_zero]
      ext j
      rw [deriv_theta_lower_shift l b.hB1 hOneLeI1 _ (D.symm _ (S1 i)), e1, slotLabels]
      exact ((IsPolynomialOver.coord3 _).eq ((IsPolynomialOver.const (SubfieldClass.ratCast_mem _ _)).mul (IsPolynomialOver.coord3 _)) hξ).2 (hXEventually.mono fun m y => y.index_coord_eq i j))
    have e : lowerBlockLinear g r (a i • local_rules (realMatrix (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • lowerBlockLinear g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (hDeltaApply _)
  have hDimLe : z + Module.finrank ℚ 𝔲 ≤ hFinMod 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, hDeltaApply j⟩ : lieTangentSubspace 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (lieTangentSubspace 𝔫 T₁).subtype) (by
        convert hFrameGrowth using 1
        exact funext fun j => (l1 _).symm.trans (hDeltaValue j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have hHeightLe : transcendenceDegreeOver C (fun e : EuclideanPlane (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    trdeg_le_of_generated_by k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, ratio_scalar_descends ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (hFrameDeriv _)) (sum_mem fun s _ => mul_mem (ht s) (hE (hFrameDeriv _)))
      refine entry_mem_of_mul_eq (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((IsPolynomialOver.det (ratio_entry_preserves_subfield _ true)).discriminant_ne_zero_of_adjoint hξ).2 (hXEventually.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((IsPolynomialOver.sum2 Finset.univ fun a => (IsPolynomialOver.coord3 (inl (inl (inl (i, a))))).mul (ratio_entry_preserves_subfield _ true a j)).eq
        (ratio_entry_preserves_subfield _ false i j) hξ).2 (hXEventually.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have hGammaT1 := pc γ hγ T₁ hOneLeI1
  have hT0Image : act2 γ.1 T₀ ∈ lieLocus 𝔟 (act2 γ.1 T₁) := hImageEq ▸ Set.mem_image_of_mem _ hT0Mem
  have hRatioMem : ∀ c i, co M (act2 γ.1 T₀) i / co M (act2 γ.1 T₀) c ∈ C := fun c i => by
    rw [div_eq_of_proportional (pc γ hγ T₀ hT0Mem.1)]; exact t0 c i
  have L2 := L1.admissible_of_choice hGrowth.1 (D.proportional_arithmetic_action G l hγ hOneLeI1)
  have nb := hT1Mem n1
  generalize act2 γ.1 T₀ = T₂ at hT0Image hRatioMem
  generalize act2 γ.1 T₁ = q at hGrowth hT1Spec hGammaT1 hT0Image L2 nb
  have ub := t1 𝔲 hLeN
  have hExtension8 := hGrowth.admissible_inf_normalizer l nb
  refine ⟨𝔟, q, ub, le, hExtension8, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact mem_own_locus _ _ (hp m).1.1,
    by rw [← y.1]; exact mem_own_locus _ _ (hT m)⟩), by omega, fun ambientLie uPrime D₁ s => ?_⟩
  obtain ⟨q', hqMem, hAdmissibleExt, alg⟩ : ∃ q' ∈ lieLocus 𝔟 q, IsAdmissibleExtension ambientLie q' ∧ IsRatioAlgebraic ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, scaled_C_zero_add_beta_le_C_zero_aux, -⟩ := s.ex q hExtension8
    obtain ⟨⟨𝒵, -, hOneLeZ2⟩, dvd_of_hat_eq_zero⟩ := b.degBound3 g r M c 𝒯 hg uPrime D₁
    obtain ⟨Z, -, hZSpec⟩ := hOneLeZ2 q₀ scaled_C_zero_add_beta_le_C_zero_aux.1
    obtain ⟨s1, -, -, Sf, -, hNearScale⟩ := dvd_of_hat_eq_zero Z q₀ hZSpec
    obtain ⟨hScaleLeft, hScaleRight⟩ := hNearScale.self_of_nhdsWithin scaled_C_zero_add_beta_le_C_zero_aux.1
    have y : q₀ + idempotent_combination_mul g (Matrix.of (Sf q₀)) ∈ lieLocus (modular_uniform_below_budget g uPrime) q₀ := by
      rw [(((l.hMatrixInput g r).2.2 _ scaled_C_zero_add_beta_le_C_zero_aux.1).2.2.2.2.2 uPrime D₁.symm).2.2.2]; exact ⟨_, hScaleLeft, rfl⟩
    exact ⟨_, ((l.hPartitionInput g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ locus_mono (s.le.2.2.2.trans inf_le_right) _ y,
      scaled_C_zero_add_beta_le_C_zero_aux.mem_lie_domain_iff_admissible.1 (locus_mono (s.le.2.2.2.trans inf_le_left) _ y), (dvd_of_hat_eq_zero Z _ (s1 y)).2.2.1 hScaleRight⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ lieLocus 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ ambientLie uPrime a q' s (hExtension8.mem_lie_domain_iff_admissible.1 (locus_mono s.le.1 _ ha))
      (((l.hPartitionInput g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ hqMem) hAdmissibleExt).1 𝔲 D D₁ ub
    have scaled_C_zero_add_beta_le_C_zero_aux : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      mem_alg_closed_of_is_algebraic (is_algebraic_of_subfield_le (ratioField_le_of_ratios_mem (algebraic_numbers_le_alg_closed E) (theta_ratio_mem_of_coord_ratios_mem D h0 h)) (x1 i i'))
    exact ⟨scaled_C_zero_add_beta_le_C_zero_aux, fun c i => mem_alg_closed_of_is_algebraic (is_algebraic_of_subfield_le (ratioField_le_of_ratios_mem bot_le scaled_C_zero_add_beta_le_C_zero_aux) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ hT0Image.1)
  obtain ⟨hChain, hChain5⟩ := chain C c2 T₂ hT0Image c₂ h₂ (hRatioMem c₂)
  have hDimSum : hFinMod 𝔟 q + D₁.algebraicCoordinateDimension q' + z ≤ ω + D.algebraicCoordinateDimension q := by
    have r1 := projTrdeg_eq_of_proportional C hGammaT1
    have r2 := (((hbStepSpec 𝔲 D).2.1 C).2.2 q hGrowth.1).2.1
    have hProps5 := ((k.hRK _ _ (kerFixedField F.AlgNumbers (D₁.θ q')) _ _ (D.discriminant_ne_zero_of_adjoint hGrowth.1) (D.discriminant_ne_zero_of_adjoint hGrowth.1)).2.2.2 C (ratioField_le_of_ratios_mem (algebraic_numbers_le_alg_closed C) hChain)).1
    obtain ⟨-, hDegLe38, hGrowth41, -⟩ := k.hRK _ _ F.AlgNumbers _ _ (D.discriminant_ne_zero_of_adjoint hGrowth.1) (D₁.discriminant_ne_zero_of_adjoint hAdmissibleExt.1)
    have hSecond14 := hGrowth41.1 ((pr r _ _ ambientLie uPrime q q' s hExtension8 hqMem hAdmissibleExt).1 𝔲 D D₁ ub)
    have hGrowthD := hGrowthRateEq _ D _ hGrowth.1
    have hGrowthD1 := hGrowthRateEq _ D₁ _ hAdmissibleExt.1
    have hDimBound : hFinMod 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + growthRate C (co M T₁) := hDegLe.trans (Nat.add_le_add_right hHeightLe _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' hAdmissibleExt.1)
  obtain ⟨U, hU, u0⟩ := hm.ratIndicator q' hAdmissibleExt.1
  have q0 := coordinate_ne_zero_of_proportional hGammaT1 hThreeLePow
  have hCoordEq : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (div_eq_of_proportional hGammaT1 _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (hLimit ξ hξ).2 _ (F.embed2 (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (mem_own_lie_domain _ hGrowth.1) _ q0 fun i => by
        rw [hCoordEq]
        exact mem_algebraicClosure_iff.2 (isAlgebraic_of_mem2 (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have hLimitY := ((k.optimalAlg _ 𝒥.k₀ 𝒰 y 𝒥.left_independent_input_proof.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', hAMem, hSpec61⟩ := exists_choice_of_eventually_exists (𝒰 := 𝒰) (P := fun a => a ∈ siegelBlockMatrices g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.embed2 (co M) c₁ a = y m) (by
      filter_upwards [hLimitY, ((IsPolynomialOver.coord3 c₁).eq (IsPolynomialOver.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((IsPolynomialOver.abelianProd U fun i => IsPolynomialOver.coord3 i).discriminant_ne_zero_of_adjoint (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n
      exact exists_point_of_vanishing_relations hm hd scaled_C_zero_add_beta_le_C_zero_aux ⟨U, hU, cubic_constant_bound_le_n⟩ fun e P theta_mem_projective_cone y2 hDimSplit => x1 P (y2.mono hJSpec) (by
        change eval (F.embed2 (co M) c₁ q') P = 0
        rw [normalized_coords_eq_inv_smul, toFiltration_smul2 theta_mem_projective_cone, hDimSplit _ hAdmissibleExt.1, mul_zero]))
  have hPlSpec := ((pl a'' hAMem).2 uPrime D₁).1 q' hAdmissibleExt.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono hJSpec)).trans (eventually_congr (hSpec61.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, hQSpec, hQRest⟩ := pr r _ _ ambientLie uPrime q q' s hExtension8 hqMem hAdmissibleExt
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := hQSpec P hP
      refine ((IsPolynomialOver.ev (Over.mono o hJSpec) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (IsPolynomialOver.coord3 _).mul (IsPolynomialOver.coord3 _)).eq_zero_iff_eventually_eq_zero hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← hCoordEq, F.embed2]
      rw [eval_homogeneous_div_mul he, (hQRest q hGrowth.1 q' hAdmissibleExt.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [arithmeticAction_one_apply], by rwa [arithmeticAction_one_apply],
        by rwa [arithmeticAction_one_apply, arithmeticAction_one_apply]⟩ P hP, mul_zero]
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties using fun i => exists_separable_relation_of_closure_mem k.growth2 (K := F.AlgNumbers) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.embed2 (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (mem_own_lie_domain _ hGrowth.1) _ q0 fun i => (hCoordEq i).symm ▸ hx i).2 c₁ i
  have hOverAlg : ∀ i {P : MvPolynomial (Option (PreservesUpper g r M)) ℂ}, Over F.AlgNumbers P → IsPolynomialOver 𝒥.k₀
      fun v : ExtendedGermCoordIndex 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ PreservesUpper g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    IsPolynomialOver.ev (o.mono hJSpec) fun o => by cases o <;> exact IsPolynomialOver.coord3 _
  have hyMemAlg : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.AlgNumbers := by
    filter_upwards [hXEventually, hEmbedEq, lc, hSpec61, eventually_all.2 fun i => ((hOverAlg i (cartanForm_map_one i)).eq_zero_iff_eventually_eq_zero hy).1 (complement_mul_add i),
      eventually_all.2 fun i => ((hOverAlg i ((cartanForm_map_one i).pderiv2 none)).discriminant_ne_zero_of_adjoint hy).1 (theta_structure_properties i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((IsPolynomialOver.sum2 Finset.univ fun a => (hOverAlg i ((cartanForm_map_one i).pderiv2 (some a))).mul
        (IsPolynomialOver.coord3 (inl (inr (inl (j, inr (inl a))))))).eq_zero_iff_eventually_eq_zero hy).1 (by
          have := hFrameTail _ _ (cartanForm_map_one i) (complement_mul_add i) j
          rwa [show derivs j (F.embed2 (co M) c₁ q' i) = 0 from (c1 _).1 (hChain5 c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hRest12
    obtain ⟨rightSide, fiberCentralizer, d1, d2, -, -, -, -, hFrameDeg, hFrameLast⟩ := tangent_relation_of_polynomial_relation k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have theta_mem_projective_cone : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have hyNeZero : y m ≠ 0 := fun e => one_ne_zero (theta_mem_projective_cone.symm.trans (congrFun e c₁))
    have hyMemCentralizer : ∀ i, y m i ∈ fiberCentralizer := fun i => (d1 _).2 fun j => by
      have := hFrameLast (y m i) _ (cartanForm_map_one i) (scaled_C_zero_add_beta_le_C_zero_aux i) j
      have hBound51 := hRest12 i j
      simp only [Sum.elim_inl, Sum.elim_inr] at hBound51
      rw [hBound51, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (cubic_constant_bound_le_n i)
    have hyAlgebraic : ∀ i, IsAlgebraic (kerFixedField F.AlgNumbers (co M (T m))) (y m i) := fun i =>
      isAlgebraic_of_separable_relation k.growth2 (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact coordinate_ratio_mem _ _ _ _) ((cartanForm_map_one i).mono le_sup_left) (scaled_C_zero_add_beta_le_C_zero_aux i) (cubic_constant_bound_le_n i)
    obtain ⟨-, hDegLe38, hGrowth41, -⟩ := k.hRK _ _ F.AlgNumbers _ _ (hm.ne _ (hT m)) hyNeZero
    have hSecond14 := hGrowth41.1 fun c i => by rw [div_eq_mul_inv]; exact (hyAlgebraic i).mul (hyAlgebraic c).inv
    rw [e] at hFrameDeg
    have r1 := hFrameDeg.trans (trdeg_ratios_le_projTrdeg k.hRK fiberCentralizer n0)
    have r2 := ((k.hRK _ _ (kerFixedField F.AlgNumbers (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 fiberCentralizer
      (ratioField_le_of_ratios_mem (algebraic_numbers_le_alg_closed fiberCentralizer) fun c i => div_mem (hyMemCentralizer i) (hyMemCentralizer c))).1
    have hProps5 := x0.2
    intro i
    simpa [theta_mem_projective_cone] using (ratio_rank_zero_iff_ratios_mem (K := F.AlgNumbers) k.hRK hyNeZero).1 (by omega) c₁ i
  have hAdmissibleImp : ∀ T', IsAdmissibleExtension ambientLie T' → TorsionMatrixCompatibility 𝔟 T' := fun T' h =>
    (((l.hMatrixInput g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.partner_le l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := exists_choice_of_eventually_exists (𝒰 := 𝒰) (α := CoordinateFamily (g + r) × CoordinateFamily (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.pointClosureOver F.AlgNumbers A.2 = D₁.pointClosureOver F.AlgNumbers (a'' m) ∧ D.pointClosureOver F.AlgNumbers A.1 = D.pointClosureOver F.AlgNumbers (p m) ∧ A.2 ∈ lieLocus 𝔟 A.1 ∧
      TorsionMatrixCompatibility 𝔟 A.1 ∧ IsAdmissibleExtension ambientLie A.2 ∧ D₁.algebraicCoordinateDimension A.2 = 0 ∧ hFinMod 𝔟 q + D₁.algebraicCoordinateDimension q' + z ≤ hFinMod (𝔟 ⊓ specialHull 𝔲 A.1) A.1 + D.algebraicCoordinateDimension q) (by
      filter_upwards [hXEventually, hEmbedEq, lc, hSpec61, rel, hyMemAlg] with m h e x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨theta_mem_projective_cone, y2, hDimSplit⟩, rfl⟩, ⟨a, hBound51, haEq⟩, hMinimal⟩ := h.min
        ((fun d : SubFamily (g + r) × SubFamily (g + r) => act2 d.1.1 '' lieLocus 𝔟 (act2 d.2.1 (a'' m))) ''
          {d | d.1 ∈ degree_closure_realization g r M ∧ d.2 ∈ degree_closure_realization g r M ∧ IsAdmissibleExtension ambientLie (act2 d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨theta_mem_projective_cone, -, hDimSplit⟩, rfl⟩
          obtain ⟨𝔩, hGrowthInput2⟩ := exists_conjugate_lie2 G d.1 𝔟
          obtain ⟨hOneLeZ2, -, dvd_of_hat_eq_zero, -⟩ := (eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l theta_mem_projective_cone) hGrowthInput2).2.2 _ hDimSplit.1
          exact ⟨𝔩, _, hOneLeZ2 (hAdmissibleImp _ hDimSplit), dvd_of_hat_eq_zero⟩) fun T' hT' n' hf => by
          obtain ⟨δ, theta_mem_projective_cone, δ', y2, hOneLeZ2, dvd_of_hat_eq_zero, hBounds23⟩ := (hQRest T' hT' _ (hAMem m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := hQSpec P hP
            have := hf _ (IsPolynomialOver.ev (Over.mono o hJSpec) (e := fun v e => v e.1 * y m e.2)
              fun e => (IsPolynomialOver.coord3 _).mul (IsPolynomialOver.const (hJSpec (cubic_constant_bound_le_n _)))) (by rw [← e]; exact scaled_C_zero_add_beta_le_C_zero_aux P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((eval_homogeneous_div_mul hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem theta_mem_projective_cone, y2, dvd_of_hat_eq_zero⟩, rfl⟩, act2 δ.1 T', ⟨hOneLeZ2.1, ?_⟩, arithmetic_action_inv_apply2 G l (fixes_low_of_mem_level_group l theta_mem_projective_cone) hT'⟩
          simpa using neg_mem hBounds23.2
      simp only at theta_mem_projective_cone y2 hDimSplit hBound51 haEq hMinimal
      obtain ⟨hOneLeZ2, dvd_of_hat_eq_zero, -⟩ := (l.hPartitionInput g r 𝔟 _ (hAdmissibleImp _ hDimSplit)).2.1 a hBound51
      obtain ⟨𝔩, hGrowthInput2⟩ := exists_conjugate_lie2 G δ 𝔟
      obtain ⟨hBounds23, -, hLevelSpec, -⟩ := (eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l theta_mem_projective_cone) hGrowthInput2).2.2 _ hBound51.1
      have hLevelTail := ((eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l theta_mem_projective_cone) (transport_inf hGrowthInput2 (conj_transport_special_hull G l (fixes_low_of_mem_level_group l theta_mem_projective_cone) 𝔲 hBound51.1))).2.2 _ hBound51.1).2.2.2
      rw [haEq] at hBounds23 hLevelSpec hLevelTail
      have hMinApplied := hMinimal 𝔩 (hBounds23 hOneLeZ2) (by rw [← dvd_of_hat_eq_zero, hLevelSpec])
      have hCompareA : D₁.pointClosureOver F.AlgNumbers (act2 δ'.1 (a'' m)) = D₁.pointClosureOver F.AlgNumbers (a'' m) := locus_eq_of_proportional _ (D₁.proportional_arithmetic_action G l y2 (hAMem m))
      have hCompareT : D.pointClosureOver F.AlgNumbers (T m) = D.pointClosureOver F.AlgNumbers a := by rw [← haEq]; exact locus_eq_of_proportional _ (D.proportional_arithmetic_action G l theta_mem_projective_cone hBound51.1)
      have hDefectZero : D₁.algebraicCoordinateDimension (a'' m) = 0 := by
        rw [hGrowthRateEq _ D₁ _ (hAMem m)]
        exact (ratio_rank_zero_iff_ratios_mem k.hRK (D₁.discriminant_ne_zero_of_adjoint (hAMem m))).2 (theta_ratio_mem_of_coord_ratios_mem D₁ x1.1 fun i => by
          have := cubic_constant_bound_le_n i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, act2 δ'.1 (a'' m)), trivial, hCompareA, hCompareT.symm.trans x0.1, dvd_of_hat_eq_zero.symm ▸ mem_own_lie_domain _ hDimSplit.1, hOneLeZ2, hDimSplit, ?_, ?_⟩
      · rw [← hDefectZero]; unfold AsympMonotone.algebraicCoordinateDimension; simp only [hCompareA]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', hqMem, hAdmissibleExt, hPlSpec.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact mem_own_locus _ _ y.2.2.2.2.1.1, by rw [y.1]; exact mem_own_locus _ _ (hAMem m)⟩), hA.mono fun m y => y.2⟩
end MixedShimura2
