/- Reading edition
Constructs bases with linearly independent reductions and proves that good reduction
preserves the dimension of finite-dimensional subspaces.
-/

module
public import P.Arithmetic.D.DescentAndUnitNormalization
public import P.Arithmetic.V.ValuationBoundedBasisSelection

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem mul_mem_and_reduce_base_smul {c : F} {u : L} (hc : R.valuation4 (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.residueMap8 (algebraMap F L c * u) = R.reduceBase (algebraMap F k c) • R.residueMap8 u := by
  have hcMem : algebraMap F L c ∈ R.W := mem_iff_valuation_le_one.mpr hc
  refine ⟨mul_mem hcMem hu, ?_⟩
  rw [reduce_mul3 hcMem hu, IsScalarTower.algebraMap_apply F k L, reduce_algebraMap, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem reduce_base_one : R.reduceBase 1 = 1 := by
  apply (algebraMap residueField6 boundedField).injective
  rw [← reduce_algebraMap, map_one, map_one, reduce_one2]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem reduce_base_zero : R.reduceBase 0 = 0 := by
  apply (algebraMap residueField6 boundedField).injective
  rw [← reduce_algebraMap, map_zero, map_zero, reduce_zero2]

theorem independent_reduction_of_pivots {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.HasIndependentReductions u)
    {unitScale : L} (hB0 : R.valuation4 unitScale = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, unitScale * g a = ∑ q, algebraMap F L (w a q) * u q)
    (hWitness : ∀ a q, R.valuation4 (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (hIndexJ : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.HasIndependentReductions g := by
  have hConstantMemW : unitScale ∈ R.W := mem_iff_valuation_le_one.mpr hB0.le
  have hConstantNe : unitScale ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have hMulMem : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (mul_mem_and_reduce_base_smul (hWitness a q) (hu.mem q)).1
  have hMulMemW : ∀ a, unitScale * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => hMulMem a q
  have hgMem : ∀ a, g a ∈ R.W := fun a => by
    have := (div_mem_and_reduce_div (hMulMemW a) hB0).1
    rwa [mul_div_cancel_left₀ _ hConstantNe] at this
  refine ⟨hgMem, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.residueMap8 (unitScale * g a) =
      ∑ q, R.reduceBase (algebraMap F k (w a q)) • R.residueMap8 (u q) := fun a => by
    rw [hg a, reduce_sum2 fun q _ => hMulMem a q]
    exact Finset.sum_congr rfl fun q _ => (mul_mem_and_reduce_base_smul (hWitness a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.reduceBase (algebraMap F k (w a q))) • R.residueMap8 (u q) = 0 := by
    have h1 : ∑ a, l a • R.residueMap8 (unitScale * g a) = R.residueMap8 unitScale * ∑ a, l a • R.residueMap8 (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [reduce_mul3 hConstantMemW (hgMem a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [hIndexJ] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [reduce_base_one] using hc
  · intro a _ hab
    simp [hab, reduce_base_zero]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem IsFrame2.aeval_ne_zero (h : R.IsFrame2 (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := transcendental_of_residue_transcendental h.regular4.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem aeval_eq_sum_fin_of_nat_degree_lt {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem IsFrame2.exists_unit_common_denominator [hasGraphSizeBound k L]
    (h : R.IsFrame2 (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.valuation4 (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.exists_denominator_mul_eq_sum F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.exists_scalar_unit_valuation F (h.aeval_ne_zero hP)
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.aeval_ne_zero (mul_ne_zero (C_ne_zero.mpr hDNeZero) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem IsFrame2.exists_basis_independent_reduction [hasGraphSizeBound k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.IsFrame2 (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.HasIndependentReductions fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, hcSpec, hc⟩ := h.exists_unit_common_denominator (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have hCompEq : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_eq_sum_fin_of_nat_degree_lt (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun hCompEq f
    simpa using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := key f
    rw [hf] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_eq_zero] at h0
    exact Subtype.ext (h0.resolve_left hB0)
  let ψ : E ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hψ : ∀ z : LinearMap.range φ, φ (ψ.symm z) = z := fun z => by
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have hfin : finrank F (LinearMap.range φ) = finrank F E := ψ.finrank_eq.symm
  obtain ⟨e', J, hIndexJ, hWitness⟩ := exists_normalized_echelon_basis (R.valuation4.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.HasIndependentReductions fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.residueIndep_monomials.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have hBasis : R.HasIndependentReductions fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine independent_reduction_of_pivots hu hcSpec (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => hWitness a q)
      (J := J) (fun a b => hIndexJ a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert hBasis.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem IsGoodReductionOver.exists_basis_independent_reduction [hasGraphSizeBound k L] [hasGraphSizeBound residueField6 boundedField] (h : R.IsGoodReductionOver K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.HasIndependentReductions fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.exists_frame2
  exact hy.exists_basis_independent_reduction E

theorem IsGoodReductionParameter.finite_and_finrank_reduced_submodule [hasGraphSizeBound k L] [hasGraphSizeBound residueField6 boundedField] {t : L} (h : R.IsGoodReductionParameter t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional residueField6 (R.reducedSubmodule E) ∧ finrank residueField6 (R.reducedSubmodule E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.exists_frame2
  have hy' : R.IsFrame2 (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := IsFrame2.exists_basis_independent_reduction (F := k) hy' E
  have hBasisE : R.HasIndependentReductions fun a => (e a : L) := by simpa using he
  have hSpanEq : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.reducedSubmodule E = Submodule.span residueField6 (Set.range fun a => R.residueMap8 (e a : L)) :=
    (congrArg R.reducedSubmodule hSpanEq).symm.trans hBasisE.residue_span_eq
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite residueField6 (Set.finite_range _)
  · rw [hres, finrank_span_eq_card hBasisE.linearIndependent, Fintype.card_fin]

theorem IsGoodReductionParameter.finrank_le_of_reductions_mem [hasGraphSizeBound k L] [hasGraphSizeBound residueField6 boundedField] {t : L} (h : R.IsGoodReductionParameter t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule residueField6 boundedField} [FiniteDimensional residueField6 E']
    (hE : ∀ f ∈ E, R.residueMap8 f ∈ E') : finrank k E ≤ finrank residueField6 E' := by
  rw [← (h.finite_and_finrank_reduced_submodule E).2]
  exact Submodule.finrank_mono (reducedSubmodule_le_iff.mpr hE)

theorem IsGoodReductionParameter.reduced_submodule_eq_of_finrank_le [hasGraphSizeBound k L] [hasGraphSizeBound residueField6 boundedField] {t : L} (h : R.IsGoodReductionParameter t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule residueField6 boundedField} [FiniteDimensional residueField6 E']
    (hE : ∀ f ∈ E, R.residueMap8 f ∈ E') (hd : finrank residueField6 E' ≤ finrank k E) : R.reducedSubmodule E = E' :=
  Submodule.eq_of_le_of_finrank_le (reducedSubmodule_le_iff.mpr hE) ((h.finite_and_finrank_reduced_submodule E).2 ▸ hd)

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
