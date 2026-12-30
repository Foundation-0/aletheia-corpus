import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.PlaneBasis.TraceDual

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def conjHalf (z : mixedSpace F) : mixedSpace F := (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem inner_toMixed_symm (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) = traceForm F (conjHalf (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [traceForm, conjHalf, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem traceForm_add_left (u u' v : mixedSpace F) :
    traceForm F (u + u') v = traceForm F u v + traceForm F u' v := by
  simp only [traceForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem traceForm_add_right (u v v' : mixedSpace F) :
    traceForm F u (v + v') = traceForm F u v + traceForm F u v' := by
  simp only [traceForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem traceForm_smul_left (c : ℝ) (u v : mixedSpace F) :
    traceForm F (c • u) v = c * traceForm F u v := by
  simp only [traceForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem traceForm_mul_right (u x v : mixedSpace F) :
    traceForm F u (x * v) = traceForm F (x * u) v := by
  simp only [traceForm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem conjHalf_injective : Function.Injective (conjHalf (F := F)) := by
  intro z z' h
  simp only [conjHalf, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem traceForm_comm (u v : mixedSpace F) : traceForm F u v = traceForm F v u := by
  simp only [traceForm, mul_comm]

private theorem traceForm_zero_right (u : mixedSpace F) : traceForm F u 0 = 0 := by
  simp [traceForm]

private theorem norm_sq_euclidean (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem norm_conjHalf_le (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (conjHalf (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_euclidean, norm_sq_euclidean z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [conjHalf, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem traceForm_smul_right (c : ℝ) (u v : mixedSpace F) :
    traceForm F u (c • v) = c * traceForm F u v := by
  rw [traceForm_comm, traceForm_smul_left, traceForm_comm]

theorem exists_norm_shear_le_of_isDualVector (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (y : PlaneSpace F) (hy : y ≠ 0)
    (hdual : IsDualVector (Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => shear F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖shear F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := conjHalf (e y₁)
  set q := conjHalf (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (shear F x ε (a, b)) =
      traceForm F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + traceForm F (ε⁻¹ • q) (mixedEmbedding F b) := by
    intro a b
    have hs : shear F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_toMixed_symm, inner_toMixed_symm]
    change traceForm F p _ + traceForm F q _ = _
    simp only [traceForm_add_left, traceForm_add_right, traceForm_smul_left, traceForm_smul_right]
    rw [traceForm_mul_right q x]
    ring
  have hmem : ∀ a b : 𝓞 F, shear F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => shear F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := exists_mem_dual_of_traceForm (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hdual _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [traceForm_zero_right] using hm
  obtain ⟨β, hβ, hβp⟩ := exists_mem_dual_of_traceForm (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hdual _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [traceForm_zero_right] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [hβp, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hshear : shear F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : shear F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β, hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hq0 : q = conjHalf (e 0) := by simp [hq, hα0, conjHalf]; rfl
    have hp0 : p = conjHalf (e 0) := by simp [hp, hα0, h2, conjHalf]; rfl
    have hy1 : y₁ = 0 := e.injective (conjHalf_injective hp0)
    have hy2 : y₂ = 0 := e.injective (conjHalf_injective hq0)
    apply hy
    have hyy : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyy, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hshear, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := norm_conjHalf_le y₁
    have h2 := norm_conjHalf_le y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end AbcNumberFields.DegreeFree
