import AbcConjecture.NumberFields.RootDiscriminantBound.PresentationStatements.DifferentRelation
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.IdealCovering

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate

section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))

private def ratBasis : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def dualOf : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (ratBasis ω)

private theorem ratBasis_apply (j : Fin (finrank ℚ F)) : ratBasis ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem trace_dualOf_mul_ratBasis (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (dualOf ω k * ratBasis ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem trace_dualOf_mul (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (dualOf ω k * z) = (ratBasis ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (dualOf ω k) = (ratBasis ω).coord k := by
    refine (ratBasis ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, trace_dualOf_mul_ratBasis, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem trace_dualOf_mul_coe (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (dualOf ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [trace_dualOf_mul]
  simp [ratBasis]

private theorem eq_sum_dualOf (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * ratBasis ω j) • dualOf ω j := by
  conv_lhs => rw [← (dualOf ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dualOf, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem sum_mul_dualOf : ∑ j, ((ω j : 𝓞 F) : F) * dualOf ω j = 1 := by
  classical
  rw [(dualOf ω).ext_elem_iff]
  intro i
  rw [dualOf, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (ratBasis ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← trace_dualOf_mul]
  simp only [ratBasis_apply, dualOf]
  congr 1
  ring

private theorem mul_dualOf (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * dualOf ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * dualOf ω j := by
  conv_lhs => rw [eq_sum_dualOf ω ((x : F) * dualOf ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * dualOf ω k * ratBasis ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← trace_dualOf_mul_coe, ratBasis_apply]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem dualOf_mem_dual (k : Fin (finrank ℚ F)) :
    dualOf ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := trace_dualOf_mul_coe ω k a
  simpa using h.symm

private theorem exists_eq_mul_dualOf (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * dualOf ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (dualOf_mem_dual ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

end Dual

section House
variable {F : Type} [Field F] [NumberField F]

private theorem trace_eq_sum_mult (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

private theorem house_le_of_forall (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private theorem house_le_of_trace_le (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) :
    house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := house_le_of_forall y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with hg0' | hgpos
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hd1 : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := coverRadius F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, coverRadius]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have hne : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have htle : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, hne, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hgpos.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, hclose⟩ := idealCovering F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have hnear : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := hclose w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) :=
        fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have htw : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), htw]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine house_le_of_forall _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (htle w) (hnear w)
  have hpair : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hne, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hgpos.ne']
    · simp
  have hlow : ∀ w : InfinitePlace F,
      (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) =
        w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (hnear w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have htr : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [trace_eq_sum_mult]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) =
        (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hpair, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hRg : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hlow w) (by positivity)
  have hup := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at htr hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

end House

theorem traceDualOfGoodBasis_holds : TraceDualOfGoodBasis := by
  intro F _ _ ω hω
  refine ⟨fun k => dualOf ω k, fun j k => ?_, sum_mul_dualOf ω, mul_dualOf ω, fun k => ?_,
    fun δ hδ k => exists_eq_mul_dualOf ω δ hδ k⟩
  · rw [← ratBasis_apply]
    exact trace_dualOf_mul_ratBasis ω k j
  · refine house_le_of_trace_le _ _ (Real.exp_pos _).le fun a => ?_
    rw [trace_dualOf_mul_coe]
    have h := hω.repr_le a k
    push_cast
    exact h

end AbcNumberFields.DegreeFree
