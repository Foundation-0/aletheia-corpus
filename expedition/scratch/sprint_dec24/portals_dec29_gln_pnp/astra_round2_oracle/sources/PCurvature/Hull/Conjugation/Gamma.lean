import GaussianModel.QuaternionForms.Cone.ExplicitFormula.GammaFactors
import GaussianModel.QuaternionForms.Cone.ExplicitFormula.LocalTerms
import GaussianModel.QuaternionForms.WeilGroup.NumberFields.Defs

namespace PCurvatureTheory.Hull.Conjugation
open Complex Set MeasureTheory Filter GaussianFoundations Zeros LFun GaussianFoundations.Statement Motives Conductors QuaternionForms.Cone NumberField
open ArithmeticFunction (vonMangoldt)

variable {K : Type} [Field K] [NumberField K] {a c : ℝ → ℂ}

theorem gamma_terms {ψ : Hecke K} {r m Λ Λ'} (h : Completes a r Λ) (xi : ψ.IsXi m 0 Λ') (g : Arch c ψ.gamma)
    (terms : ∀ p : ℕ, p.Prime → ∀ j > 0, Real.log p * a (Real.log (p ^ j : ℕ)) = ψ.mangoldt (p ^ j)) : ∀ᵐ ξ, 0 < ξ → a ξ = c ξ := by
  obtain ⟨_, k, -⟩ := exists_completes xi
  obtain ⟨B₀, A₀, e₀⟩ := h.eq
  obtain ⟨me, ⟨d, bd⟩, B, A, e⟩ := Arch.mul ⟨h.measurable, h.bound, B₀ - Real.log ψ.level / 2, A₀, fun _ _ => rfl⟩ g.inv
  have coeff : logCoeff a = ψ.logCoeff := funext fun n => by
    by_cases q : IsPrimePow n
    · have ne := ofReal_ne_zero.2 (Real.log_pos (x := n) (mod_cast q.one_lt)).ne'
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).1 q
      rw [logCoeff, ofReal_div, div_mul_eq_mul_div, vonMangoldt_pow hp hj, terms p hp j hj, Hecke.mangoldt, LSeries.logMul, ← natCast_log,
        mul_div_cancel_left₀ _ ne]
    · have : HeckeCharacters₂.powers K n = ∅ := Finset.eq_empty_of_forall_notMem fun x k => q (HeckeCharacters₂.mem_powers.1 k ▸ (HeckeCharacters₂.isPrimePow_absNorm x.1).pow x.2.ne_zero)
      simp [logCoeff, Hecke.logCoeff, this, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 q]
  have d₁ (s : ℂ) (p : 0 < s.re) := (hasDerivAt_archimedean_k0 me bd p).fun_add ((hasDerivAt_const_mul (x := s) B).add_const A)
  have D : DifferentiableOn ℂ _ {s : ℂ | 0 < s.re} := fun s p => (d₁ s p).differentiableAt.differentiableWithinAt
  obtain ⟨_, arg⟩ := h.const_arg k D.continuousOn fun _ => h.eq_mul k D fun s l => by
    have := g.ne_zero (one_pos.trans l)
    simp only [← e s (one_pos.trans l), e₀ s l, xi.eq l, ψ.series_eq_exp l, Hecke.factor, logLocalFactorProduct, coeff, ofReal_zero, zero_mul, sub_zero, Pi.mul_apply,
      Pi.inv_apply, sub_mul B₀, exp_add, exp_sub]
    field_simp
  have := ae_zero_of_real (μ := volume) ((dom_k2.integrable_mul (s := 1 / 2) me bd (by simp)).integrable_indicator measurableSet_Ioi)
    (fun ξ l => indicator_of_notMem l.not_gt _) fun s l => by
      refine .trans ?_ (of_const_arg (s := 1 / 2 - s) d₁ (fun _ p => (hasDerivAt_archimedean_k1 me bd p).add_const B) arg (by simp [l])).2
      rw [arch, ← integral_indicator measurableSet_Ioi]
      congr 2; ext ξ
      by_cases p : ξ ∈ Ioi 0
      · simp only [indicator_of_mem p, k2, show -(1 / 2 - s) * ξ = -(1 / 2) * ξ + s * ξ by ring, exp_add]; ring
      · simp only [indicator_of_notMem p, zero_mul]
  filter_upwards [this] with ξ z p
  have : k2 (1 / 2) ξ ≠ 0 := div_ne_zero (by simp [p.ne']) (mod_cast (primeDensity_pos p).ne')
  simpa [p, this, add_neg_eq_zero, -one_div] using z p

theorem arch_prod {ι : Type} (s : Finset ι) {a : ι → ℝ → ℂ} {f : ι → ℂ → ℂ} (h : ∀ i, Arch (a i) (f i)) :
    Arch (∑ i ∈ s, a i ·) (∏ i ∈ s, f i ·) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons i _ _ k => simpa only [Finset.sum_cons, Finset.prod_cons] using! (h i).mul k

theorem exists_arch {w : InfinitePlace K} (h : ¬w.IsReal) : ∃ c, Arch c (1 : Hecke K).gamma ∧ ∀ ξ > 0, (c ξ).re < Module.finrank ℚ K := by
  have e (v) (i : ℕ) (ξ) : (decay ((1 : Hecke K).shift v + i) ξ).re = Real.exp (-(i * |ξ|)) := by simp [Hecke.shift, Hecke.order, decay, exp_re]
  refine ⟨_, arch_prod .univ fun v : InfinitePlace K => arch_prod (.range v.mult) fun i : ℕ =>
    .gammaℝ (κ := (1 : Hecke K).shift v + i) (add_nonneg (Hecke.shift_re _ v) (by simp)), fun ξ p => ?_⟩
  have le (i : ℕ) : Real.exp (-(i * |ξ|)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  simp only [re_sum, e]
  refine (Finset.sum_lt_sum (g := fun v : InfinitePlace K => ∑ _ ∈ .range v.mult, (1 : ℝ)) (fun v _ => Finset.sum_le_sum fun i _ => le i)
    ⟨w, by simp, Finset.sum_lt_sum (fun i _ => le i) ⟨1, by simp [InfinitePlace.mult, h], by simp [p.ne']⟩⟩).trans_eq ?_
  simp [← InfinitePlace.sum_mult_eq]

variable {Z : Flow} {κ : Measure Z} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {γ : Z →ₜ* GalQ}

theorem not_ae_lt (h : Splits κ D μ) (full : Full κ) {σ} (t : IsTerms κ σ a) {n : ℝ} (char : ∀ z ∈ D none, σ.char z = n) :
    ¬∀ᵐ ξ, 0 < ξ → (a ξ).re < n := fun lt => by
  have ma := t.measurable
  let s := Icc 1 2 ∩ (Spot.own none ∩ {ξ | (a ξ).re < n})
  have m : MeasurableSet s := measurableSet_Icc.inter ((Spot.measurableSet _).inter (measurableSet_lt (by fun_prop) measurable_const))
  have pos : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ m => one_pos.trans_le m.1
  have p : s ⊆ Ioi 0 := inter_subset_left.trans pos
  have fin : primeMeasure s ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (primeMeasure_lt_top isCompact_Icc pos).ne
  have := isFiniteMeasure_restrict.2 fin
  have int : IntegrableOn (fun ξ => n - a ξ) s primeMeasure := (integrable_const _).sub (.of_bound ma.aestronglyMeasurable _ (.of_forall t.bound))
  have map : ((μ none).restrict (Z.pos ⁻¹' s)).map Z.pos = primeMeasure.restrict s := by
    rw [← Measure.restrict_map Z.measurable_pos m, ← Measure.restrict_restrict_of_subset p, h.map_pos,
      Measure.restrict_restrict_of_subset (s := s) fun _ m => m.2.1, ← full, Measure.restrict_restrict_of_subset p]
  have zero : ∫ ξ in s, (n - a ξ) ∂primeMeasure = 0 := by
    rw [← map, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), ← h.mean none t m p fin]
    exact integral_congr_ae (ae_restrict_of_ae ((h.mem none).mono fun z k => by simp only [char z k.1]))
  have ae := (ae_restrict_iff' m).1 ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem m fun ξ k => by simpa using k.2.2.out.le) int.re).1
    (by rw [integral_re int, zero, map_zero]))
  refine absurd (measure_eq_zero_iff_ae_notMem.2 ?_ : volume (Icc (1 : ℝ) 2) = 0) (by simp)
  filter_upwards [lt, Spot.ae_mem_own_none_of_noAtoms (ν := volume) (by simp),
    (ae_restrict_iff' measurableSet_Ioi).1 ((ae_withDensity_iff (by fun_prop)).1 (ae_add_measure_iff.1 ae).1)] with ξ lt own e k
  have p := pos k
  exact (lt p).ne' (by simpa [sub_eq_zero] using e p (ENNReal.ofReal_pos.2 (inv_pos.2 (primeDensity_pos p))).ne' ⟨k, own p, lt p⟩)

theorem isReal (h : QuaternionForms.Weil.IsTower γ D μ) (F : IntermediateField ℚ Qbar) [NumberField F]
    (fix : ∀ z ∈ D none, ∀ x : GalQ ⧸ F.fixingSubgroup, γ z • x = x) (w : InfinitePlace F) : w.IsReal := by_contra fun n => by
  obtain ⟨𝓔, κ, S, set, splits⟩ := h.splits
  have cross : IsCrossing κ S := ⟨⟨𝓔, set.crosses, set.gives⟩, set.integral⟩
  obtain ⟨σ, char⟩ := (reciprocal_field F).1.exists_unitaryRep_char_eq₂ γ
  obtain ⟨a, t⟩ := cross.exists_terms σ
  obtain ⟨_, _, -, formula⟩ := t.formula
  obtain ⟨_, _, xi⟩ := (1 : Hecke F).exists_xi_zero (Hecke.primitive_of_top _ rfl) (congrFun Hecke.one_t _)
  obtain ⟨c, g, lt⟩ := exists_arch n
  refine not_ae_lt splits cross.full t (n := Module.finrank ℚ F) (fun z m => ?_)
    ((gamma_terms (completes_product formula) xi g fun p hp j pos => ?_).mono fun ξ e p => e p ▸ lt ξ p)
  · simp only [char]
    rw [eq_univ_of_forall (s := MulAction.fixedBy _ _) (fix z m), ncard_univ, F.finrank_eq_fixingSubgroup_index]; rfl
  have := set.finite hp pos
  have mean := t.mean (.singleton (j * Real.log p)) (by simpa [hp.log_pos]) (by simp [atom_eq hp pos])
  rw [setIntegral_congr_fun (g := fun z => σ.char z - a (j * Real.log p)) (Z.measurable_pos (.singleton _)) fun z (e : _ = _) => by simp only [e], ← slice,
    integral_sub (.of_bound (by fun_prop) _ (.of_forall σ.norm_char_le)) (integrable_const _), char, (set.compare (reciprocal_field F) xi).1 p hp j pos,
    integral_const, set.real_univ hp pos, sub_eq_zero] at mean
  rw [mean, Nat.cast_pow, Real.log_pow, real_smul]

theorem apply_eq_or {i : Qbar} (sq : i ^ 2 = -1) (g : GalQ) : g i = i ∨ g i = -i := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sq]; simp)

theorem exists_conj (h : QuaternionForms.Weil.IsTower γ D μ) {i : Qbar} (sq : i ^ 2 = -1) : ∃ z ∈ D none, γ z i = -i := by
  by_contra! no
  obtain ⟨F, _, e⟩ := exists_fixed (stabilizer_isOpen_of_isIntegral (K := ℚ) i)
  have mem : i ∈ F := (InfiniteGalois.fixedField_fixingSubgroup F).le fun g => e.le g.2
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := sq_nonneg (w.embedding_of_isReal (isReal h F (fun z m => QuotientGroup.forall_mk.2 fun x => (QuotientGroup.eq.2 (e.ge ?_)).symm) w) ⟨i, mem⟩)
  · rw [← map_pow, show (⟨i, mem⟩ : F) ^ 2 = -1 from Subtype.ext sq] at this; norm_num at this
  have fix := (apply_eq_or sq (γ z)).resolve_right (no z m)
  refine x.symm_apply_eq.2 (show γ z (x i) = _ from ?_)
  obtain k | k := apply_eq_or sq x <;> simp [k, fix]

end PCurvatureTheory.Hull.Conjugation
