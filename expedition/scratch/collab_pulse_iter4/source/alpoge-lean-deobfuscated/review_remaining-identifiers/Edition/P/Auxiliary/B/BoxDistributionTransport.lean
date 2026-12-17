/- Reading edition
Proves total variation inequalities for composed, product and rearranged probability
measures, invariance of uniform residues under affine maps, and estimates for linear
changes of variables between box-uniform integer distributions.
-/

module
public import P.Auxiliary.J.JointBoxLawShiftAndResidues
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxesPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.GrowthScaleModels.Encoding2

section ImportedGeneralCase
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

omit [DiscreteMeasurableSpace β] in
private theorem isProbabilityMeasure_map (p : Measure α) [IsProbabilityMeasure p] (f : α → β) :
    IsProbabilityMeasure (p.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem map_comp_error_le_add {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : totalVariationDistance (p.map f) q ≤ ε) (h' : totalVariationDistance (q.map g) r ≤ ε') : totalVariationDistance (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have := isProbabilityMeasure_map p f
  have := isProbabilityMeasure_map q g
  have := isProbabilityMeasure_map (p.map f) g
  rw [show p.map (fun x => g (f x)) = (p.map f).map g from
    (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm]
  exact (total_variation_triangle _ (q.map g) _).trans (add_le_add ((total_variation_map_le _ _ g).trans h) h')

theorem map_uniformOn_of_injOn {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply Measurable.of_discrete hS, uniformOn_real_eq_ncard_div hA,
    uniformOn_real_eq_ncard_div (hA.image f), ← Set.image_inter_preimage,
    (hf.mono Set.inter_subset_left).ncard_image, hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem prod_map_left_error_le (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    totalVariationDistance ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ totalVariationDistance (p.map f) p' := by
  have := isProbabilityMeasure_map p f
  rw [← Measure.map_prod_map p q Measurable.of_discrete measurable_id, Measure.map_id]
  exact (total_variation_prod_le _ _ _ _).trans_eq (by rw [total_variation_self, add_zero])

theorem prod_map_right_error_le (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    totalVariationDistance ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ totalVariationDistance (q.map f) q' := by
  have := isProbabilityMeasure_map q f
  rw [← Measure.map_prod_map p q measurable_id Measurable.of_discrete, Measure.map_id]
  exact (total_variation_prod_le _ _ _ _).trans_eq (by rw [total_variation_self, zero_add])

theorem map_prod_reassoc_swap (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun ⟨⟨a, c⟩, b⟩ => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {((a, c), b)} = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    tauto
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), e, Measure.prod_prod,
    Measure.prod_prod, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  ring
end ImportedGeneralCase

private theorem abs_int_div_le_exp_add_one {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hWitness : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (((a * v / c : ℤ)) : ℝ) * c ≤ a * v := by exact_mod_cast Int.ediv_mul_le _ (by omega)
  have h₂ : (a * v : ℝ) < (((a * v / c : ℤ)) + 1) * c := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self _ (by omega)
  have h₃ := abs_le.mp hWitness
  have h₄ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h₅ := mul_le_mul_of_nonneg_left h₃.1 h₄
  have h₆ := mul_le_mul_of_nonneg_left h₃.2 h₄
  have key : |((a * v / c : ℤ) : ℝ) * c| ≤ a * Real.exp y + c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_add_one hc'.ne', le_div_iff₀ hc']
  rwa [abs_mul, abs_of_pos hc'] at key

theorem map_uniform_residue_affine {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (uniformMod Q).map (fun r => (a * r + m) % Q) = uniformMod Q := by
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := by
    intro r hr s hs h
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd (h : Int.ModEq Q (a * r + m) (a * s + m))
      rwa [show a * s + m - (a * r + m) = a * (s - r) by ring] at this
    have h₂ : r % Q = s % Q := Int.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) :=
    fun r _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  show (uniformOn (Set.Ico 0 Q)).map _ = uniformOn (Set.Ico 0 Q)
  rw [map_uniformOn_of_injOn (Set.finite_Ico 0 Q) hinj,
    (((Set.finite_Ico 0 Q).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).image_eq]

theorem sub_mod_uniform_error_le (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    totalVariationDistance (p.map fun x => (m - x) % Q) (uniformMod Q) ≤ totalVariationDistance (p.map fun x => x % Q) (uniformMod Q) := by
  have := isProbabilityMeasure_uniformMod hQ
  have := isProbabilityMeasure_map p fun x => x % Q
  have e : p.map (fun x => (m - x) % Q) = (p.map fun x => x % Q).map fun r => (-1 * r + m) % Q := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext x
    rw [Function.comp_apply, show -1 * (x % Q) + m = m - x + Q * (x / Q) by
      linarith [Int.mul_ediv_add_emod x Q], Int.add_mul_emod_self_left]
  rw [e]
  conv_lhs => rw [← map_uniform_residue_affine hQ isCoprime_one_right.neg_right m]
  exact total_variation_map_le _ _ _

theorem paired_mod_sub_error_le (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    totalVariationDistance ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((uniformMod Q).prod (uniformMod Q')) ≤
      totalVariationDistance (p.map fun x => x % Q) (uniformMod Q) + totalVariationDistance (q.map fun x => x % Q') (uniformMod Q') := by
  have := isProbabilityMeasure_uniformMod hQ
  have := isProbabilityMeasure_uniformMod hQ'
  set H : ℤ × ℤ → ℤ × ℤ := fun w => (w.2 % Q, w.1)
  have := isProbabilityMeasure_map (q.prod p) fun c => ((g c.2 - c.1) % Q', c.2)
  have := isProbabilityMeasure_map ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)) H
  have := isProbabilityMeasure_map ((uniformMod Q').prod p) H
  have hS := tvDist_skew_prod_le q (uniformMod Q') p (fun L t => (g L - t) % Q') ∅ (total_variation_nonneg _ _)
    fun L _ => sub_mod_uniform_error_le q hQ' (g L)
  rw [measureReal_empty, add_zero] at hS
  have e₁ : (p.prod q).map (fun v => (v.1 % Q, (g v.1 - v.2) % Q')) =
      ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H := by
    rw [← Measure.prod_swap (μ := p) (ν := q), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e₂ : ((uniformMod Q').prod p).map H = (p.prod (uniformMod Q')).map (Prod.map (· % Q) id) := by
    rw [← Measure.prod_swap (μ := p) (ν := uniformMod Q'), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete]
    rfl
  have h₁ := (total_variation_map_le _ _ H).trans hS
  have h₂ := prod_map_left_error_le p (uniformMod Q) (uniformMod Q') (· % Q)
  rw [← e₂] at h₂
  rw [e₁]
  linarith [total_variation_triangle (((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H)
    (((uniformMod Q').prod p).map H) ((uniformMod Q).prod (uniformMod Q'))]

theorem linear_form_quotient_box_error_le (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    totalVariationDistance (((uniformExpIntervalMeasure x).prod (uniformExpIntervalMeasure y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((uniformExpIntervalMeasure (x + Real.log c)).prod (uniformExpIntervalMeasure (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc₀ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbabilityMeasure_uniformMod hc₀
  have := isProbabilityMeasure_quotRemModel y hc
  set P := (uniformExpIntervalMeasure x).prod (uniformExpIntervalMeasure y)
  set s : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + a * v.2 / c, v.2) with hs
  have h₁ : totalVariationDistance (P.map s) P ≤ 2 * (a * Real.exp y / c + 1) / Real.exp x := by
    have := tvDist_skew_prod_le (uniformExpIntervalMeasure x) (uniformExpIntervalMeasure x) (uniformExpIntervalMeasure y) (fun v t => t + a * v / c)
      {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity)
      fun v hWitness => (tvDist_box_translate_le x _).trans (by gcongr; exact abs_int_div_le_exp_add_one hc (not_lt.mp hWitness))
    rwa [measureReal_def, PiMeasureBox.box_measure_outside_zero, ENNReal.toReal_zero, add_zero] at this
  set G : ℤ × ℤ → ℤ × ℤ := fun w => (c * w.1 + a * w.2 % c, w.2 / c) with hG
  have hFunEq : (fun v : ℤ × ℤ => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ))) = G ∘ s := by
    funext v
    have := Int.mul_ediv_add_emod ((a : ℤ) * v.2) c
    simp only [hG, hs, Function.comp, Prod.mk.injEq, and_true]
    linarith
  set H : ℤ × (ℤ × ℤ) → ℤ × ℤ := fun w => (c * w.1 + a * w.2.2 % c, w.2.1) with hH
  have hGH :
      P.map G = ((uniformExpIntervalMeasure x).prod ((uniformExpIntervalMeasure y).map fun t => (t / (c : ℤ), t % (c : ℤ)))).map H := by
    conv_rhs => rw [← Measure.map_id (μ := uniformExpIntervalMeasure x)]
    rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext w
    simp only [hG, hH, Function.comp, Prod.map, id, Prod.mk.injEq, and_true]
    rw [Int.mul_emod, Int.mul_emod (a : ℤ) (w.2 % c), Int.emod_emod]
  set M := (uniformExpIntervalMeasure x).prod (quotRemModel y c)
  have h₂ : totalVariationDistance (P.map G) (M.map H) ≤ 2 * c / Real.exp y := by
    rw [hGH]
    refine ((total_variation_map_le _ _ _).trans (total_variation_prod_le _ _ _ _)).trans ?_
    rw [total_variation_self, zero_add]
    exact tvDist_box_divMod_le y hc
  have hMapEq : M.map H = (((uniformExpIntervalMeasure x).prod (uniformMod c)).map fun w => (c : ℤ) * w.1 + w.2).prod
      (uniformExpIntervalMeasure (y - Real.log c)) := by
    have hMapModEq : ((uniformExpIntervalMeasure x).prod (uniformMod c)).map (fun w => (c : ℤ) * w.1 + a * w.2 % c) =
        ((uniformExpIntervalMeasure x).prod (uniformMod c)).map fun w => (c : ℤ) * w.1 + w.2 := by
      conv_rhs => rw [← map_uniform_residue_affine hc₀ (Nat.isCoprime_iff_coprime.mpr hac.symm) 0,
        ← Measure.map_id (μ := uniformExpIntervalMeasure x)]
      rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext w
      simp
    rw [← hMapModEq, ← Measure.map_id (μ := uniformExpIntervalMeasure (y - Real.log c)),
      Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, ← map_prod_reassoc_swap,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have h₃ : totalVariationDistance (M.map H) ((uniformExpIntervalMeasure (x + Real.log c)).prod (uniformExpIntervalMeasure (y - Real.log c))) ≤
      2 * c / Real.exp (x + Real.log c) := by
    rw [hMapEq]
    refine (total_variation_prod_le _ _ _ _).trans ?_
    rw [total_variation_self, add_zero]
    have := tvDist_quotRemModel_reconstruct_le (x + Real.log c) hc
    rwa [show quotRemModel (x + Real.log c) c = (uniformExpIntervalMeasure (x + Real.log c - Real.log c)).prod (uniformMod c)
      from rfl, add_sub_cancel_right] at this
  rw [hFunEq, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  set T := (uniformExpIntervalMeasure (x + Real.log c)).prod (uniformExpIntervalMeasure (y - Real.log c))
  linarith [total_variation_triangle ((P.map s).map G) (P.map G) T, total_variation_triangle (P.map G) (M.map H) T,
    (total_variation_map_le _ _ G).trans h₁]

theorem linear_form_box_error_le (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    totalVariationDistance (((uniformExpIntervalMeasure x).prod (uniformExpIntervalMeasure y)).map fun v => (c : ℤ) * v.1 + a * v.2) (uniformExpIntervalMeasure (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  refine le_trans (le_of_eq ?_) ((total_variation_map_le _ _ Prod.fst).trans (linear_form_quotient_box_error_le x y hc hac))
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

theorem linear_form_pair_mod_error_le (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    totalVariationDistance (((uniformExpIntervalMeasure x).prod (uniformExpIntervalMeasure y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((uniformMod Q).prod (uniformMod Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (totalVariationDistance ((uniformExpIntervalMeasure (x + Real.log u)).map fun t => t % Q) (uniformMod Q) +
          totalVariationDistance ((uniformExpIntervalMeasure (y - Real.log u)).map fun t => t % Q') (uniformMod Q')) := by
  have := isProbabilityMeasure_uniformMod hQ
  have := isProbabilityMeasure_uniformMod hQ'
  have huNe : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  set F : ℤ × ℤ → ℤ × ℤ := fun v => ((u : ℤ) * v.1 + ((1 : ℕ) : ℤ) * v.2, v.2 / (u : ℤ))
  set R : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 % Q, (w.1 / (u : ℤ) - w.2) % Q')
  have hCompEq : (fun v : ℤ × ℤ => ((u * v.1 + v.2) % Q, v.1 % Q')) = R ∘ F := by
    funext v
    simp only [R, F, Function.comp, Nat.cast_one, one_mul, Prod.mk.injEq, true_and]
    rw [add_comm, Int.add_mul_ediv_left _ _ huNe]
    ring_nf
  rw [hCompEq, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact (total_variation_triangle _ (((uniformExpIntervalMeasure (x + Real.log u)).prod (uniformExpIntervalMeasure (y - Real.log u))).map R) _).trans
    (add_le_add ((total_variation_map_le _ _ _).trans (linear_form_quotient_box_error_le x y hu (Nat.coprime_one_left u)))
      (paired_mod_sub_error_le _ _ hQ hQ' fun L => L / (u : ℤ)))

section FiniteIndexTypes
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def exists_pow_eval_lower_bound (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem map_paired_prod_eq_pi (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      exists_pow_eval_lower_bound = Measure.pi μ := by
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hpre : exists_pow_eval_lower_bound ⁻¹' Set.univ.pi s = (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ
      Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [exists_pow_eval_lower_bound, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem pi_block_map_error_le_sum (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    totalVariationDistance ((Measure.pi μ).map fun v =>
             exists_pow_eval_lower_bound (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, totalVariationDistance (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, totalVariationDistance ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have e : (Measure.pi μ).map (fun v =>
        exists_pow_eval_lower_bound (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) =
      ((Measure.pi fun k => ((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)).prod
        (Measure.pi fun β => (μ (.inr (.inr β))).map (ψ β))).map exists_pow_eval_lower_bound := by
    rw [← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      ← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, ← map_paired_prod_eq_pi μ,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [e, ← map_paired_prod_eq_pi ν]
  exact (total_variation_map_le _ _ _).trans ((total_variation_prod_le _ _ _ _).trans
    (add_le_add (total_variation_pi_le_sum _ _) (total_variation_pi_le_sum _ _)))
end FiniteIndexTypes

end AuxiliaryTheory.GrowthScaleModels.Encoding2
