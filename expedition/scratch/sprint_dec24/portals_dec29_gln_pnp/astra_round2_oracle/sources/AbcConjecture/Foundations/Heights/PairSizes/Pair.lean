module

public import AbcConjecture.Foundations.Heights.Variables.Shear
import AbcConjecture.Foundations.Heights.ProductLaws.BoxLaw

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AbcFoundations.Heights.PairSizes

section General
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem totalVariation_map_comp_le_add {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : tv (p.map f) q ≤ ε) (h' : tv (q.map g) r ≤ ε') : tv (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := totalVariation_map_le (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (totalVariation_triangle _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem uniformOn_map_injOn {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniformOn_real hA,
    uniformOn_real (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem totalVariation_prod_map_fst_le (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    tv ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ tv (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using totalVariation_prod_le (p.map f) p' q q

theorem totalVariation_prod_map_snd_le (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    tv ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ tv (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using totalVariation_prod_le p p (q.map f) q'

theorem prod_regroup (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end General

theorem resLaw_map_affine {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (resLaw Q).map (fun r => (a * r + m) % Q) = resLaw Q := by
  have hQ0 : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ hQ0.ne', Int.emod_lt_of_pos _ hQ0⟩
  rw [resLaw, uniformOn_map_injOn (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem totalVariation_sub_emod_le (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    tv (p.map fun x => (m - x) % Q) (resLaw Q) ≤ tv (p.map fun x => x % Q) (resLaw Q) := by
  have := resLaw_prob hQ
  have h := totalVariation_map_comp_le_add (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (tv · _) (resLaw_map_affine hQ (a := -1) isCoprime_one_right.neg_right m)).trans (totalVariation_self _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem totalVariation_residue_pair_le (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    tv ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((resLaw Q).prod (resLaw Q')) ≤
      tv (p.map fun x => x % Q) (resLaw Q) + tv (q.map fun x => x % Q') (resLaw Q') := by
  have := resLaw_prob hQ
  have := resLaw_prob hQ'
  have h₀ : tv ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, totalVariation_self]
  have h₁ := totalVariation_shear_le q (resLaw Q') p (fun v x => (g v - x) % Q') ∅ (totalVariation_nonneg _ _)
    fun v _ => totalVariation_sub_emod_le q hQ' (g v)
  have h₂ : tv (((resLaw Q').prod p).map Prod.swap) (p.prod (resLaw Q')) ≤ 0 := by rw [Measure.prod_swap, totalVariation_self]
  have h := totalVariation_map_comp_le_add (totalVariation_map_comp_le_add (totalVariation_map_comp_le_add h₀ h₁) h₂) (totalVariation_prod_map_fst_le p (resLaw Q) (resLaw Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem abs_mul_ediv_le {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hv : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem totalVariation_pair_le (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    tv (((boxLaw x).prod (boxLaw y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((boxLaw (x + Real.log c)).prod (boxLaw (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := resLaw_prob hc1
  have h₁ := totalVariation_shear_le (boxLaw x) (boxLaw x) (boxLaw y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v hv =>
      (totalVariation_boxLaw_shift_le x _).trans (by gcongr; exact abs_mul_ediv_le hc (not_lt.1 hv))
  rw [measureReal_def, ProductLaws.boxLaw_outside, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (totalVariation_prod_map_snd_le (boxLaw x) (boxLaw y) (divLaw y c) _).trans (totalVariation_boxLaw_divLaw_le y hc)
  have h₃ : tv (((boxLaw x).prod (divLaw y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((boxLaw x).prod (divLaw y c)) ≤ 0 := by
    refine (totalVariation_prod_map_snd_le _ _ _ _).trans ((totalVariation_prod_map_snd_le _ _ _ _).trans ?_)
    rw [resLaw_map_affine hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), totalVariation_self]
  have h₄ : tv (((boxLaw x).prod (divLaw y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((divLaw (x + Real.log c) c).prod (boxLaw (y - Real.log c))) ≤ 0 := by
    rw [prod_regroup, divLaw, add_sub_cancel_right, totalVariation_self]
  have h₅ := (totalVariation_prod_map_fst_le _ _ (boxLaw (y - Real.log c)) _).trans (totalVariation_divLaw_boxLaw_le (x + Real.log c) hc)
  have h := totalVariation_map_comp_le_add (totalVariation_map_comp_le_add (totalVariation_map_comp_le_add (totalVariation_map_comp_le_add h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem totalVariation_pair_fst_le (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    tv (((boxLaw x).prod (boxLaw y)).map fun v => (c : ℤ) * v.1 + a * v.2) (boxLaw (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : tv (((boxLaw (x + Real.log c)).prod (boxLaw (y - Real.log c))).map Prod.fst)
      (boxLaw (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, totalVariation_self]
  simpa only [add_zero] using totalVariation_map_comp_le_add (totalVariation_pair_le x y hc hac) h₁

theorem totalVariation_pair_residues_le (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    tv (((boxLaw x).prod (boxLaw y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((resLaw Q).prod (resLaw Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (tv ((boxLaw (x + Real.log u)).map fun t => t % Q) (resLaw Q) +
          tv ((boxLaw (y - Real.log u)).map fun t => t % Q') (resLaw Q')) := by
  have := resLaw_prob hQ
  have := resLaw_prob hQ'
  have h := totalVariation_map_comp_le_add (totalVariation_pair_le x y hu (Nat.coprime_one_left u)) (totalVariation_residue_pair_le _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section Glue
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def glue (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem map_glue (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      glue = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : glue ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [glue, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem totalVariation_pairs_le_sum (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    tv ((Measure.pi μ).map fun v =>
        glue (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, tv (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, tv ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := totalVariation_map_le
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) glue
  rw [map_glue, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← map_glue μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (totalVariation_prod_le _ _ _ _).trans (add_le_add (totalVariation_pi_le _ _) (totalVariation_pi_le _ _))
end Glue

end AbcFoundations.Heights.PairSizes
