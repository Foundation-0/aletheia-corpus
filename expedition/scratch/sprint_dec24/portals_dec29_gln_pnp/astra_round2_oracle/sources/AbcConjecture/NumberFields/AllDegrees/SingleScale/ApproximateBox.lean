import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (law)
open AbcNumberFields.E.Scale (app)

namespace ScaleBox

private theorem exp_div_exp_le {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem boxLaw_real_big (z₁ : ℝ) :
    (boxLaw z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [boxLaw, uniformOn_real (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mul_abs_ediv_le (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have r0 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have r0' : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast r0
  have r1' : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg r0']; linarith

theorem totalVariation_add_mul_boxLaw_le (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    tv (((boxLaw z₁).prod (boxLaw (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (boxLaw z) ≤
      8 * Real.exp (-x) := by
  set p := boxLaw (z - Real.log u)
  set q := boxLaw z₁ with hq
  have hu1 : 1 ≤ u := hu
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := resLaw_prob (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hsh
  set rd : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set cb : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = cb ∘ rd ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hsh]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (rd ∘ sh)).map cb := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log huR]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_div_exp_le h₂
  have hE2 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log huR]
    exact exp_div_exp_le h₁
  have hE3 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hE1
  have hexp : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log huR]
  have hA : tv ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := totalVariation_shear_le p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hv => ?_
    · rw [hq, boxLaw_real_big, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hv
      refine (totalVariation_boxLaw_shift_le _ _).trans ?_
      rw [hexp, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mul_abs_ediv_le v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hrdq : (p.prod q).map rd = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      tv ((p.prod q).map (rd ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hrdq]
    exact (totalVariation_map_le _ _ rd).trans hA
  have := divLaw_prob z hu1
  have hC : tv (p.prod (q.map fun y => y % (u : ℤ))) (divLaw z u) ≤ 2 * Real.exp (-x) := by
    refine (totalVariation_prod_le _ _ _ _).trans ?_
    rw [totalVariation_self, zero_add]
    refine (totalVariation_boxLaw_emod_le z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : tv ((divLaw z u).map cb) (boxLaw z) ≤ 2 * Real.exp (-x) := by
    refine (totalVariation_divLaw_boxLaw_le z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (totalVariation_map_le _ _ cb).trans ((totalVariation_triangle _ _ _).trans (add_le_add hB hC))
  have := totalVariation_triangle (((p.prod q).map (rd ∘ sh)).map cb) ((divLaw z u).map cb) (boxLaw z)
  linarith

theorem map_pi_sumElim {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => boxLaw (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((boxLaw (z₁ α)).prod (boxLaw (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => boxLaw (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => boxLaw (z₁ α)).prod
        (Measure.pi fun α => boxLaw (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ProductLaws.prod_map_sumElim]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => boxLaw (z₁ α))
    (fun α => boxLaw (z α - Real.log u))).map_eq
  have e3 := Measure.pi_map_pi (μ := fun α => (boxLaw (z₁ α)).prod (boxLaw (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← e3]
  rfl

end ScaleBox

open ScaleBox in
theorem scaleBoxOf : ScaleBoxOf := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (law Z) := by
    unfold law
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).pair (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hlaw : law (app (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (law Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold law
    rw [Measure.map_map Measurable.of_discrete (tuple_measurable hc.1)]
    rfl
  have h0 := (totalVariation_map_le _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (totalVariation_pi_le _ (fun α => boxLaw (z α))).trans
    (Finset.sum_le_sum fun α _ => totalVariation_add_mul_boxLaw_le (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← map_pi_sumElim] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hlaw]
  have h2 := totalVariation_triangle ((law Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => boxLaw (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => boxLaw (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end AbcNumberFields.DegreeFree.Layer
