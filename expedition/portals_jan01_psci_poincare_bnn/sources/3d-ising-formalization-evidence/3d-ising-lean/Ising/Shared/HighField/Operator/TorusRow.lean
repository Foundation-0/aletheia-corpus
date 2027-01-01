import Ising.Shared.HighField.Operator.Row
import Ising.Shared.HighField.Operator.TorusBasic

/-!
# AOO construction, stage S6 (finite torus): evaluation, activities and conditional rows

* `aooWl1Eval t`: evaluation of a weighted `ℓ¹` union series at the configuration `t`
  (`f ↦ Σ_{a ≤ t} f a`), an algebra homomorphism of norm at most one; it commutes with the
  exponential and with `Y ↦ Y / (1 + Y)`;
* `aooTorusAlpha`: the activity `α_i` as an element of the incoming algebra of the torus,
  `‖α_i‖ ≤ 7|z|`, with values `aooAlphaL` at the incoming configurations;
* `aooTorusH`: the conditional increment `H_i(ξ) = U(ξ ∪ {i}) - U(ξ \ {i})` as an element of the
  mixed algebra, of norm `Σ_{A ∋ i} |Uh A|` (which is `‖Uh‖_L` for translation-invariant `Uh`);
* `aooTorusRow`: the row `F_i = Y / (1 + Y)`, `Y = α_i e^{H_i}`, of norm at most `ρ = 21/43`
  when `‖H_i‖ ≤ 1/3`, `|z| ≤ 1/32`, `w ∈ [0, 1]`, Lipschitz in `Uh`, with its values at the
  configurations.
-/

open Finset

namespace Ising3D

/-! ### Evaluation of weighted union series -/

section Eval

variable {ι : Type*} [SemilatticeSup ι] [OrderBot ι] [AooIndex ι] [DecidableEq ι]

/-- Evaluation at the configuration `t`: the algebra homomorphism `f ↦ Σ_{a ≤ t} f a` from the
weighted `ℓ¹` union algebra to `ℂ`. -/
noncomputable def aooWl1Eval (t : ι) : AooWl1 ι →ₐ[ℂ] ℂ where
  toFun f := aooEv f.1 t
  map_one' := congrFun aooEv_one t
  map_mul' f g := congrFun (aooEv_mul f.1 g.1) t
  map_zero' := congrFun aooEv_zero t
  map_add' f g := congrFun (aooEv_add f.1 g.1) t
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    show aooEv (r • (1 : AooFun ι)) t = _
    rw [aooEv_smul, aooEv_one]
    simp

/-- The evaluation at `t` is the evaluation transform of the coefficient family. -/
theorem aooWl1Eval_apply (t : ι) (f : AooWl1 ι) : aooWl1Eval t f = aooEv f.1 t := rfl

/-- The evaluation at a configuration is bounded by the norm. -/
theorem norm_aooWl1Eval_le (t : ι) (f : AooWl1 ι) : ‖aooWl1Eval t f‖ ≤ ‖f‖ := by
  rw [aooWl1Eval_apply, aooWl1_norm_eq]
  calc ‖aooEv f.1 t‖ ≤ ∑ a ∈ AooIndex.lower t, ‖f.1 a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ AooIndex.lower t, AooIndex.wt a * ‖f.1 a‖ :=
        Finset.sum_le_sum fun a _ ↦
          le_mul_of_one_le_left (norm_nonneg _) (AooIndex.one_le_wt a)
    _ ≤ ∑' a, AooIndex.wt a * ‖f.1 a‖ :=
        (aooWl1_summable f).sum_le_tsum _ fun a _ ↦
          mul_nonneg (aooWt_nonneg a) (norm_nonneg _)

/-- The evaluation at `t` as a continuous linear functional of norm at most one. -/
noncomputable def aooWl1EvalCLM (t : ι) : AooWl1 ι →L[ℂ] ℂ :=
  LinearMap.mkContinuous (aooWl1Eval t).toLinearMap 1 fun f ↦ by
    rw [one_mul]
    exact norm_aooWl1Eval_le t f

/-- The continuous linear functional `aooWl1EvalCLM t` is the evaluation at `t`. -/
theorem aooWl1EvalCLM_apply (t : ι) (f : AooWl1 ι) : aooWl1EvalCLM t f = aooWl1Eval t f := rfl

/-- The evaluation at a configuration is continuous. -/
theorem continuous_aooWl1Eval (t : ι) : Continuous (aooWl1Eval t : AooWl1 ι → ℂ) :=
  (aooWl1EvalCLM t).continuous

/-- The evaluation commutes with the exponential. -/
theorem aooWl1Eval_exp (t : ι) (f : AooWl1 ι) :
    aooWl1Eval t (NormedSpace.exp f) = Complex.exp (aooWl1Eval t f) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (aooWl1Eval t) (continuous_aooWl1Eval t) f ?_
  rw [NormedSpace.expSeries_radius_eq_top ℂ (AooWl1 ι)]
  exact edist_lt_top _ _

/-- The evaluation of `Y / (1 + Y)` for `‖Y‖ < 1`. -/
theorem aooWl1Eval_frac (t : ι) {Y : AooWl1 ι} (hY : ‖Y‖ < 1) :
    aooWl1Eval t (Y * Ring.inverse (1 + Y)) = aooWl1Eval t Y / (1 + aooWl1Eval t Y) := by
  have h := congrArg (aooWl1Eval t) (Ring.mul_inverse_cancel _ (aoo_inverse_one_add hY).1)
  rw [map_mul, map_add, map_one] at h
  have hne : 1 + aooWl1Eval t Y ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [map_mul, eq_div_iff hne]
  linear_combination (aooWl1Eval t Y) * h

/-- The evaluation of the monomial `n_a` is the indicator of `{t | a ≤ t}`. -/
theorem aooWl1Eval_aooWl1Single (a t : ι) :
    aooWl1Eval t (aooWl1Single a) = if a ∈ AooIndex.lower t then 1 else 0 :=
  aooEv_aooWl1Single a t

/-- The evaluation at the bottom configuration is the coefficient of the bottom element. -/
theorem aooWl1Eval_bot (f : AooWl1 ι) : aooWl1Eval ⊥ f = f.1 ⊥ := by
  have h : AooIndex.lower (⊥ : ι) = {⊥} := by
    ext a
    rw [AooIndex.mem_lower, le_bot_iff, Finset.mem_singleton]
  rw [aooWl1Eval_apply, aooEv, h, Finset.sum_singleton]

end Eval

section EvalMixed

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The evaluation of an outgoing-constant mixed series is the evaluation of the incoming
series at the incoming configuration. -/
theorem aooWl1Eval_aooWl1Inr (f : AooWl1 (Finset β)) (t : Finset α × Finset β) :
    aooWl1Eval t (aooWl1Inr (α := α) f) = aooWl1Eval t.2 f :=
  aooEv_aooFunInr f.1 t

/-- The evaluation of a mixed series at `(ξ, n)` is the sum over the outgoing sets `C ⊆ ξ` of
the evaluations at `n` of its outgoing coefficients. -/
theorem aooWl1Eval_eq_sum_slice (F : AooWl1 (Finset α × Finset β)) (ξ : Finset α)
    (n : Finset β) :
    aooWl1Eval (ξ, n) F = ∑ C ∈ ξ.powerset, aooWl1Eval n (aooWl1Slice F C) := by
  show ∑ p ∈ ξ.powerset ×ˢ n.powerset, F.1 p = ∑ C ∈ ξ.powerset, ∑ B ∈ n.powerset, F.1 (C, B)
  exact Finset.sum_product _ _ _

/-- The evaluations at `n` of the outgoing coefficients of a mixed series have `ℓ¹` norm at
most the norm of the series. -/
theorem aooWl1_sum_norm_eval_slice_le [Fintype α] (F : AooWl1 (Finset α × Finset β))
    (n : Finset β) : ∑ C : Finset α, ‖aooWl1Eval n (aooWl1Slice F C)‖ ≤ ‖F‖ := by
  rw [← tsum_norm_aooWl1Slice F, tsum_fintype]
  exact Finset.sum_le_sum fun C _ ↦ norm_aooWl1Eval_le n _

/-- The cardinality moment of an incoming series over a finite site set is at most half its
norm: `Σ_B |B| |f_B| ≤ ‖f‖ / 2`. -/
theorem aooWl1_sum_card_mul_norm_le [Fintype β] (f : AooWl1 (Finset β)) :
    ∑ B : Finset β, (B.card : ℝ) * ‖f.1 B‖ ≤ ‖f‖ / 2 := by
  rw [aooWl1_norm_eq, tsum_fintype, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  rw [aooWt_finset]
  nlinarith [norm_nonneg (f.1 B)]

end EvalMixed

/-! ### Activities and conditional increments on the torus -/

variable (L : ℕ) [NeZero L]

/-- The activity `α_i = z ∏_j [v + (1 - v) n_{i + d_j}]`, `v = w²`, as an element of the
incoming algebra of the layer torus. -/
noncomputable def aooTorusAlpha (w : ℝ) (z : ℂ) (i : AooTL L) : AooWl1 (Finset (AooTL L)) :=
  z • ∏ j : Fin 3, (((w ^ 2 : ℝ) : ℂ) • (1 : AooWl1 (Finset (AooTL L))) +
    ((1 - w ^ 2 : ℝ) : ℂ) •
      aooWl1Single {i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L))})

omit [NeZero L] in
/-- **Norm of the torus activity**: `‖α_i‖ ≤ 7|z|` for `w ∈ [0, 1]`. -/
theorem norm_aooTorusAlpha_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : ℂ) (i : AooTL L) :
    ‖aooTorusAlpha L w z i‖ ≤ 7 * ‖z‖ := by
  unfold aooTorusAlpha
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
  set v : ℝ := w ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := pow_le_one₀ hw0 hw1
  have ht0 : 0 ≤ 1 - v := by linarith
  set d : Fin 3 → AooTL L :=
    fun j ↦ i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) with hd
  set m : Fin 3 → AooWl1 (Finset (AooTL L)) := fun j ↦ aooWl1Single {d j} with hm
  have hexp : ∏ j : Fin 3, (((v : ℝ) : ℂ) • (1 : AooWl1 (Finset (AooTL L))) +
        ((1 - v : ℝ) : ℂ) • m j) =
      ((v : ℂ) ^ 3) • (1 : AooWl1 (Finset (AooTL L))) +
        ((v : ℂ) ^ 2 * ((1 - v : ℝ) : ℂ)) • (m 0 + m 1 + m 2) +
        ((v : ℂ) * ((1 - v : ℝ) : ℂ) ^ 2) • (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) +
        (((1 - v : ℝ) : ℂ) ^ 3) • (m 0 * m 1 * m 2) := by
    rw [Fin.prod_univ_three]
    simp only [Algebra.smul_def, map_mul, map_pow, mul_one]
    ring
  have n1 : ∀ j, ‖m j‖ = 3 := by
    intro j
    rw [hm, norm_aooWl1Single, aooWt_finset, Finset.card_singleton]
    norm_num
  have n2 : ∀ j k, ‖m j * m k‖ ≤ 5 := by
    intro j k
    rw [hm, aooWl1Single_mul, norm_aooWl1Single, aooWt_finset]
    have h : ((({d j} : Finset (AooTL L)) ∪ {d k}).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_union_le _ _).trans (by simp)
    linarith
  have n3 : ‖m 0 * m 1 * m 2‖ ≤ 7 := by
    rw [hm, aooWl1Single_mul, aooWl1Single_mul, norm_aooWl1Single, aooWt_finset]
    have h2 : (({d 0} : Finset (AooTL L)) ∪ {d 1}).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by simp)
    have h3 : ((({d 0} : Finset (AooTL L)) ∪ {d 1}) ∪ {d 2}).card ≤ 3 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]
      omega
    have h : (((({d 0} : Finset (AooTL L)) ∪ {d 1}) ∪ {d 2}).card : ℝ) ≤ 3 := by
      exact_mod_cast h3
    linarith
  have hnv : ‖((v : ℝ) : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_of_nonneg hv0]
  have hnt : ‖((1 - v : ℝ) : ℂ)‖ = 1 - v := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  rw [hexp]
  refine (norm_add₄_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_pow, norm_mul, norm_pow, norm_mul,
    norm_pow, norm_pow, hnv, hnt, norm_one]
  have b1 : ‖m 0 + m 1 + m 2‖ ≤ 9 := by
    refine (norm_add₃_le).trans ?_
    rw [n1, n1, n1]
    norm_num
  have b2 : ‖m 0 * m 1 + m 0 * m 2 + m 1 * m 2‖ ≤ 15 := by
    refine (norm_add₃_le).trans ?_
    linarith [n2 0 1, n2 0 2, n2 1 2]
  have c1 : v ^ 2 * (1 - v) * ‖m 0 + m 1 + m 2‖ ≤ v ^ 2 * (1 - v) * 9 :=
    mul_le_mul_of_nonneg_left b1 (by positivity)
  have c2 : v * (1 - v) ^ 2 * ‖m 0 * m 1 + m 0 * m 2 + m 1 * m 2‖ ≤ v * (1 - v) ^ 2 * 15 :=
    mul_le_mul_of_nonneg_left b2 (by positivity)
  have c3 : (1 - v) ^ 3 * ‖m 0 * m 1 * m 2‖ ≤ (1 - v) ^ 3 * 7 :=
    mul_le_mul_of_nonneg_left n3 (by positivity)
  have hid : v ^ 3 * 1 + v ^ 2 * (1 - v) * 9 + v * (1 - v) ^ 2 * 15 + (1 - v) ^ 3 * 7 =
      7 - 6 * v := by ring
  linarith

omit [NeZero L] in
/-- The values of the torus activity at the incoming configurations are `aooAlphaL`. -/
theorem aooWl1Eval_aooTorusAlpha (w : ℝ) (z : ℂ) (i : AooTL L) (n : Finset (AooTL L)) :
    aooWl1Eval n (aooTorusAlpha L w z i) = aooAlphaL L w z i n := by
  unfold aooTorusAlpha aooAlphaL
  rw [map_smul, map_prod, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul, map_one, aooWl1Eval_aooWl1Single]
  have h : ({i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L))} : Finset (AooTL L)) ∈
      AooIndex.lower n ↔ i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) ∈ n := by
    rw [AooIndex.mem_lower]
    exact Finset.singleton_subset_iff
  simp only [h, smul_eq_mul, mul_one]
  split_ifs with hb
  · push_cast
    ring
  · rw [mul_zero, add_zero]

/-- Coefficients of the conditional increment `H_i(ξ) = Σ_{A ∋ i} Uh_A ξ_{A \ {i}}` on the
torus: the coefficient at the outgoing set `C ∌ i` and the empty incoming set is
`Uh (C ∪ {i})`. -/
def aooTorusHFun (Uh : Finset (AooTL L) → ℂ) (i : AooTL L) :
    AooFun (Finset (AooTL L) × Finset (AooTL L)) :=
  fun p ↦ if p.2 = ∅ ∧ i ∉ p.1 then Uh (insert i p.1) else 0

/-- The conditional increment `H_i(ξ) = Σ_{A ∋ i} Uh_A ξ_{A \ {i}}` as an element of the mixed
algebra of the layer torus. -/
noncomputable def aooTorusH (Uh : Finset (AooTL L) → ℂ) (i : AooTL L) :
    AooWl1 (Finset (AooTL L) × Finset (AooTL L)) :=
  ⟨aooTorusHFun L Uh i, (hasSum_fintype _).summable⟩

/-- Coefficients of the conditional increment. -/
theorem aooTorusH_apply (Uh : Finset (AooTL L) → ℂ) (i : AooTL L)
    (p : Finset (AooTL L) × Finset (AooTL L)) :
    (aooTorusH L Uh i).1 p = if p.2 = ∅ ∧ i ∉ p.1 then Uh (insert i p.1) else 0 := rfl

/-- **Norm of the conditional increment**: `‖H_i‖ = Σ_{A ∋ i} |Uh A|`. -/
theorem norm_aooTorusH (Uh : Finset (AooTL L) → ℂ) (i : AooTL L) :
    ‖aooTorusH L Uh i‖ = ∑ A : Finset (AooTL L), if i ∈ A then ‖Uh A‖ else 0 := by
  rw [aooWl1_norm_eq, tsum_fintype, Fintype.sum_prod_type]
  have h1 : ∀ C : Finset (AooTL L), ∑ B : Finset (AooTL L),
      AooIndex.wt (C, B) * ‖(aooTorusH L Uh i).1 (C, B)‖ =
        if i ∉ C then ‖Uh (insert i C)‖ else 0 := by
    intro C
    rw [Finset.sum_eq_single ∅]
    · rw [aooTorusH_apply, aooWt_prod]
      by_cases hC : i ∈ C <;> simp [hC]
    · intro B _ hB
      rw [aooTorusH_apply]
      simp [hB]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun C ↦ insert i C) (fun A ↦ A.erase i) ?_ ?_ ?_ ?_ ?_
  · intro C _
    simp
  · intro A _
    simp
  · intro C hC
    exact Finset.erase_insert (Finset.mem_filter.1 hC).2
  · intro A hA
    exact Finset.insert_erase (Finset.mem_filter.1 hA).2
  · intro C _
    rfl

/-- For a translation-invariant family, `‖H_i‖ = ‖Uh‖_L` at every site. -/
theorem norm_aooTorusH_of_inv {Uh : Finset (AooTL L) → ℂ}
    (hinv : ∀ (x : AooTL L) (A : Finset (AooTL L)), Uh (A.image (· + x)) = Uh A)
    (i : AooTL L) : ‖aooTorusH L Uh i‖ = aooNormL L Uh := by
  rw [norm_aooTorusH, aooTorus_sum_mem_eq_aooNormL L hinv i]

/-- The conditional increment is additive in the coefficient family. -/
theorem aooTorusH_sub (Uh Vh : Finset (AooTL L) → ℂ) (i : AooTL L) :
    aooTorusH L (Uh - Vh) i = aooTorusH L Uh i - aooTorusH L Vh i := by
  refine Subtype.ext (funext fun p ↦ ?_)
  show (aooTorusH L (Uh - Vh) i).1 p = (aooTorusH L Uh i).1 p - (aooTorusH L Vh i).1 p
  rw [aooTorusH_apply, aooTorusH_apply, aooTorusH_apply]
  split_ifs
  · rfl
  · rw [sub_zero]

/-- **Values of the conditional increment**: `H_i(ξ) = U(ξ ∪ {i}) - U(ξ \ {i})`,
`U = aooPotOf L Uh`, at every outgoing configuration `ξ` (and incoming configuration `n`). -/
theorem aooWl1Eval_aooTorusH (Uh : Finset (AooTL L) → ℂ) (i : AooTL L)
    (ξ n : Finset (AooTL L)) :
    aooWl1Eval (ξ, n) (aooTorusH L Uh i) =
      aooPotOf L Uh (insert i ξ) - aooPotOf L Uh (ξ.erase i) := by
  have hL : aooWl1Eval (ξ, n) (aooTorusH L Uh i) =
      ∑ C ∈ (ξ.erase i).powerset, Uh (insert i C) := by
    show ∑ p ∈ ξ.powerset ×ˢ n.powerset, (aooTorusH L Uh i).1 p = _
    rw [Finset.sum_product]
    have h1 : ∀ C ∈ ξ.powerset, ∑ B ∈ n.powerset, (aooTorusH L Uh i).1 (C, B) =
        if i ∉ C then Uh (insert i C) else 0 := by
      intro C _
      rw [Finset.sum_eq_single ∅]
      · rw [aooTorusH_apply]
        simp
      · intro B _ hB
        rw [aooTorusH_apply]
        simp [hB]
      · intro h
        exact absurd (Finset.empty_mem_powerset _) h
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  have hins : insert i ξ = insert i (ξ.erase i) := by
    ext a
    by_cases ha : a = i <;> simp [ha]
  rw [hL, hins]
  simp only [aooPotOf]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i ξ), add_sub_cancel_left]

/-! ### Rows on the torus -/

/-- The mixed series `Y_i = α_i e^{H_i}` on the torus. -/
noncomputable def aooTorusRowY (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) (i : AooTL L) :
    AooWl1 (Finset (AooTL L) × Finset (AooTL L)) :=
  aooWl1Inr (aooTorusAlpha L w z i) * NormedSpace.exp (aooTorusH L Uh i)

/-- The row `F_i = Y / (1 + Y)`, `Y = α_i e^{H_i}`, on the torus. -/
noncomputable def aooTorusRow (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) (i : AooTL L) :
    AooWl1 (Finset (AooTL L) × Finset (AooTL L)) :=
  aooTorusRowY L w z Uh i * Ring.inverse (1 + aooTorusRowY L w z Uh i)

section Rows

variable {L} {w : ℝ} {z : ℂ} {Uh Uh' : Finset (AooTL L) → ℂ} {i : AooTL L}

/-- `‖Y_i‖ ≤ β = 21/64` when `‖H_i‖ ≤ 1/3`, `|z| ≤ 1/32`, `w ∈ [0, 1]`. -/
theorem norm_aooTorusRowY_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) : ‖aooTorusRowY L w z Uh i‖ ≤ 21 / 64 := by
  have h1 : ‖aooWl1Inr (α := AooTL L) (aooTorusAlpha L w z i)‖ ≤ 7 / 32 := by
    rw [norm_aooWl1Inr]
    exact (norm_aooTorusAlpha_le L hw0 hw1 z i).trans (by linarith)
  have h2 : ‖NormedSpace.exp (aooTorusH L Uh i)‖ ≤ 3 / 2 :=
    (aoo_norm_exp_le _).trans ((Real.exp_le_exp.2 hH).trans aoo_exp_third_le)
  calc ‖aooTorusRowY L w z Uh i‖
      ≤ ‖aooWl1Inr (α := AooTL L) (aooTorusAlpha L w z i)‖ *
        ‖NormedSpace.exp (aooTorusH L Uh i)‖ := norm_mul_le _ _
    _ ≤ 7 / 32 * (3 / 2) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 21 / 64 := by norm_num

/-- **Row bound on the torus**: `‖F_i‖ ≤ ρ = 21/43` when `‖H_i‖ ≤ 1/3`, `|z| ≤ 1/32`,
`w ∈ [0, 1]`. -/
theorem norm_aooTorusRow_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) : ‖aooTorusRow L w z Uh i‖ ≤ 21 / 43 := by
  have h := aoo_norm_frac_le (β := 21 / 64) (by norm_num) (norm_aooTorusRowY_le hw0 hw1 hz hH)
  norm_num at h
  exact h

/-- On the parameter domain, `Y_i` is Lipschitz in the conditional increment with constant
`β = 21/64`: `‖Y_i(Uh) - Y_i(Uh')‖ ≤ β ‖H_i(Uh - Uh')‖`. -/
theorem aooTorusRowY_norm_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) (hH' : ‖aooTorusH L Uh' i‖ ≤ 1 / 3) :
    ‖aooTorusRowY L w z Uh i - aooTorusRowY L w z Uh' i‖ ≤
      21 / 64 * ‖aooTorusH L (Uh - Uh') i‖ := by
  have h1 : ‖aooWl1Inr (α := AooTL L) (aooTorusAlpha L w z i)‖ ≤ 7 / 32 := by
    rw [norm_aooWl1Inr]
    exact (norm_aooTorusAlpha_le L hw0 hw1 z i).trans (by linarith)
  have h2 : ‖NormedSpace.exp (aooTorusH L Uh i) - NormedSpace.exp (aooTorusH L Uh' i)‖ ≤
      3 / 2 * ‖aooTorusH L (Uh - Uh') i‖ := by
    refine (aoo_norm_exp_sub_le (r := 1 / 3) hH hH').trans ?_
    rw [aooTorusH_sub]
    exact mul_le_mul_of_nonneg_right aoo_exp_third_le (norm_nonneg _)
  unfold aooTorusRowY
  rw [← mul_sub]
  calc ‖aooWl1Inr (α := AooTL L) (aooTorusAlpha L w z i) *
        (NormedSpace.exp (aooTorusH L Uh i) - NormedSpace.exp (aooTorusH L Uh' i))‖
      ≤ ‖aooWl1Inr (α := AooTL L) (aooTorusAlpha L w z i)‖ *
        ‖NormedSpace.exp (aooTorusH L Uh i) - NormedSpace.exp (aooTorusH L Uh' i)‖ :=
        norm_mul_le _ _
    _ ≤ 7 / 32 * (3 / 2 * ‖aooTorusH L (Uh - Uh') i‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 21 / 64 * ‖aooTorusH L (Uh - Uh') i‖ := by ring

/-- **Row Lipschitz bound on the torus**: the rows of two coefficient families differ by at
most `β / (1 - β)² = 1344/1849` times the norm of the difference of the increments. -/
theorem norm_aooTorusRow_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) (hH' : ‖aooTorusH L Uh' i‖ ≤ 1 / 3) :
    ‖aooTorusRow L w z Uh i - aooTorusRow L w z Uh' i‖ ≤
      1344 / 1849 * ‖aooTorusH L (Uh - Uh') i‖ := by
  have h := aoo_norm_frac_sub_le (β := 21 / 64) (by norm_num)
    (norm_aooTorusRowY_le hw0 hw1 hz hH) (norm_aooTorusRowY_le hw0 hw1 hz hH')
  have h2 := aooTorusRowY_norm_sub_le hw0 hw1 hz hH hH'
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- **Values of `Y_i`**: `Y_i(ξ, n) = α_i(n) e^{U(ξ ∪ {i}) - U(ξ \ {i})}`. -/
theorem aooWl1Eval_aooTorusRowY (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) (i : AooTL L)
    (ξ n : Finset (AooTL L)) :
    aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) = aooAlphaL L w z i n *
      Complex.exp (aooPotOf L Uh (insert i ξ) - aooPotOf L Uh (ξ.erase i)) := by
  unfold aooTorusRowY
  rw [map_mul, aooWl1Eval_aooWl1Inr, aooWl1Eval_aooTorusAlpha, aooWl1Eval_exp,
    aooWl1Eval_aooTorusH]

/-- The values of `Y_i` are bounded by `β = 21/64` on the parameter domain. -/
theorem norm_aooWl1Eval_aooTorusRowY_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) (ξ n : Finset (AooTL L)) :
    ‖aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i)‖ ≤ 21 / 64 :=
  (norm_aooWl1Eval_le _ _).trans (norm_aooTorusRowY_le hw0 hw1 hz hH)

/-- **Values of the row**: `F_i(ξ, n) = Y_i(ξ, n) / (1 + Y_i(ξ, n))` on the parameter
domain. -/
theorem aooWl1Eval_aooTorusRow (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) (ξ n : Finset (AooTL L)) :
    aooWl1Eval (ξ, n) (aooTorusRow L w z Uh i) =
      aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) /
        (1 + aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i)) :=
  aooWl1Eval_frac (ξ, n) ((norm_aooTorusRowY_le hw0 hw1 hz hH).trans_lt (by norm_num))

end Rows

end Ising3D
