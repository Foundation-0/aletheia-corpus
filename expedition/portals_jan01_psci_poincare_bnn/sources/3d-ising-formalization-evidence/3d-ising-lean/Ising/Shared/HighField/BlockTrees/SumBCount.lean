import Ising.Shared.Foundations.Prelude

/-!
# The block-tree identity, step B: counting and formal power series (stage K3)

Combinatorial and formal part of the position-summed step B (`BlockEqBtSumB.lean`); no graphs
and no positions occur here.

* `blockEq_btsb_fibre_egf`: for a weight `c : ℕ → ℝ` with exponential generating series
  `Ĉ = Σ_k c_k X^k/k!`, the sum over all maps `g : J → μ` of finite types of the products
  `Π_{v : μ} c(|g⁻¹(v)|)` is `|J|! · [X^{|J|}] Ĉ^{|μ|}` (induction on `|J|`, with weights
  depending on `v`: adding a label to the fibre of `v₀` differentiates the `v₀`-th factor).
* `blockEq_btsb_retraction_sum`: the same for the retractions `a : ι → ι` onto a set `M` of
  labels away from a root `r ∉ M` (`a r = r`, `a v = v` on `M`, `a i ∈ M` for `i ≠ r`), weighted
  by `Π_{v ∈ M} c(|a⁻¹(v)| - 1)`.
* `blockEq_btsb_sum_card_nonroot`: there are `(|ι| - 1 choose m)` sets of `m` labels not
  containing the root.
* `blockEq_btsb_coeff_subst`: the coefficients of a substitution `f(g)`, `g(0) = 0`, as finite
  sums.
* `blockEq_btsb_series_of_coeff`: the coefficient identity
  `N_n = Σ_{m ≤ n} (n choose m) S_m (n-m)! [X^{n-m}] Ĉ^m` is the formal identity
  `Σ_n N_n Xⁿ/n! = (Σ_m S_m X^m/m!)(X·Ĉ)`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- The Leibniz rule for a finite product of formal power series:
`(Π_{v ∈ s} F_v)' = Σ_{v ∈ s} (Π_{u ∈ s, u ≠ v} F_u) F_v'`. -/
theorem blockEq_btsb_derivative_prod {μ : Type*} [DecidableEq μ] (s : Finset μ)
    (F : μ → ℝ⟦X⟧) :
    PowerSeries.derivative (∏ v ∈ s, F v) =
      ∑ v ∈ s, (∏ u ∈ s.erase v, F u) * PowerSeries.derivative (F v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hva : a ≠ v := fun h ↦ ha (h ▸ hv)
    rw [Finset.erase_insert_of_ne hva,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

/-- Splitting a sum over the maps `Fin (j + 1) → μ` according to the value at `0`. -/
theorem blockEq_btsb_sum_cons {μ : Type*} [Fintype μ] (j : ℕ) (F : (Fin (j + 1) → μ) → ℝ) :
    ∑ g : Fin (j + 1) → μ, F g = ∑ v₀ : μ, ∑ g' : Fin j → μ, F (Fin.cons v₀ g') := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ ↦ μ)).sum_comp]
  rfl

/-- **Maps weighted by their fibre sizes.** For weights `c v : ℕ → ℝ`, `v : μ`, with exponential
generating series `Ĉ_v = Σ_k c_v(k) X^k/k!`:
`Σ_{g : Fin j → μ} Π_v c_v(|g⁻¹(v)|) = j! · [X^j] Π_v Ĉ_v`. -/
theorem blockEq_btsb_fibre_egf_fin {μ : Type*} [Fintype μ] [DecidableEq μ] (j : ℕ)
    (c : μ → ℕ → ℝ) :
    ∑ g : Fin j → μ, ∏ v : μ, c v (Finset.univ.filter fun i ↦ g i = v).card =
      j.factorial *
        PowerSeries.coeff j (∏ v : μ, PowerSeries.mk fun k ↦ c v k / k.factorial) := by
  induction j generalizing c with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  | succ j ih =>
    have hstep : ∀ v₀ : μ, ∑ g' : Fin j → μ, ∏ v : μ,
        c v (Finset.univ.filter fun i ↦ (Fin.cons v₀ g' : Fin (j + 1) → μ) i = v).card =
        j.factorial * PowerSeries.coeff j
          ((∏ v ∈ Finset.univ.erase v₀, PowerSeries.mk fun k ↦ c v k / k.factorial) *
            PowerSeries.derivative (PowerSeries.mk fun k ↦ c v₀ k / k.factorial)) := by
      intro v₀
      have h1 := ih (fun v k ↦ c v (if v₀ = v then k + 1 else k))
      have h2 : (∏ v : μ, PowerSeries.mk fun k ↦
          c v (if v₀ = v then k + 1 else k) / (k.factorial : ℝ)) =
          (∏ v ∈ Finset.univ.erase v₀, PowerSeries.mk fun k ↦ c v k / (k.factorial : ℝ)) *
            PowerSeries.derivative (PowerSeries.mk fun k ↦ c v₀ k / (k.factorial : ℝ)) := by
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ v₀)]
        congr 1
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hne : ¬v₀ = v := fun h ↦ (Finset.ne_of_mem_erase hv) h.symm
          simp only [hne, ↓reduceIte]
        · ext k
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            Nat.factorial_succ]
          have hk : (k.factorial : ℝ) ≠ 0 := by positivity
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          simp only [↓reduceIte]
          push_cast
          field_simp
      rw [← h2, ← h1]
      refine Finset.sum_congr rfl fun g' _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Fin.card_filter_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [blockEq_btsb_sum_cons]
    simp only [hstep]
    rw [← Finset.mul_sum, ← map_sum, ← blockEq_btsb_derivative_prod Finset.univ
      (fun v ↦ PowerSeries.mk fun k ↦ c v k / (k.factorial : ℝ)),
      PowerSeries.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

/-- **Maps weighted by their fibre sizes**, for finite types `J`, `μ` and a weight `c : ℕ → ℝ`
with exponential generating series `Ĉ`:
`Σ_{g : J → μ} Π_v c(|g⁻¹(v)|) = |J|! · [X^{|J|}] Ĉ^{|μ|}`. -/
theorem blockEq_btsb_fibre_egf {J μ : Type*} [Fintype J] [DecidableEq J] [Fintype μ]
    [DecidableEq μ] (c : ℕ → ℝ) :
    ∑ g : J → μ, ∏ v : μ, c (Finset.univ.filter fun i ↦ g i = v).card =
      (Fintype.card J).factorial * PowerSeries.coeff (Fintype.card J)
        ((PowerSeries.mk fun k ↦ c k / k.factorial) ^ Fintype.card μ) := by
  have h := blockEq_btsb_fibre_egf_fin (μ := μ) (Fintype.card J) (fun _ ↦ c)
  rw [Finset.prod_const, Finset.card_univ] at h
  rw [← h, ← ((Fintype.equivFin J).arrowCongr (Equiv.refl μ)).sum_comp]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  congr 1
  refine Finset.card_equiv (Fintype.equivFin J) fun i ↦ ?_
  simp [Equiv.arrowCongr]

/-- **Retractions weighted by their fibre sizes.** For a root `r`, a set `M ∌ r` of labels and a
weight `c` with exponential generating series `Ĉ`, the sum over the maps `a : ι → ι` with
`a r = r`, `a v = v` for `v ∈ M` and `a i ∈ M` for `i ≠ r` of `Π_{v ∈ M} c(|a⁻¹(v)| - 1)` is
`j! · [X^j] Ĉ^{|M|}`, where `j = |ι| - |M| - 1` is the number of labels outside `M ∪ {r}`. -/
theorem blockEq_btsb_retraction_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι)
    (M : Finset ι) (hr : r ∉ M) (c : ℕ → ℝ) :
    ∑ a : ι → ι with (a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M),
        ∏ v ∈ M, c ((Finset.univ.filter fun i ↦ a i = v).card - 1) =
      (Fintype.card ι - (M.card + 1)).factorial *
        PowerSeries.coeff (Fintype.card ι - (M.card + 1))
          ((PowerSeries.mk fun k ↦ c k / k.factorial) ^ M.card) := by
  have hE := blockEq_btsb_fibre_egf (J := {i // i ∉ insert r M}) (μ := {v // v ∈ M}) c
  have hJ : Fintype.card {i // i ∉ insert r M} = Fintype.card ι - (M.card + 1) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_insert_of_notMem hr]
  rw [hJ, Fintype.card_coe] at hE
  rw [← hE]
  refine Finset.sum_bij'
    (fun a ha ↦ fun i : {i // i ∉ insert r M} ↦ (⟨a i, (Finset.mem_filter.mp ha).2.2.2 i
      (fun h ↦ i.2 (by rw [h]; exact Finset.mem_insert_self r M))⟩ : {v // v ∈ M}))
    (fun g _ ↦ fun i ↦ if h : i ∈ insert r M then i else (g ⟨i, h⟩ : ι))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro g _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · simp
    · intro v hv
      simp [hv]
    · intro i hi
      by_cases h : i ∈ insert r M
      · simp only [h, ↓reduceDIte]
        exact (Finset.mem_insert.mp h).resolve_left hi
      · simp only [h, ↓reduceDIte]
        exact (g ⟨i, h⟩).2
  · intro a ha
    obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.mp ha
    funext i
    by_cases h : i ∈ insert r M
    · simp only [h, ↓reduceDIte]
      rcases Finset.mem_insert.mp h with rfl | hi
      · exact h1.symm
      · exact (h2 i hi).symm
    · simp only [h, ↓reduceDIte]
  · intro g _
    funext i
    apply Subtype.ext
    simp only [i.2, ↓reduceDIte]
  · intro a ha
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp ha
    rw [← Finset.prod_coe_sort M]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    have hfib : (Finset.univ.filter fun i ↦ a i = (v : ι)) =
        insert (v : ι) ((Finset.univ.filter fun i : {i // i ∉ insert r M} ↦
          a i = (v : ι)).map (Function.Embedding.subtype _)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · intro hi
        by_cases h : i ∈ insert r M
        · left
          rcases Finset.mem_insert.mp h with rfl | hiM
          · exact absurd (h1 ▸ hi ▸ v.2) hr
          · rw [← hi, h2 i hiM]
        · exact Or.inr ⟨fun h' ↦ h (Finset.mem_insert.mpr h'), hi⟩
      · rintro (rfl | ⟨-, hi⟩)
        · exact h2 _ v.2
        · exact hi
    have hnot : (v : ι) ∉ (Finset.univ.filter fun i : {i // i ∉ insert r M} ↦
        a i = (v : ι)).map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      rintro ⟨i, hi⟩ - rfl
      exact hi (Finset.mem_insert_of_mem v.2)
    rw [hfib, Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.add_sub_cancel]
    congr 1
    ext i
    simp [Subtype.ext_iff]

/-- A sum over the nonempty sets of labels not containing the root `r` of a function of the
cardinality vanishing at `0`: there are `(|ι| - 1 choose m)` such sets of cardinality `m`. -/
theorem blockEq_btsb_sum_card_nonroot {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι)
    (F : ℕ → ℝ) (hF : F 0 = 0) :
    ∑ M : Finset ι with r ∉ M ∧ M.Nonempty, F M.card =
      ∑ m ∈ Finset.range (Fintype.card ι), ((Fintype.card ι - 1).choose m : ℝ) * F m := by
  have h1 : ∑ M : Finset ι with r ∉ M ∧ M.Nonempty, F M.card =
      ∑ M ∈ (Finset.univ.erase r).powerset, F M.card := by
    have h2 : (Finset.univ.erase r).powerset = Finset.univ.filter fun M : Finset ι ↦ r ∉ M := by
      ext M
      simp [Finset.subset_erase]
    rw [h2, ← Finset.filter_filter]
    refine Finset.sum_filter_of_ne fun M _ hM ↦ ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hM (by rw [hne, Finset.card_empty, hF])
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [h1, Finset.sum_powerset_apply_card, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Nat.sub_add_cancel hpos]
  simp [nsmul_eq_mul]

/-- The coefficients of `g ^ k` below degree `k` vanish when `g` has no constant term. -/
theorem blockEq_btsb_coeff_pow_eq_zero {g : ℝ⟦X⟧} (hg0 : PowerSeries.constantCoeff g = 0)
    {n k : ℕ} (h : n < k) : PowerSeries.coeff n (g ^ k) = 0 := by
  obtain ⟨g', rfl⟩ := PowerSeries.X_dvd_iff.2 hg0
  rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  simp [not_le.2 h]

/-- The coefficients of a substitution into a series without constant term are finite sums:
`[Xⁿ] f(g) = Σ_{d ≤ n} f_d [Xⁿ] g^d`. -/
theorem blockEq_btsb_coeff_subst (f : ℝ⟦X⟧) {g : ℝ⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n (f.subst g : ℝ⟦X⟧) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) := by
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hsupp : (Function.support fun d ↦ PowerSeries.coeff d f • PowerSeries.coeff n (g ^ d)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hd (by rw [blockEq_btsb_coeff_pow_eq_zero hg0 (by omega), smul_zero])
  rw [PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset _ hsupp]
  rfl

/-- **From the coefficient identity to the series identity.** If
`N_n = Σ_{m ≤ n} (n choose m) S_m (n-m)! [X^{n-m}] Ĉ^m` for all `n`, where
`Ĉ = Σ_k C_k X^k/k!`, then `Σ_n N_n Xⁿ/n! = B(ρ)` with `B = Σ_m S_m X^m/m!` and
`ρ = X · Ĉ = Σ_{n ≥ 1} C_{n-1} Xⁿ/(n-1)!`. -/
theorem blockEq_btsb_series_of_coeff (N S C : ℕ → ℝ)
    (h : ∀ n, N n = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
      (S m * ((n - m).factorial *
        PowerSeries.coeff (n - m) ((PowerSeries.mk fun k ↦ C k / k.factorial) ^ m)))) :
    PowerSeries.mk (fun n ↦ N n / n.factorial) =
      (PowerSeries.mk fun m ↦ S m / m.factorial).subst
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else C (n - 1) / (n - 1).factorial) := by
  set ρ : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else C (n - 1) / (n - 1).factorial
    with hρ
  have hρX : ρ = PowerSeries.X * PowerSeries.mk fun k ↦ C k / k.factorial := by
    ext n
    rcases n with _ | n
    · simp [hρ]
    · rw [PowerSeries.coeff_succ_X_mul]
      simp [hρ]
  have hρ0 : PowerSeries.constantCoeff ρ = 0 := by
    rw [hρX]
    simp
  ext n
  rw [PowerSeries.coeff_mk]
  refine Eq.trans ?_ (blockEq_btsb_coeff_subst _ hρ0 n).symm
  rw [h n, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [hρX, mul_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  simp only [hm', ↓reduceIte]
  have hch : (n.choose m : ℝ) * m.factorial * (n - m).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm'
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm').ne'
  rw [← hch]
  field_simp

end

end Ising3D
