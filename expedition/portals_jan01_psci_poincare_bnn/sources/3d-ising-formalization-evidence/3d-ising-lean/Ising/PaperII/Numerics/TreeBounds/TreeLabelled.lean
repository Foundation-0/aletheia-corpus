import Ising.PaperII.Pressure.TreeExpansion.Tree

/-!
# Order-34 speed-up S4, step II.5a: three counting lemmas for the tree count

Design of 17 December 2026 (`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`,
`PLAN.md` section 3.2). Generic combinatorics used by the recursion of `BndTreeCount.lean`; no
torus, no positions.

* `bnd_connPoly_neg_one`, `bnd_penrose_count`: **Penrose trees of the complete graph.** For any
  injective weights on the pairs of `r` labels, exactly `(r - 1)!` spanning trees `T` have
  `R(T) = ∅` (Penrose's identity `p2K_treesum` with `f = -1`, and
  `Σ_{A connected} (-1)^{|E(A)|} = (-1)^{r-1} (r-1)!`, which is `p2K_connPoly_rec` at `u = -1`).
  These are the trees a stay cluster of `r` labels can carry.
* `bnd_labelled_prod`: **labelled products.** Distributing the labels of a set `R` over slots,
  with a weight `G_σ(B) ≤ |B|! [x^{|B|}] F_σ` for the set `B` of labels in slot `σ`, gives at most
  `|R|! [x^{|R|}] Π_σ F_σ` (multinomial expansion of the product of exponential generating
  functions).
* `bnd_sum_clusters`: summing over the sets `C ∋ ρ` (the root cluster),
  `Σ_C (|C| - 1)! (n - |C|)! g(|C|) = (n - 1)! Σ_{r=1}^n g(r)`, since there are `binom(n-1, r-1)`
  sets with `r` elements.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- `p2K_connPoly_rec` evaluated at `u = -1`. -/
theorem bnd_aux_tl_rec_eval (n : ℕ) :
    (0 : ℚ) ^ ((n + 1).choose 2) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) * ((p2K_connPoly (k + 1)).eval (-1) * 0 ^ ((n - k).choose 2)) := by
  have h := congrArg (Polynomial.eval (-1 : ℚ)) (p2K_connPoly_rec n)
  simpa [Polynomial.eval_finsetSum] using h

/-- `c_{n+1}(-1) = (-1)^n n!`. -/
theorem bnd_aux_tl_connPoly_succ (n : ℕ) :
    (p2K_connPoly (n + 1)).eval (-1) = (-1) ^ n * (n.factorial : ℚ) := by
  induction n with
  | zero =>
    have h := bnd_aux_tl_rec_eval 0
    simpa using h.symm
  | succ n ih =>
    have h := bnd_aux_tl_rec_eval (n + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero] at h
    · have h2 : (n + 1 + 1).choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [zero_pow h2, ih, Nat.sub_self, Nat.add_sub_cancel_left] at h
      norm_num at h
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      linear_combination -h
    · intro k hk
      have hk := Finset.mem_range.mp hk
      have h2 : (n + 1 - k).choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [zero_pow h2]
      ring

/-- The number of edges of a graph on a finite type, through `blockEq_expf_edges`. -/
theorem bnd_aux_tl_edges_card {κ : Type*} [Fintype κ] [DecidableEq κ] (A : SimpleGraph κ) :
    (blockEq_expf_edges A).card = Nat.card A.edgeSet := by
  have h : ((blockEq_expf_edges A : Finset (Sym2 κ)) : Set (Sym2 κ)) = A.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_coe, blockEq_expf_mk_mem_edges, SimpleGraph.mem_edgeSet]
  rw [← h]
  simp

open Classical in
/-- The alternating sum over the connected graphs on a finite type is `c_{|κ|}(-1)`. -/
theorem bnd_aux_tl_conn_sum {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ∑ A : SimpleGraph κ with A.Connected, ∏ _e ∈ blockEq_expf_edges A, (-1 : ℚ) =
      (p2K_connPoly (Fintype.card κ)).eval (-1) := by
  rw [p2K_connPoly, eval_finsetSum, blockRed_connGraphs]
  simp only [eval_pow, eval_X, Finset.prod_const, bnd_aux_tl_edges_card]
  refine Finset.sum_equiv (Fintype.equivFin κ).simpleGraph ?_ ?_
  · intro A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.simpleGraph_apply]
    exact (SimpleGraph.Iso.comap _ A).connected_iff.symm
  · intro A _
    simp only [Equiv.simpleGraph_apply]
    rw [Nat.card_congr (SimpleGraph.Iso.comap _ A).mapEdgeSet]

/-- Sets containing `ρ` correspond to subsets of the other labels, by `C ↦ C.erase ρ`. -/
theorem bnd_aux_tl_sum_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι) (h : ℕ → ℝ) :
    ∑ C : Finset ι with ρ ∈ C, h C.card =
      ∑ D ∈ (Finset.univ.erase ρ).powerset, h (D.card + 1) := by
  refine Finset.sum_nbij' (fun C ↦ C.erase ρ) (fun D ↦ insert ρ D) ?_ ?_ ?_ ?_ ?_
  · intro C _
    simp only [Finset.mem_powerset]
    exact Finset.erase_subset_erase _ (Finset.subset_univ _)
  · intro D _
    simp
  · intro C hC
    simp only [Finset.mem_filter] at hC
    exact Finset.insert_erase hC.2
  · intro D hD
    simp only [Finset.mem_powerset] at hD
    exact Finset.erase_insert fun h ↦ by simpa using hD h
  · intro C hC
    simp only [Finset.mem_filter] at hC
    rw [Finset.card_erase_add_one hC.2]

/-- The Leibniz rule for a finite product of power series. -/
theorem bnd_aux_tl_deriv_prod {S : Type*} [DecidableEq S] (F : S → PowerSeries ℝ)
    (s : Finset S) :
    PowerSeries.derivative (R := ℝ) (∏ σ ∈ s, F σ) =
      ∑ τ ∈ s, ∏ σ ∈ s, if σ = τ then PowerSeries.derivative (R := ℝ) (F σ) else F σ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ σ ∈ s, σ ≠ a := fun σ hσ h ↦ ha (h ▸ hσ)
    have h2 : ∏ σ ∈ s, (if σ = a then PowerSeries.derivative (R := ℝ) (F σ) else F σ) =
        ∏ σ ∈ s, F σ := Finset.prod_congr rfl fun σ hσ ↦ by simp [h1 σ hσ]
    have h3 : ∀ τ ∈ s, (if a = τ then PowerSeries.derivative (R := ℝ) (F a) else F a) = F a :=
      fun τ hτ ↦ by simp [(h1 τ hτ).symm]
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.prod_insert ha, h2, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [ite_true]
    rw [add_comm, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Finset.prod_insert ha, h3 τ hτ]

/-- `(m+1)! [x^{m+1}] F = m! [x^m] F'`. -/
theorem bnd_aux_tl_coeff_succ (F : PowerSeries ℝ) (m : ℕ) :
    ((m + 1).factorial : ℝ) * PowerSeries.coeff (m + 1) F =
      (m.factorial : ℝ) * PowerSeries.coeff m (PowerSeries.derivative (R := ℝ) F) := by
  rw [PowerSeries.coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

/-- Fibres of a map on `Option α`: the point `none` and the fibre on `α`. -/
theorem bnd_aux_tl_card_option {α S : Type*} [Fintype α] [DecidableEq S] (φ : Option α → S)
    (σ : S) :
    (Finset.univ.filter fun o ↦ φ o = σ).card =
      (if φ none = σ then 1 else 0) + (Finset.univ.filter fun a ↦ φ (some a) = σ).card := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option]

universe u in
/-- **Labelled products, the identity**: `Σ_φ Π_σ |φ⁻¹σ|! [x^{|φ⁻¹σ|}] F_σ =
|R|! [x^{|R|}] Π_σ F_σ` (induction on `R` through `Option`, by differentiation). -/
theorem bnd_aux_tl_fib_sum {S : Type*} [Fintype S] [DecidableEq S] (R : Type u) [Fintype R]
    [DecidableEq R] (F : S → PowerSeries ℝ) :
    ∑ φ : R → S, ∏ σ, (((Finset.univ.filter fun i ↦ φ i = σ).card).factorial : ℝ) *
        PowerSeries.coeff (Finset.univ.filter fun i ↦ φ i = σ).card (F σ) =
      ((Fintype.card R).factorial : ℝ) * PowerSeries.coeff (Fintype.card R) (∏ σ, F σ) := by
  revert F
  refine Fintype.induction_empty_option
    (P := fun α _ ↦ ∀ [DecidableEq α] (F : S → PowerSeries ℝ),
    ∑ φ : α → S, ∏ σ, (((Finset.univ.filter fun i ↦ φ i = σ).card).factorial : ℝ) *
        PowerSeries.coeff (Finset.univ.filter fun i ↦ φ i = σ).card (F σ) =
      ((Fintype.card α).factorial : ℝ) * PowerSeries.coeff (Fintype.card α) (∏ σ, F σ))
    ?_ ?_ ?_ R
  · intro α β _ e h _ F
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let _ : DecidableEq α := Classical.decEq α
    have h' := h F
    rw [← Fintype.card_congr e, ← h']
    symm
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl S)) _ _ fun ψ ↦ ?_
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    have hc : (Finset.univ.filter fun i ↦ ψ i = σ).card =
        (Finset.univ.filter fun i ↦ (e.arrowCongr (Equiv.refl S) ψ) i = σ).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Fintype.sum_equiv e _ _ fun a ↦ by simp
    rw [hc]
  · intro _ F
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  · intro α _ ih _ F
    classical
    rw [Fintype.card_option, bnd_aux_tl_coeff_succ, bnd_aux_tl_deriv_prod, map_sum,
      Finset.mul_sum]
    simp only [← ih]
    rw [← Fintype.sum_equiv Equiv.piOptionEquivProd.symm _ _ fun _ ↦ rfl,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [bnd_aux_tl_card_option]
    simp only [Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk]
    by_cases h : σ = τ
    · subst h
      simp only [↓reduceIte]
      rw [add_comm, bnd_aux_tl_coeff_succ]
      rfl
    · simp only [h, Ne.symm h, ↓reduceIte, zero_add]
      rfl

/-- **The alternating connected-graph sum**: `c_m(-1) = Σ_{A connected on m labels} (-1)^{|E(A)|}
= (-1)^{m-1} (m-1)!` for `m ≥ 1` (`p2K_connPoly_rec` at `u = -1`:
`c_{n+1}(-1) = -n c_n(-1)`). -/
theorem bnd_connPoly_neg_one (m : ℕ) (hm : 1 ≤ m) :
    (p2K_connPoly m).eval (-1) = (-1) ^ (m - 1) * ((m - 1).factorial : ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact bnd_aux_tl_connPoly_succ n

open Classical in
/-- **Penrose trees of the complete graph.** For injective weights `w` on the pairs of a nonempty
finite label type `κ`, the number of spanning trees `T` with `R(T) = ∅` is `(|κ| - 1)!`
(`p2K_treesum` with `f = -1`: the left side is `c_{|κ|}(-1)`, every tree contributes
`(-1)^{|κ|-1}` if `R(T) = ∅` and `0` otherwise). -/
theorem bnd_penrose_count {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (w : Sym2 κ → ℝ) (hw : ∀ e e' : Sym2 κ, ¬ e.IsDiag → ¬ e'.IsDiag → w e = w e' → e = e') :
    (Finset.univ.filter fun T : SimpleGraph κ ↦ T.IsTree ∧ p2K_heavy w T = ∅).card =
      (Fintype.card κ - 1).factorial := by
  have h := p2K_treesum w hw (fun _ ↦ (-1 : ℚ))
  rw [bnd_aux_tl_conn_sum] at h
  have hn : 1 ≤ Fintype.card κ := Fintype.card_pos
  obtain ⟨n, hn'⟩ : ∃ n, Fintype.card κ = n + 1 := ⟨Fintype.card κ - 1, by omega⟩
  have h1 : ∀ T ∈ Finset.univ.filter fun T : SimpleGraph κ ↦ T.IsTree,
      (∏ e ∈ blockEq_expf_edges T, (-1 : ℚ)) * ∏ e ∈ p2K_heavy w T, (1 + -1) =
        (-1) ^ n * if p2K_heavy w T = ∅ then 1 else 0 := by
    intro T hT
    have hT := (Finset.mem_filter.mp hT).2
    have h2 := hT.card_edgeFinset
    rw [Finset.prod_const, Finset.prod_const, bnd_aux_tl_edges_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card, add_neg_cancel, zero_pow_eq]
    have h3 : T.edgeFinset.card = n := by omega
    rw [h3]
    congr 1
    exact if_congr Finset.card_eq_zero rfl rfl
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter, hn',
    bnd_aux_tl_connPoly_succ n] at h
  have h4 := mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) h
  rw [hn', Nat.add_sub_cancel]
  exact_mod_cast h4.symm

/-- **Labelled products of exponential generating functions.** Let `G σ B ≥ 0` be weights of the
sets `B` of labels in the slots `σ`, with `G σ B ≤ |B|! [x^{|B|}] F_σ`. Then the sum over all
distributions `φ : R → S` of the labels over the slots of `Π_σ G σ (φ⁻¹ σ)` is at most
`|R|! [x^{|R|}] Π_σ F_σ`. (`Σ_φ Π_σ |φ⁻¹σ|! f_σ(|φ⁻¹σ|) = Σ_{k} multinomial(|R|; k) Π_σ k_σ!
f_σ(k_σ) = |R|! Σ_k Π_σ f_σ(k_σ)`, and `PowerSeries.coeff_prod`.) -/
theorem bnd_labelled_prod {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (G : S → Finset R → ℝ) (F : S → PowerSeries ℝ) (hG0 : ∀ σ B, 0 ≤ G σ B)
    (hG : ∀ σ B, G σ B ≤ (B.card.factorial : ℝ) * PowerSeries.coeff B.card (F σ)) :
    ∑ φ : R → S, ∏ σ, G σ (Finset.univ.filter fun i ↦ φ i = σ) ≤
      ((Fintype.card R).factorial : ℝ) * PowerSeries.coeff (Fintype.card R) (∏ σ, F σ) := by
  calc ∑ φ : R → S, ∏ σ, G σ (Finset.univ.filter fun i ↦ φ i = σ)
      ≤ ∑ φ : R → S, ∏ σ, (((Finset.univ.filter fun i ↦ φ i = σ).card).factorial : ℝ) *
          PowerSeries.coeff (Finset.univ.filter fun i ↦ φ i = σ).card (F σ) :=
        Finset.sum_le_sum fun φ _ ↦ Finset.prod_le_prod₀ (fun σ _ ↦ hG0 _ _) fun σ _ ↦ hG _ _
    _ = _ := bnd_aux_tl_fib_sum R F

/-- **The sum over the root cluster.** For a label `ρ` of a finite type with `n` elements and any
`g`, `Σ_{C ∋ ρ} (|C| - 1)! (n - |C|)! g(|C|) = (n - 1)! Σ_{r=1}^n g(r)`: there are
`binom(n - 1, r - 1)` sets `C ∋ ρ` with `r` elements, and
`binom(n-1, r-1) (r-1)! (n-r)! = (n-1)!`. -/
theorem bnd_sum_clusters {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι) (g : ℕ → ℝ) :
    ∑ C : Finset ι with ρ ∈ C,
        ((C.card - 1).factorial : ℝ) * ((Fintype.card ι - C.card).factorial : ℝ) * g C.card =
      ((Fintype.card ι - 1).factorial : ℝ) * ∑ r ∈ Finset.Icc 1 (Fintype.card ι), g r := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ρ⟩
  obtain ⟨n, hn'⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by omega⟩
  rw [bnd_aux_tl_sum_mem ρ (fun k ↦ ((k - 1).factorial : ℝ) *
    ((Fintype.card ι - k).factorial : ℝ) * g k),
    Finset.sum_powerset_apply_card (f := fun k ↦ ((k + 1 - 1).factorial : ℝ) *
      ((Fintype.card ι - (k + 1)).factorial : ℝ) * g (k + 1)),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn', Nat.add_sub_cancel,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm := Finset.mem_range.mp hm
  rw [nsmul_eq_mul, Nat.add_sub_cancel, add_comm 1 m, Nat.add_sub_add_right,
    ← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp hm)]
  push_cast
  ring

end

end Ising3D
