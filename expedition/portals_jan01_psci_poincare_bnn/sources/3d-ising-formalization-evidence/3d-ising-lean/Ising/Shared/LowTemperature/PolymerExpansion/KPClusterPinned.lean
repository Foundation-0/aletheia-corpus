import Ising.Shared.LowTemperature.PolymerExpansion.KPClusterRoot
import Ising.Shared.LowTemperature.PolymerExpansion.KPClusterGronwall

/-!
# The pinned-cluster bound for a finite hard-core gas

Clause 3 of `combQL_kp_cluster` (`CombQLKPCluster.lean`), for a finite type `P` of polymers with
an incompatibility relation `inc` and nonnegative activities `x`: the pinned sums
`p_n(γ₀) = Σ_{γ ∈ Pⁿ} |φ(γ₀, γ_1, …, γ_n)| Π_i x(γ_i)` obey
`Σ_{n ≤ N} p_n(γ₀)/n! ≤ e^{a(γ₀)}` under the Kotecký-Preiss criterion
(`combQL_kpc_pin_bound`). This is the inductive argument of Faris ("A connected graph identity
and convergence of cluster expansions", 2008), which needs no tree-graph inequality and no sign
information:

* the Ursell function of a tuple is the connected sum `combQL_kpc_K` of the positions, for the
  symmetric hard-core Mayer function `combQL_kpc_eta` (`-1` for incompatible pairs), on a
  general finite label type; it is invariant under relabelling (`combQL_kpc_K_equiv`);
* removing the root `γ₀` and classifying by the component `B` of the first other label
  (`combQL_kpc_conn_root`, `CombQLKPClusterRoot.lean`), with
  `|Π_{b ∈ B} (1 + η(γ₀, γ_b)) - 1| ≤ Σ_{b ∈ B} [γ_b ≁ γ₀]` and the factorisation of the sums
  over positions, gives the recursion `combQL_kpc_pin_rec`:
  `p_{m+1}(γ₀) ≤ Σ_{k ≤ m} C(m, k) (k + 1) c_k p_{m-k}(γ₀)`,
  `c_k = Σ_{γ' ≁ γ₀} x(γ') p_k(γ')`;
* the discrete Grönwall inequality `combQL_kpc_gronwall` and induction on `N` with the
  criterion give the bound.
-/

set_option autoImplicit false

namespace Ising3D

variable {P : Type*}

open Classical in
/-- The symmetric hard-core Mayer function: `-1` for a pair of mutually incompatible polymers,
`0` otherwise. -/
noncomputable def combQL_kpc_eta (inc : P → P → Prop) (p q : P) : ℝ :=
  if inc p q ∧ inc q p then -1 else 0

/-- The hard-core Mayer function is symmetric. -/
theorem combQL_kpc_eta_symm (inc : P → P → Prop) (p q : P) :
    combQL_kpc_eta inc p q = combQL_kpc_eta inc q p := by
  unfold combQL_kpc_eta
  by_cases h : inc p q ∧ inc q p
  · simp only [h, and_self, ↓reduceIte]
  · have h' : ¬(inc q p ∧ inc p q) := fun h' ↦ h ⟨h'.2, h'.1⟩
    simp only [h, h', ↓reduceIte]

/-- The hard-core Mayer function on unordered pairs of polymers. -/
noncomputable def combQL_kpc_edge (inc : P → P → Prop) : Sym2 P → ℝ :=
  Sym2.lift ⟨combQL_kpc_eta inc, combQL_kpc_eta_symm inc⟩

/-- The connected (Ursell) sum of positions `y : κ → P` of a finite label type `κ`: the sum
over the edge sets connecting `κ` of `Π_{ij ∈ E} η(y_i, y_j)`. -/
noncomputable def combQL_kpc_K (inc : P → P → Prop) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (y : κ → P) : ℝ :=
  combQL_kpc_conn (fun e ↦ combQL_kpc_edge inc (e.map y)) Finset.univ

/-- The connected sum is invariant under relabelling. -/
theorem combQL_kpc_K_equiv (inc : P → P → Prop) {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (σ : κ' ≃ κ) (y : κ → P) :
    combQL_kpc_K inc (fun i ↦ y (σ i)) = combQL_kpc_K inc y := by
  unfold combQL_kpc_K combQL_kpc_conn
  rw [blockEq_expf_conn_sum_map σ.toEmbedding (S := Finset.univ) (Finset.map_univ_equiv σ)]
  refine Finset.sum_congr rfl fun E _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Sym2.map_map]
  rfl

/-- The connected sum on a label set `S` is the connected sum of the restricted positions. -/
theorem combQL_kpc_conn_eq_K (inc : P → P → Prop) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (y : κ → P) (S : Finset κ) :
    combQL_kpc_conn (fun e ↦ combQL_kpc_edge inc (e.map y)) S =
      combQL_kpc_K inc (fun i : {i // i ∈ S} ↦ y i) := by
  have hS : (Finset.univ : Finset {i // i ∈ S}).map (Function.Embedding.subtype _) = S := by
    ext i
    simp
  unfold combQL_kpc_K combQL_kpc_conn
  rw [blockEq_expf_conn_sum_map (Function.Embedding.subtype _) hS]
  refine Finset.sum_congr rfl fun E _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Sym2.map_map]
  rfl

/-- The connected sum on the complement of `B` is the connected sum of the positions of the
labels outside `B`. -/
theorem combQL_kpc_conn_compl_eq_K (inc : P → P → Prop) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (y : κ → P) (B : Finset κ) :
    combQL_kpc_conn (fun e ↦ combQL_kpc_edge inc (e.map y)) (Finset.univ \ B) =
      combQL_kpc_K inc (fun i : {i // i ∉ B} ↦ y i) := by
  have hS : (Finset.univ : Finset {i // i ∉ B}).map (Function.Embedding.subtype _) =
      Finset.univ \ B := by
    ext i
    simp
  unfold combQL_kpc_K combQL_kpc_conn
  rw [blockEq_expf_conn_sum_map (Function.Embedding.subtype _) hS]
  refine Finset.sum_congr rfl fun E _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Sym2.map_map]
  rfl

/-- The connected sum of a single position is `1`. -/
theorem combQL_kpc_K_one (inc : P → P → Prop) (y : Fin 1 → P) : combQL_kpc_K inc y = 1 := by
  have hpairs : blockEq_expf_pairs (Finset.univ : Finset (Fin 1)) = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [blockEq_expf_mk_mem_pairs, Subsingleton.elim a b]
  have hconn : blockEq_expf_connOn (Finset.univ : Finset (Fin 1)) ∅ :=
    ⟨⟨0, Finset.mem_univ _⟩, fun u _ v _ ↦ by rw [Subsingleton.elim u v]⟩
  unfold combQL_kpc_K combQL_kpc_conn
  rw [hpairs, Finset.powerset_empty, Finset.filter_singleton]
  simp only [hconn, ↓reduceIte, Finset.sum_singleton, Finset.prod_empty]

/-- The connected sums of the `n`-tuples are the Ursell function, for a symmetric
incompatibility relation. -/
theorem combQL_kpc_ursell_eq {inc : P → P → Prop} (hs : ∀ p q, inc p q → inc q p) {n : ℕ}
    (γ : Fin n → P) : (combQL_ursell inc γ : ℝ) = combQL_kpc_K inc γ := by
  have h := blockEq_expf_conn_sum_fin (combQL_kpc_eta inc) (combQL_kpc_eta_symm inc) γ
  unfold combQL_kpc_K combQL_kpc_conn combQL_kpc_edge
  rw [h]
  unfold combQL_ursell blockEq_gweight
  push_cast
  refine Finset.sum_congr rfl fun H _ ↦ Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h1 : i < j ∧ H.Adj i j
  · by_cases h2 : inc (γ i) (γ j)
    · simp [combQL_kpc_eta, h1, h2, hs _ _ h2]
    · simp [combQL_kpc_eta, h1, h2]
  · simp [h1]

/-- The pinned sums `p_n(γ₀) = Σ_{γ ∈ Pⁿ} |φ(γ₀, γ_1, …, γ_n)| Π_i x(γ_i)`, with the connected
sum `combQL_kpc_K` in place of the Ursell function. -/
noncomputable def combQL_kpc_pin [Fintype P] (inc : P → P → Prop) (x : P → ℝ) (γ₀ : P)
    (n : ℕ) : ℝ :=
  ∑ γ : Fin n → P, |combQL_kpc_K inc (Fin.cons γ₀ γ : Fin (n + 1) → P)| * ∏ i, x (γ i)

/-- `p_0(γ₀) = 1`. -/
theorem combQL_kpc_pin_zero [Fintype P] (inc : P → P → Prop) (x : P → ℝ) (γ₀ : P) :
    combQL_kpc_pin inc x γ₀ 0 = 1 := by
  simp [combQL_kpc_pin, combQL_kpc_K_one]

/-- The pinned sums are nonnegative for nonnegative activities. -/
theorem combQL_kpc_pin_nonneg [Fintype P] (inc : P → P → Prop) {x : P → ℝ}
    (hx : ∀ p, 0 ≤ x p) (γ₀ : P) (n : ℕ) : 0 ≤ combQL_kpc_pin inc x γ₀ n :=
  Finset.sum_nonneg fun γ _ ↦ mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ hx (γ i))

/-- **Sums over the positions of a rooted label type.** For a finite label type with `j + 1`
elements and a root `ρ` carrying the weight `ω₀`, the other labels carrying `x`,
`Σ_z |K(z)| Π_i ω_i(z_i) = Σ_p ω₀(p) p_j(p)`. -/
theorem combQL_kpc_sum_root [Fintype P] (inc : P → P → Prop) (x : P → ℝ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (ρ : κ) {j : ℕ} (hc : Fintype.card κ = j + 1) (ω₀ : P → ℝ) :
    ∑ z : κ → P, |combQL_kpc_K inc z| * ∏ i, (if i = ρ then ω₀ (z i) else x (z i)) =
      ∑ p, ω₀ p * combQL_kpc_pin inc x p j := by
  obtain ⟨σ, hσ⟩ := blockEq_expf_exists_equiv_root ρ hc
  have h1 : ∑ z : κ → P, |combQL_kpc_K inc z| * ∏ i, (if i = ρ then ω₀ (z i) else x (z i)) =
      ∑ z : Fin (j + 1) → P, |combQL_kpc_K inc z| *
        ∏ i, (if i = 0 then ω₀ (z i) else x (z i)) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl P)) _ _ fun z ↦ ?_
    have hK : combQL_kpc_K inc (Equiv.arrowCongr σ.symm (Equiv.refl P) z) =
        combQL_kpc_K inc z := combQL_kpc_K_equiv inc σ z
    rw [hK, ← Fintype.prod_equiv σ (fun i ↦ if i = 0 then ω₀ (z (σ i)) else x (z (σ i)))
      (fun i ↦ if i = ρ then ω₀ (z i) else x (z i)) fun i ↦ ?_]
    · rfl
    · have hiff : σ i = ρ ↔ i = 0 := by rw [← hσ, σ.apply_eq_iff_eq]
      simp only [hiff]
  rw [h1, ← (Fin.consEquiv fun _ : Fin (j + 1) ↦ P).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [combQL_kpc_pin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hc : (Fin.consEquiv fun _ : Fin (j + 1) ↦ P) (p, γ) = Fin.cons p γ := rfl
  rw [hc, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
  ring

open Classical in
/-- The hard-core factor of the edges joining the root to a block: `Π_{b ∈ B} (1 + η(γ₀, z_b))
- 1` has modulus at most the number of `b ∈ B` with `z_b` incompatible with `γ₀`. -/
theorem combQL_kpc_abs_prod_sub_one_le (inc : P → P → Prop) (γ₀ : P) {ι : Type*}
    (B : Finset ι) (z : ι → P) :
    |∏ b ∈ B, (1 + combQL_kpc_eta inc γ₀ (z b)) - 1| ≤
      ∑ b ∈ B, (if inc γ₀ (z b) then (1 : ℝ) else 0) := by
  have hnn : 0 ≤ ∑ b ∈ B, (if inc γ₀ (z b) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun b _ ↦ by split_ifs <;> norm_num
  by_cases h : ∃ b ∈ B, inc γ₀ (z b) ∧ inc (z b) γ₀
  · obtain ⟨b, hb, hinc⟩ := h
    have h0 : ∏ b ∈ B, (1 + combQL_kpc_eta inc γ₀ (z b)) = 0 :=
      Finset.prod_eq_zero hb (by simp [combQL_kpc_eta, hinc])
    rw [h0, zero_sub, abs_neg, abs_one]
    have hle := Finset.single_le_sum (f := fun b ↦ if inc γ₀ (z b) then (1 : ℝ) else 0)
      (fun b _ ↦ by split_ifs <;> norm_num) hb
    simp only [hinc.1, ↓reduceIte] at hle
    exact hle
  · push Not at h
    have h1 : ∏ b ∈ B, (1 + combQL_kpc_eta inc γ₀ (z b)) = 1 :=
      Finset.prod_eq_one fun b hb ↦ by
        have hn : ¬(inc γ₀ (z b) ∧ inc (z b) γ₀) := fun h' ↦ h b hb h'.1 h'.2
        simp [combQL_kpc_eta, hn]
    rw [h1, sub_self, abs_zero]
    exact hnn

/-- Counting the subsets of a set `U` with `m + 1` elements that contain a given element by
their cardinality: there are `C(m, k)` of cardinality `k + 1`. -/
theorem combQL_kpc_sum_card {ι : Type*} [DecidableEq ι] {U : Finset ι} {a : ι} (ha : a ∈ U)
    {m : ℕ} (hU : U.card = m + 1) (F : ℕ → ℝ) :
    ∑ B ∈ U.powerset with a ∈ B, F B.card =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * F (k + 1) := by
  have h1 : ∑ B ∈ U.powerset with a ∈ B, F B.card =
      ∑ A ∈ (U.erase a).powerset, F (A.card + 1) := by
    refine Finset.sum_nbij' (fun B ↦ B.erase a) (fun A ↦ insert a A) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase _
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1))
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha
        ((Finset.mem_powerset.mp hA).trans (Finset.erase_subset _ _))),
        Finset.mem_insert_self _ _⟩
    · intro B hB
      exact Finset.insert_erase (Finset.mem_filter.mp hB).2
    · intro A hA
      exact Finset.erase_insert fun h ↦ by
        simpa using Finset.mem_powerset.mp hA h
    · intro B hB
      have h0 := (Finset.mem_filter.mp hB).2
      rw [Finset.card_erase_of_mem h0, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, h0⟩)]
  rw [h1, Finset.sum_powerset_apply_card (fun k ↦ F (k + 1)), Finset.card_erase_of_mem ha, hU,
    Nat.add_sub_cancel]
  simp [nsmul_eq_mul]

open Classical in
/-- **The pointwise root expansion.** For positions `z` of the labels `0, 1, …, m + 1` with the
root weight `[z_0 = γ₀]` and the weights `x` elsewhere, `|K(z)|` times the weight is at most
the sum over the blocks `1 ∈ B ⊆ {1, …, m + 1}` and the labels `β ∈ B` of the products of the
weighted connected sums of `B` (with the extra factor `[z_β ≁ γ₀]` at `β`) and of the
complement of `B`. -/
theorem combQL_kpc_pointwise [Fintype P] (inc : P → P → Prop) {x : P → ℝ} (hx : ∀ p, 0 ≤ x p)
    (γ₀ : P) (m : ℕ) (z : Fin (m + 2) → P) :
    |combQL_kpc_K inc z| *
        ∏ i, (if i = 0 then (if z i = γ₀ then (1 : ℝ) else 0) else x (z i)) ≤
      ∑ B ∈ (Finset.univ.erase (0 : Fin (m + 2))).powerset with (1 : Fin (m + 2)) ∈ B,
        ∑ β : {i // i ∈ B},
          (|combQL_kpc_K inc (fun i : {i // i ∈ B} ↦ z i)| *
            ∏ i : {i // i ∈ B}, (if i = β then
              (if inc γ₀ (z i) then (1 : ℝ) else 0) * x (z i) else x (z i))) *
          (|combQL_kpc_K inc (fun i : {i // i ∉ B} ↦ z i)| *
            ∏ i : {i // i ∉ B}, (if (i : Fin (m + 2)) = 0 then
              (if z i = γ₀ then (1 : ℝ) else 0) else x (z i))) := by
  have hnnB : ∀ (B : Finset (Fin (m + 2))) (β : {i // i ∈ B}), 0 ≤
      ∏ i : {i // i ∈ B}, (if i = β then
        (if inc γ₀ (z i) then (1 : ℝ) else 0) * x (z i) else x (z i)) := fun B β ↦
    Finset.prod_nonneg fun i _ ↦ by
      split_ifs
      · rw [one_mul]; exact hx _
      · rw [zero_mul]
      · exact hx _
  have hnnC : ∀ (B : Finset (Fin (m + 2))), 0 ≤
      ∏ i : {i // i ∉ B}, (if (i : Fin (m + 2)) = 0 then
        (if z i = γ₀ then (1 : ℝ) else 0) else x (z i)) := fun B ↦
    Finset.prod_nonneg fun i _ ↦ by
      split_ifs
      · exact zero_le_one
      · exact le_refl 0
      · exact hx _
  have hRHS : 0 ≤ ∑ B ∈ (Finset.univ.erase (0 : Fin (m + 2))).powerset with
      (1 : Fin (m + 2)) ∈ B, ∑ β : {i // i ∈ B},
        (|combQL_kpc_K inc (fun i : {i // i ∈ B} ↦ z i)| *
          ∏ i : {i // i ∈ B}, (if i = β then
            (if inc γ₀ (z i) then (1 : ℝ) else 0) * x (z i) else x (z i))) *
        (|combQL_kpc_K inc (fun i : {i // i ∉ B} ↦ z i)| *
          ∏ i : {i // i ∉ B}, (if (i : Fin (m + 2)) = 0 then
            (if z i = γ₀ then (1 : ℝ) else 0) else x (z i))) :=
    Finset.sum_nonneg fun B _ ↦ Finset.sum_nonneg fun β _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (hnnB B β)) (mul_nonneg (abs_nonneg _) (hnnC B))
  by_cases hz : z 0 = γ₀
  swap
  · have h0 : ∏ i, (if i = 0 then (if z i = γ₀ then (1 : ℝ) else 0) else x (z i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hz])
    rw [h0, mul_zero]
    exact hRHS
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hroot := combQL_kpc_conn_root (fun e ↦ combQL_kpc_edge inc (e.map z))
    (Finset.mem_univ (0 : Fin (m + 2))) (Finset.mem_univ 1) h01
  have hK : combQL_kpc_K inc z = ∑ B ∈ (Finset.univ.erase (0 : Fin (m + 2))).powerset with
      (1 : Fin (m + 2)) ∈ B, combQL_kpc_K inc (fun i : {i // i ∈ B} ↦ z i) *
        (∏ b ∈ B, (1 + combQL_kpc_eta inc γ₀ (z b)) - 1) *
        combQL_kpc_K inc (fun i : {i // i ∉ B} ↦ z i) := by
    rw [show combQL_kpc_K inc z = combQL_kpc_conn (fun e ↦ combQL_kpc_edge inc (e.map z))
      Finset.univ from rfl, hroot]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hprod : ∏ b ∈ B, (1 + combQL_kpc_edge inc (Sym2.map z s(0, b))) =
        ∏ b ∈ B, (1 + combQL_kpc_eta inc γ₀ (z b)) := Finset.prod_congr rfl fun b _ ↦ by
      rw [Sym2.map_mk, combQL_kpc_edge, Sym2.lift_mk, hz]
    rw [combQL_kpc_conn_eq_K, combQL_kpc_conn_compl_eq_K, hprod]
  set W := ∏ i, (if i = 0 then (if z i = γ₀ then (1 : ℝ) else 0) else x (z i)) with hW
  have hW0 : 0 ≤ W := Finset.prod_nonneg fun i _ ↦ by
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
    · exact hx _
  have hbound : |combQL_kpc_K inc z| ≤ ∑ B ∈ (Finset.univ.erase (0 : Fin (m + 2))).powerset with
      (1 : Fin (m + 2)) ∈ B, |combQL_kpc_K inc (fun i : {i // i ∈ B} ↦ z i)| *
        (∑ b ∈ B, (if inc γ₀ (z b) then (1 : ℝ) else 0)) *
        |combQL_kpc_K inc (fun i : {i // i ∉ B} ↦ z i)| := by
    rw [hK]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (combQL_kpc_abs_prod_sub_one_le inc γ₀ B z) (abs_nonneg _)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_right hbound hW0).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have h0B : (0 : Fin (m + 2)) ∉ B := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h)).1 rfl
  have hWsplit : W = (∏ i : {i // i ∈ B}, x (z i)) *
      ∏ i : {i // i ∉ B}, (if (i : Fin (m + 2)) = 0 then
        (if z i = γ₀ then (1 : ℝ) else 0) else x (z i)) := by
    rw [hW, ← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i ∈ B)]
    have hB' : ∀ i : {i // i ∈ B}, (if (i : Fin (m + 2)) = 0 then
        (if z i = γ₀ then (1 : ℝ) else 0) else x (z i)) = x (z i) := by
      intro i
      have hi : (i : Fin (m + 2)) ≠ 0 := fun h ↦ h0B (h ▸ i.2)
      simp only [hi, ↓reduceIte]
    simp only [hB']
    congr 1
    exact Finset.prod_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ ↦ rfl
  have hβ : ∀ β : {i // i ∈ B}, (if inc γ₀ (z β) then (1 : ℝ) else 0) *
      ∏ i : {i // i ∈ B}, x (z i) = ∏ i : {i // i ∈ B}, (if i = β then
        (if inc γ₀ (z i) then (1 : ℝ) else 0) * x (z i) else x (z i)) := by
    intro β
    have h1 : ∀ i : {i // i ∈ B}, (if i = β then
        (if inc γ₀ (z i) then (1 : ℝ) else 0) * x (z i) else x (z i)) =
        (if i = β then (if inc γ₀ (z i) then (1 : ℝ) else 0) else 1) * x (z i) := by
      intro i
      split_ifs <;> simp
    rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  rw [hWsplit, ← Finset.sum_coe_sort B, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← hβ β]
  ring

open Classical in
/-- **The recursion of the pinned sums**:
`p_{m+1}(γ₀) ≤ Σ_{k ≤ m} C(m, k) (k + 1) c_k p_{m-k}(γ₀)` with
`c_k = Σ_{γ' ≁ γ₀} x(γ') p_k(γ')`. -/
theorem combQL_kpc_pin_rec [Fintype P] (inc : P → P → Prop) {x : P → ℝ} (hx : ∀ p, 0 ≤ x p)
    (γ₀ : P) (m : ℕ) :
    combQL_kpc_pin inc x γ₀ (m + 1) ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
      (((k : ℝ) + 1) * ((∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p *
        combQL_kpc_pin inc x p k) * combQL_kpc_pin inc x γ₀ (m - k))) := by
  have h0 := combQL_kpc_sum_root inc x (0 : Fin (m + 2)) (j := m + 1) (by simp)
    (fun p ↦ if p = γ₀ then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  rw [← h0]
  refine (Finset.sum_le_sum fun z _ ↦ combQL_kpc_pointwise inc hx γ₀ m z).trans (le_of_eq ?_)
  have hU : ((Finset.univ : Finset (Fin (m + 2))).erase 0).card = m + 1 := by simp
  have h1U : (1 : Fin (m + 2)) ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
  have hcount := combQL_kpc_sum_card h1U hU (fun n ↦ (n : ℝ) *
    ((∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p * combQL_kpc_pin inc x p (n - 1)) *
      combQL_kpc_pin inc x γ₀ (m + 1 - n)))
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one] at hcount
  rw [← hcount, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  have h1B := (Finset.mem_filter.mp hB).2
  have h0B : (0 : Fin (m + 2)) ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
  have hBcard : B.card ≤ m + 1 := hU ▸ Finset.card_le_card hBsub
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨1, h1B⟩
  rw [Finset.sum_comm]
  have hterm : ∀ β : {i // i ∈ B}, ∑ z : Fin (m + 2) → P,
      (|combQL_kpc_K inc (fun i : {i // i ∈ B} ↦ z i)| *
        ∏ i : {i // i ∈ B}, (if i = β then
          (if inc γ₀ (z i) then (1 : ℝ) else 0) * x (z i) else x (z i))) *
      (|combQL_kpc_K inc (fun i : {i // i ∉ B} ↦ z i)| *
        ∏ i : {i // i ∉ B}, (if (i : Fin (m + 2)) = 0 then
          (if z i = γ₀ then (1 : ℝ) else 0) else x (z i))) =
      (∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p * combQL_kpc_pin inc x p (B.card - 1)) *
        combQL_kpc_pin inc x γ₀ (m + 1 - B.card) := by
    intro β
    have hsplit := blockEq_expf_sum_pi_split (fun _ : Fin (m + 2) ↦ (Finset.univ : Finset P)) B
      (fun y ↦ |combQL_kpc_K inc y| * ∏ i : {i // i ∈ B}, (if i = β then
          (if inc γ₀ (y i) then (1 : ℝ) else 0) * x (y i) else x (y i)))
      (fun y ↦ |combQL_kpc_K inc y| * ∏ i : {i // i ∉ B}, (if (i : Fin (m + 2)) = 0 then
          (if y i = γ₀ then (1 : ℝ) else 0) else x (y i)))
    simp only [Fintype.piFinset_univ] at hsplit
    rw [hsplit]
    have hA := combQL_kpc_sum_root inc x β (j := B.card - 1)
      (by rw [Fintype.card_coe]; omega) (fun p ↦ (if inc γ₀ p then (1 : ℝ) else 0) * x p)
    have hiff : ∀ i : {i // i ∉ B}, (i : Fin (m + 2)) = 0 ↔ i = ⟨0, h0B⟩ := fun i ↦ by
      rw [Subtype.ext_iff]
    have hC := combQL_kpc_sum_root inc x (⟨0, h0B⟩ : {i // i ∉ B}) (j := m + 1 - B.card)
      (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega)
      (fun p ↦ if p = γ₀ then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hC
    simp only [hiff]
    rw [hA, hC]
  rw [Finset.sum_congr rfl fun β _ ↦ hterm β, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]

open Classical in
/-- **The pinned-cluster bound.** Under the Kotecký-Preiss criterion
`Σ_{γ' ≁ γ} x(γ') e^{a(γ')} ≤ a(γ)` for nonnegative activities `x`, the pinned sums obey
`Σ_{n ≤ N} p_n(γ₀)/n! ≤ e^{a(γ₀)}` for every `N` and every polymer `γ₀`. -/
theorem combQL_kpc_pin_bound [Fintype P] (inc : P → P → Prop) {x : P → ℝ}
    (hx : ∀ p, 0 ≤ x p) (a : P → ℝ)
    (hkp : ∀ γ, ∑ p ∈ Finset.univ.filter (inc γ), x p * Real.exp (a p) ≤ a γ) (N : ℕ)
    (γ₀ : P) :
    ∑ n ∈ Finset.range (N + 1), combQL_kpc_pin inc x γ₀ n / n.factorial ≤
      Real.exp (a γ₀) := by
  have ha : ∀ γ, 0 ≤ a γ := fun γ ↦ (Finset.sum_nonneg fun p _ ↦
    mul_nonneg (hx p) (Real.exp_pos _).le).trans (hkp γ)
  have hχ : ∀ γ p, 0 ≤ (if inc γ p then (1 : ℝ) else 0) := fun γ p ↦ by
    split_ifs <;> norm_num
  induction N generalizing γ₀ with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, combQL_kpc_pin_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact Real.one_le_exp (ha γ₀)
  | succ N ih =>
    have hg := combQL_kpc_gronwall (fun n ↦ combQL_kpc_pin inc x γ₀ n / n.factorial)
      (fun k ↦ (∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p * combQL_kpc_pin inc x p k) /
        k.factorial)
      (fun n ↦ div_nonneg (combQL_kpc_pin_nonneg inc hx γ₀ n) (Nat.cast_nonneg _))
      (fun k ↦ div_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (hχ γ₀ p)
        (hx p)) (combQL_kpc_pin_nonneg inc hx p k)) (Nat.cast_nonneg _))
      (by simp [combQL_kpc_pin_zero]) (fun m ↦ ?_) (N + 1)
    · refine hg.trans (Real.exp_le_exp.mpr ?_)
      calc ∑ k ∈ Finset.range (N + 1), (∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p *
            combQL_kpc_pin inc x p k) / k.factorial =
          ∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p *
            ∑ k ∈ Finset.range (N + 1), combQL_kpc_pin inc x p k / k.factorial := by
            simp only [Finset.sum_div, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ ≤ ∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p * Real.exp (a p) :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (ih p)
              (mul_nonneg (hχ γ₀ p) (hx p))
        _ = ∑ p ∈ Finset.univ.filter (inc γ₀), x p * Real.exp (a p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs <;> ring
        _ ≤ a γ₀ := hkp γ₀
    · have hrec := combQL_kpc_pin_rec inc hx γ₀ m
      have hm : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      calc ((m : ℝ) + 1) * (combQL_kpc_pin inc x γ₀ (m + 1) / (m + 1).factorial) =
            combQL_kpc_pin inc x γ₀ (m + 1) / m.factorial := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            field_simp
            push_cast
            ring
        _ ≤ (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
              (((k : ℝ) + 1) * ((∑ p, (if inc γ₀ p then (1 : ℝ) else 0) * x p *
                combQL_kpc_pin inc x p k) * combQL_kpc_pin inc x γ₀ (m - k)))) /
              m.factorial := div_le_div_of_nonneg_right hrec hm.le
        _ = _ := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hch : (m.choose k : ℝ) * k.factorial * (m - k).factorial = m.factorial := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
            have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hmk0 : ((m - k).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hc0 : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
            rw [← hch]
            field_simp

end Ising3D
