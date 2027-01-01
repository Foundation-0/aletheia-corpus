import Ising.Shared.HighField.Virial.Definitions
import Ising.Shared.HighField.Virial.ExpCore
import Ising.Shared.HighField.Virial.ExpSeries

/-!
# The exponential formula for labelled graphs with positions (stage K2, part a/b)

For a pair function `f : V → V → ℝ` and a finite set `T` of positions put

* `W_n = Σ_{x ∈ Tⁿ} Π_{i<j} (1 + f(x_i, x_j))` (`blockEq_gasSum f T n`),
* `C_n = Σ_{x ∈ Tⁿ} Σ_{H connected on [n]} Π_{ij ∈ E(H)} f(x_i, x_j)`
  (`blockEq_ursellSum f T n`).

Expanding the product over all pairs is a sum over all labelled graphs on `[n]`; every graph is
the disjoint union of its connected components, the edge product and the position sums factor
over the components, and the exponential of the generating series of the connected sums counts
unordered sets of components.  Hence `Σ_n W_n Xⁿ/n! = exp(Σ_n C_n Xⁿ/n!)` in `ℝ⟦X⟧`
(`blockEq_exp_formula`): the logarithm of the "gas" series retains exactly the connected graphs
(Mayer's theorem), with repeated positions allowed.

Proof.  Classifying the graphs on `n + 1` labels by the connected component of the label `0`
(`blockEq_expf_gas_root` in `BlockEqExpCore.lean`, for general label types and graphs given by
edge sets) gives the recursion `W_{n+1} = Σ_{k ≤ n} (n choose k) C_{k+1} W_{n-k}`
(`blockEq_expf_gasSum_succ`); this says that both sides of the formula solve the formal
differential equation `y' = (Σ_n C_n Xⁿ/n!)' y` with constant coefficient `1`
(`blockEq_expf_of_rec` in `BlockEqExpSeries.lean`).

Rooted version (`blockEq_exp_formula_rooted`).  With the position of the label `0` pinned at a
point `o` (not necessarily in `T`) and the other `n` positions summed over `T`, the sums
`W°_n` (`blockEq_gasSumRooted`) and `C°_n` (`blockEq_ursellSumRooted`) over `n + 1` labels
satisfy `W°_n = Σ_{k ≤ n} (n choose k) C°_k W_{n-k}` (`blockEq_expf_gasSumRooted_rec`, the same
classification by the component of the label `0`), i.e.
`Σ_n W°_n Xⁿ/n! = (Σ_n C°_n Xⁿ/n!) (Σ_n W_n Xⁿ/n!)`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- The weight `Π_{ij ∈ E(H)} f(x_i, x_j)` of a labelled graph with positions, for a general pair
function `f`. -/
def blockEq_gweight {V : Type*} {n : ℕ} (f : V → V → ℝ) (H : SimpleGraph (Fin n))
    (x : Fin n → V) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ H.Adj i j then f (x i) (x j) else 1

/-- The weight of the block module is the general weight of the Mayer bond. -/
theorem blockEq_weight_eq_gweight {V : Type*} {n : ℕ} (G : SimpleGraph V) (β : ℝ)
    (H : SimpleGraph (Fin n)) (x : Fin n → V) :
    blockRed_weight G β H x = blockEq_gweight (blockRed_mayerF G β) H x :=
  rfl

/-- `W_n = Σ_{x ∈ Tⁿ} Π_{i<j} (1 + f(x_i, x_j))`: the labelled "gas" sum over positions in `T`. -/
def blockEq_gasSum {V : Type*} (f : V → V → ℝ) (T : Finset V) (n : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
    ∏ i : Fin n, ∏ j : Fin n, if i < j then 1 + f (x i) (x j) else 1

/-- `C_n = Σ_{x ∈ Tⁿ} Σ_{H connected on [n]} Π_{ij ∈ E(H)} f(x_i, x_j)`: the connected (Ursell)
sum over positions in `T`. -/
def blockEq_ursellSum {V : Type*} (f : V → V → ℝ) (T : Finset V) (n : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
    ∑ H ∈ blockRed_connGraphs n, blockEq_gweight f H x

/-! ## Products and sums over edge sets of `Fin n` -/

/-- A product over a set of unordered pairs of distinct elements of `Fin n` is a double product
over the ordered pairs `i < j`. -/
theorem blockEq_expf_prod_edges_fin {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : E ⊆ blockEq_expf_pairs Finset.univ) (h : Sym2 (Fin n) → ℝ) :
    ∏ i : Fin n, ∏ j : Fin n, (if i < j ∧ s(i, j) ∈ E then h s(i, j) else 1) =
      ∏ e ∈ E, h e := by
  have h1 : ∏ i : Fin n, ∏ j : Fin n, (if i < j ∧ s(i, j) ∈ E then h s(i, j) else 1) =
      ∏ p : Fin n × Fin n with p.1 < p.2 ∧ s(p.1, p.2) ∈ E, h s(p.1, p.2) := by
    rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  rw [h1]
  refine Finset.prod_nbij (fun p ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hp'
      exact absurd hp' (lt_asymm hq')
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := (blockEq_expf_mk_mem_pairs.mp (hE he)).2.2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩),
          rfl⟩
      · exact ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt, Sym2.eq_swap ▸ he⟩), Sym2.eq_swap⟩
  · intro p _
    rfl

/-- The product over all pairs of labels of `Fin n`, for the pair function `f` evaluated at
the positions `x`, is the double product over `i < j`. -/
theorem blockEq_expf_pairs_prod_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    {n : ℕ} (x : Fin n → V) :
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin n)),
        (1 + Sym2.lift ⟨f, hf⟩ (e.map x)) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then 1 + f (x i) (x j) else 1 := by
  rw [← blockEq_expf_prod_edges_fin _ subset_rfl]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, blockEq_expf_mk_mem_pairs, hij.ne]
  · simp [hij]

/-- The sum over the edge sets connecting `Fin n` of the edge products is the sum over the
connected graphs of the weights `blockEq_gweight`. -/
theorem blockEq_expf_conn_sum_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    {n : ℕ} (x : Fin n → V) :
    ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset (Fin n))).powerset with
        blockEq_expf_connOn Finset.univ E, ∏ e ∈ E, Sym2.lift ⟨f, hf⟩ (e.map x) =
      ∑ H ∈ blockRed_connGraphs n, blockEq_gweight f H x := by
  rw [← blockEq_expf_sum_connected]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [← blockEq_expf_prod_edges_fin (blockEq_expf_edges H) (blockEq_expf_edges_subset H)]
  unfold blockEq_gweight
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp [blockEq_expf_mk_mem_edges]

/-- The gas sum of the label type `Fin n` with all positions in `T` is `blockEq_gasSum`. -/
theorem blockEq_expf_gas_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (n : ℕ) :
    blockEq_expf_gas (Sym2.lift ⟨f, hf⟩) (fun _ : Fin n ↦ T) = blockEq_gasSum f T n :=
  Finset.sum_congr rfl fun x _ ↦ blockEq_expf_pairs_prod_fin f hf x

/-- The connected sum of the label type `Fin n` with all positions in `T` is
`blockEq_ursellSum`. -/
theorem blockEq_expf_urs_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (n : ℕ) :
    blockEq_expf_urs (Sym2.lift ⟨f, hf⟩) (fun _ : Fin n ↦ T) = blockEq_ursellSum f T n :=
  Finset.sum_congr rfl fun x _ ↦ blockEq_expf_conn_sum_fin f hf x

/-! ## Counting the subsets containing the root -/

/-- A sum over the subsets of `Fin (n+1)` containing `0` of a function of the cardinality:
there are `(n choose k)` such subsets of cardinality `k + 1`. -/
theorem blockEq_expf_sum_card_root (n : ℕ) (F : ℕ → ℝ) :
    ∑ S : Finset (Fin (n + 1)) with (0 : Fin (n + 1)) ∈ S, F S.card =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * F (k + 1) := by
  have h1 : ∑ S : Finset (Fin (n + 1)) with (0 : Fin (n + 1)) ∈ S, F S.card =
      ∑ A ∈ (Finset.univ.erase (0 : Fin (n + 1))).powerset, F (A.card + 1) := by
    refine Finset.sum_nbij' (fun S ↦ S.erase 0) (fun A ↦ insert 0 A) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.subset_univ _))
    · intro A _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro S hS
      exact Finset.insert_erase (Finset.mem_filter.mp hS).2
    · intro A hA
      exact Finset.erase_insert fun h ↦ by simpa using Finset.mem_powerset.mp hA h
    · intro S hS
      have h0 := (Finset.mem_filter.mp hS).2
      have hpos := Finset.card_pos.mpr ⟨0, h0⟩
      rw [Finset.card_erase_of_mem h0, Nat.sub_add_cancel hpos]
  rw [h1, Finset.sum_powerset_apply_card (fun m ↦ F (m + 1))]
  simp [nsmul_eq_mul]

/-! ## The recursion and the exponential formula -/

/-- `W_0 = 1`. -/
theorem blockEq_expf_gasSum_zero {V : Type*} (f : V → V → ℝ) (T : Finset V) :
    blockEq_gasSum f T 0 = 1 := by
  simp [blockEq_gasSum]

/-- `C_0 = 0`: there is no connected graph on the empty label set. -/
theorem blockEq_expf_ursellSum_zero {V : Type*} (f : V → V → ℝ) (T : Finset V) :
    blockEq_ursellSum f T 0 = 0 := by
  have h0 : blockRed_connGraphs 0 = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun H _ hc ↦ hc.nonempty.elim Fin.elim0
  simp [blockEq_ursellSum, h0]

/-- The gas sum over the labels outside a set `S` of `Fin (n+1)`, all positions in `T`, is
`W_{n+1-|S|}`. -/
theorem blockEq_expf_gas_compl {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) {n : ℕ} (S : Finset (Fin (n + 1))) :
    blockEq_expf_gas (Sym2.lift ⟨f, hf⟩) (fun _ : {i // i ∉ S} ↦ T) =
      blockEq_gasSum f T (n + 1 - S.card) := by
  have hc : Fintype.card {i // i ∉ S} = n + 1 - S.card := by
    simp [Fintype.card_subtype_compl]
  rw [blockEq_expf_gas_congr _ _ (Fintype.equivFinOfCardEq hc).symm, blockEq_expf_gas_fin f hf]

/-- **The recursion behind the exponential formula**:
`W_{n+1} = Σ_{k ≤ n} (n choose k) C_{k+1} W_{n-k}` (classify the graphs on `n + 1` labels by the
connected component of the label `0`, which has `k + 1` elements). -/
theorem blockEq_expf_gasSum_succ {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (n : ℕ) :
    blockEq_gasSum f T (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (blockEq_ursellSum f T (k + 1) * blockEq_gasSum f T (n - k)) := by
  calc blockEq_gasSum f T (n + 1)
      = blockEq_expf_gas (Sym2.lift ⟨f, hf⟩) (fun _ : Fin (n + 1) ↦ T) :=
        (blockEq_expf_gas_fin f hf T (n + 1)).symm
    _ = ∑ S : Finset (Fin (n + 1)) with (0 : Fin (n + 1)) ∈ S,
          blockEq_expf_urs (Sym2.lift ⟨f, hf⟩) (fun _ : {i // i ∈ S} ↦ T) *
            blockEq_expf_gas (Sym2.lift ⟨f, hf⟩) (fun _ : {i // i ∉ S} ↦ T) :=
        blockEq_expf_gas_root _ _ 0
    _ = ∑ S : Finset (Fin (n + 1)) with (0 : Fin (n + 1)) ∈ S,
          blockEq_ursellSum f T S.card * blockEq_gasSum f T (n + 1 - S.card) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [blockEq_expf_urs_congr _ _ S.equivFin.symm, blockEq_expf_urs_fin f hf,
          blockEq_expf_gas_compl f hf T S]
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (blockEq_ursellSum f T (k + 1) * blockEq_gasSum f T (n + 1 - (k + 1))) :=
        blockEq_expf_sum_card_root n
          (fun m ↦ blockEq_ursellSum f T m * blockEq_gasSum f T (n + 1 - m))
    _ = _ := by simp only [Nat.add_sub_add_right]

/-- **The exponential formula (Mayer's theorem) with positions.** For a symmetric pair function
`f` and a finite set `T` of positions,
`Σ_n W_n Xⁿ/n! = exp(Σ_n C_n Xⁿ/n!)` as formal power series. -/
theorem blockEq_exp_formula {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) :
    PowerSeries.mk (fun n ↦ blockEq_gasSum f T n / n.factorial) =
      (PowerSeries.exp ℝ).subst
        (PowerSeries.mk fun n ↦ blockEq_ursellSum f T n / n.factorial) :=
  blockEq_expf_of_rec _ _ (blockEq_expf_gasSum_zero f T) (blockEq_expf_ursellSum_zero f T)
    (blockEq_expf_gasSum_succ f hf T)

/-! ## The rooted version -/

/-- `W°_n = Σ_{y ∈ Tⁿ} Π_{i<j} (1 + f(x_i, x_j))` over the `n + 1` labels `x = (o, y)`. -/
def blockEq_gasSumRooted {V : Type*} (f : V → V → ℝ) (T : Finset V) (o : V) (n : ℕ) : ℝ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
    ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
      if i < j then 1 + f ((Fin.cons o y : Fin (n + 1) → V) i) ((Fin.cons o y : Fin (n + 1) → V) j)
      else 1

/-- `C°_n = Σ_{y ∈ Tⁿ} Σ_{H connected on n+1 labels} Π_{ij ∈ E(H)} f(x_i, x_j)`, `x = (o, y)`. -/
def blockEq_ursellSumRooted {V : Type*} (f : V → V → ℝ) (T : Finset V) (o : V) (n : ℕ) : ℝ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
    ∑ H ∈ blockRed_connGraphs (n + 1), blockEq_gweight f H (Fin.cons o y : Fin (n + 1) → V)

/-- A sum over the positions of `n + 1` labels, the label `0` pinned at `o` and the others in
`T`, is the sum over `y ∈ Tⁿ` at the positions `(o, y)`. -/
theorem blockEq_expf_sum_cons {V : Type*} (T : Finset V) (o : V) {n : ℕ}
    (F : (Fin (n + 1) → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun i : Fin (n + 1) ↦ if i = 0 then {o} else T), F x =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ T), F (Fin.cons o y) := by
  have hcons : ∀ x ∈ Fintype.piFinset (fun i : Fin (n + 1) ↦ if i = 0 then {o} else T),
      (Fin.cons o (Fin.tail x) : Fin (n + 1) → V) = x := by
    intro x hx
    have h0 : x 0 = o := by simpa using Fintype.mem_piFinset.mp hx 0
    rw [← h0, Fin.cons_self_tail]
  refine Finset.sum_nbij' (fun x ↦ Fin.tail x) (fun y ↦ Fin.cons o y) ?_ ?_ hcons ?_ ?_
  · intro x hx
    refine Fintype.mem_piFinset.mpr fun a ↦ ?_
    simpa [Fin.succ_ne_zero, Fin.tail] using Fintype.mem_piFinset.mp hx a.succ
  · intro y hy
    refine Fintype.mem_piFinset.mpr fun a ↦ ?_
    induction a using Fin.cases with
    | zero => simp
    | succ b => simpa [Fin.succ_ne_zero] using Fintype.mem_piFinset.mp hy b
  · intro y _
    exact Fin.tail_cons _ _
  · intro x hx
    rw [hcons x hx]

/-- The rooted gas sum in edge-set form. -/
theorem blockEq_expf_gas_fin_rooted {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) (n : ℕ) :
    blockEq_expf_gas (Sym2.lift ⟨f, hf⟩) (fun i : Fin (n + 1) ↦ if i = 0 then {o} else T) =
      blockEq_gasSumRooted f T o n := by
  unfold blockEq_expf_gas
  rw [blockEq_expf_sum_cons]
  exact Finset.sum_congr rfl fun y _ ↦ blockEq_expf_pairs_prod_fin f hf _

/-- The rooted connected sum in edge-set form. -/
theorem blockEq_expf_urs_fin_rooted {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) (n : ℕ) :
    blockEq_expf_urs (Sym2.lift ⟨f, hf⟩) (fun i : Fin (n + 1) ↦ if i = 0 then {o} else T) =
      blockEq_ursellSumRooted f T o n := by
  unfold blockEq_expf_urs
  rw [blockEq_expf_sum_cons]
  exact Finset.sum_congr rfl fun y _ ↦ blockEq_expf_conn_sum_fin f hf _

/-- The connected sum over a set `S ∋ 0` of labels of `Fin (n+1)`, the label `0` pinned at `o`,
is `C°_{|S|-1}`. -/
theorem blockEq_expf_urs_root_set {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∈ S) :
    blockEq_expf_urs (Sym2.lift ⟨f, hf⟩)
        (fun i : {i // i ∈ S} ↦ if (i : Fin (n + 1)) = 0 then {o} else T) =
      blockEq_ursellSumRooted f T o (S.card - 1) := by
  have hpos := Finset.card_pos.mpr ⟨0, h0⟩
  have hc : Fintype.card {i // i ∈ S} = S.card - 1 + 1 := by
    rw [Fintype.card_coe, Nat.sub_add_cancel hpos]
  obtain ⟨σ, hσ⟩ := blockEq_expf_exists_equiv_root (⟨0, h0⟩ : {i // i ∈ S}) hc
  rw [blockEq_expf_urs_congr _ _ σ, ← blockEq_expf_urs_fin_rooted f hf]
  congr 1
  funext a
  have hiff : ((σ a : {i // i ∈ S}) : Fin (n + 1)) = 0 ↔ a = 0 := by
    rw [← σ.apply_eq_iff_eq (x := a) (y := 0), hσ, Subtype.ext_iff]
  simp only [hiff]

/-- **The rooted recursion**: `W°_n = Σ_{k ≤ n} (n choose k) C°_k W_{n-k}` (classify the graphs
on the `n + 1` labels by the connected component of the root label `0`, which has `k` further
elements). -/
theorem blockEq_expf_gasSumRooted_rec {V : Type*} (f : V → V → ℝ)
    (hf : ∀ x y, f x y = f y x) (T : Finset V) (o : V) (n : ℕ) :
    blockEq_gasSumRooted f T o n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (blockEq_ursellSumRooted f T o k * blockEq_gasSum f T (n - k)) := by
  calc blockEq_gasSumRooted f T o n
      = blockEq_expf_gas (Sym2.lift ⟨f, hf⟩)
          (fun i : Fin (n + 1) ↦ if i = 0 then {o} else T) :=
        (blockEq_expf_gas_fin_rooted f hf T o n).symm
    _ = ∑ S : Finset (Fin (n + 1)) with (0 : Fin (n + 1)) ∈ S,
          blockEq_expf_urs (Sym2.lift ⟨f, hf⟩)
              (fun i : {i // i ∈ S} ↦ if (i : Fin (n + 1)) = 0 then {o} else T) *
            blockEq_expf_gas (Sym2.lift ⟨f, hf⟩)
              (fun i : {i // i ∉ S} ↦ if (i : Fin (n + 1)) = 0 then {o} else T) :=
        blockEq_expf_gas_root _ _ 0
    _ = ∑ S : Finset (Fin (n + 1)) with (0 : Fin (n + 1)) ∈ S,
          blockEq_ursellSumRooted f T o (S.card - 1) *
            blockEq_gasSum f T (n + 1 - S.card) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have h0 : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
        have hfam : (fun i : {i // i ∉ S} ↦ if (i : Fin (n + 1)) = 0 then {o} else T) =
            fun _ ↦ T := by
          funext i
          have hi : (i : Fin (n + 1)) ≠ 0 := fun h ↦ i.2 (h ▸ h0)
          simp only [hi, ↓reduceIte]
        rw [blockEq_expf_urs_root_set f hf T o h0, hfam, blockEq_expf_gas_compl f hf T S]
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (blockEq_ursellSumRooted f T o (k + 1 - 1) *
            blockEq_gasSum f T (n + 1 - (k + 1))) :=
        blockEq_expf_sum_card_root n
          (fun m ↦ blockEq_ursellSumRooted f T o (m - 1) * blockEq_gasSum f T (n + 1 - m))
    _ = _ := by simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]

/-- **The rooted exponential formula.** For a symmetric pair function `f`, a finite set `T` of
positions and a root position `o`,
`Σ_n W°_n Xⁿ/n! = (Σ_n C°_n Xⁿ/n!) (Σ_n W_n Xⁿ/n!)` as formal power series. -/
theorem blockEq_exp_formula_rooted {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) :
    PowerSeries.mk (fun n ↦ blockEq_gasSumRooted f T o n / n.factorial) =
      PowerSeries.mk (fun n ↦ blockEq_ursellSumRooted f T o n / n.factorial) *
        PowerSeries.mk (fun n ↦ blockEq_gasSum f T n / n.factorial) :=
  blockEq_expf_mul_of_rec _ _ _ (blockEq_expf_gasSumRooted_rec f hf T o)

end

end Ising3D
