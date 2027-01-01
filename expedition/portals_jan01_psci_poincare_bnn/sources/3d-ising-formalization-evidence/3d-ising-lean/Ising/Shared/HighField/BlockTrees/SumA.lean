import Ising.Shared.HighField.BlockTrees.Fin
import Ising.Shared.HighField.BlockTrees.Cut

/-!
# The block-tree identity: the recursion for the rooted connected sums (stage K3, step A)

Summing the pointwise expansion `blockEq_bt_conn_expansion` over the positions (the root label
pinned at `o`, the other labels in a large finite ball) and relabelling gives, for a locally
finite host graph, the recursion

`c_{n+2} = Σ_{k ≤ n} (n choose k) N_{k+1} c_{n-k+1}`,

where `c_{j+1} = blockRed_connSum G o β j` and `N_j = blockEq_bt_ncRootSum G o β j` is the rooted
sum over the connected graphs whose root is not a cut vertex (`blockEq_bt_connSum_succ`).
Equivalently `Σ_n c_{n+1} Xⁿ/n! = exp(Σ_n N_n Xⁿ/n!)`.

Proof.  For a symmetric pair function `f`, a finite set `T` of positions and a root position `o`
the truncated sums `C°_m = blockEq_ursellSumRooted f T o m` and
`N°_m = blockEq_btsa_ncSumRooted f T o m` satisfy
`C°_{n+1} = Σ_{k ≤ n} (n choose k) N°_{k+1} C°_{n-k}` (`blockEq_btsa_rec`): on the labels
`Fin (n + 2)` with root `0` and second label `1`, sum `blockEq_bt_conn_expansion` over the
positions; for a set `S ∋ 1`, `0 ∉ S`, the position sum factors into the sums over the positions
of `S ∪ {0}` and of `Sᶜ`, the shared root label being pinned at `o`
(`blockEq_btsa_sum_pi_split`); the factors are relabelled to `Fin (|S| + 1)` and
`Fin (n + 2 - |S|)`, root to root (`blockEq_btsa_ncSum_rooted`, `blockEq_btsa_connSum_rooted`),
and there are `(n choose k)` sets `S` with `k + 1` elements (`blockEq_btsa_sum_card`).  For a
locally finite host graph all the rooted sums involved are the truncated sums for the ball of
radius `n + 1` (`blockEq_bt_tsum_eq_sum`).
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

section Map

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The property "connects `S` and the root is not a cut vertex" is invariant under relabelling
along an embedding. -/
theorem blockEq_btsa_ncOn_map_iff (φ : κ ↪ ι) (r : κ) (S : Finset κ) (E : Finset (Sym2 κ)) :
    blockEq_bt_ncOn (φ r) (S.map φ) (E.map φ.sym2Map) ↔ blockEq_bt_ncOn r S E := by
  have h1 : (S.map φ).erase (φ r) = (S.erase r).map φ := (Finset.map_erase φ S r).symm
  have h2 : (E.map φ.sym2Map).filter (fun e ↦ φ r ∉ e) =
      (E.filter fun e ↦ r ∉ e).map φ.sym2Map := by
    rw [Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b => simp [Sym2.mem_iff]
  unfold blockEq_bt_ncOn
  rw [h1, h2, blockEq_expf_connOn_map_iff, blockEq_expf_connOn_map_iff]

/-- Relabelling of the root-non-cut sum of edge weights along an embedding with image `S'`. -/
theorem blockEq_btsa_ncSum_map (φ : κ ↪ ι) (r : κ) {S : Finset κ} {S' : Finset ι}
    (hS : S.map φ = S') (t : Sym2 ι → ℝ) :
    blockEq_bt_ncSum t (φ r) S' = blockEq_bt_ncSum (fun e ↦ t (e.map φ)) r S := by
  subst hS
  unfold blockEq_bt_ncSum
  symm
  refine Finset.sum_nbij (fun E ↦ E.map φ.sym2Map) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      (blockEq_btsa_ncOn_map_iff φ r S E).mpr hE2⟩
    rw [blockEq_expf_pairs_map]
    exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hE1)
  · exact (Finset.map_injective _).injOn
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    rw [Finset.mem_powerset, blockEq_expf_pairs_map, Finset.subset_map_iff] at hE1
    obtain ⟨E', hE', rfl⟩ := hE1
    exact ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE',
      (blockEq_btsa_ncOn_map_iff φ r S E').mp hE2⟩, rfl⟩
  · intro E _
    rw [Finset.prod_map]
    rfl

/-- Relabelling of the connected sum of edge weights along an embedding with image `S'`. -/
theorem blockEq_btsa_connSum_map (φ : κ ↪ ι) {S : Finset κ} {S' : Finset ι}
    (hS : S.map φ = S') (t : Sym2 ι → ℝ) :
    blockEq_bt_connSum t S' = blockEq_bt_connSum (fun e ↦ t (e.map φ)) S :=
  blockEq_expf_conn_sum_map φ hS t

end Map

section Positions

variable {V : Type*}

/-- Fubini for position sums with a shared pinned label: if the position of the root `r` is
pinned (`Ts r = {o}`), a function of the positions that is a product of a function of the
restriction to `S ∪ {r}` and a function of the restriction to the complement of `S` sums to the
product of the two partial sums. -/
theorem blockEq_btsa_sum_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι] (Ts : ι → Finset V)
    {r : ι} {o : V} (hr : Ts r = {o}) (S : Finset ι)
    (A : ({i : ι // i ∈ insert r S} → V) → ℝ) (B : ({i : ι // i ∉ S} → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset Ts, A (fun i ↦ x i) * B (fun i ↦ x i) =
      (∑ u ∈ Fintype.piFinset (fun i : {i : ι // i ∈ insert r S} ↦ Ts i), A u) *
        ∑ v ∈ Fintype.piFinset (fun i : {i : ι // i ∉ S} ↦ Ts i), B v := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ (fun i ↦ x i, fun i ↦ x i))
    (fun p i ↦ if h : i ∈ S then p.1 ⟨i, Finset.mem_insert_of_mem h⟩ else p.2 ⟨i, h⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ hx i, Fintype.mem_piFinset.mpr fun i ↦ hx i⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at h1 h2 ⊢
    intro i
    by_cases h : i ∈ S
    · simp only [h, ↓reduceDIte]
      exact h1 ⟨i, Finset.mem_insert_of_mem h⟩
    · simp only [h, ↓reduceDIte]
      exact h2 ⟨i, h⟩
  · intro x _
    funext i
    by_cases h : i ∈ S <;> simp [h]
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at h1 h2
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · by_cases h : (i : ι) ∈ S
      · simp [h]
      · have hi : (i : ι) = r := (Finset.mem_insert.mp i.2).resolve_right h
        have e1 : p.1 i = o := by
          have := h1 i
          simpa only [hi, hr, Finset.mem_singleton] using this
        have e2 : p.2 ⟨i, h⟩ = o := by
          have := h2 ⟨i, h⟩
          simpa only [hi, hr, Finset.mem_singleton] using this
        simp only [h, ↓reduceDIte]
        rw [e1, e2]
    · simp [i.2]
  · intro x _
    rfl

/-- Positions on a label type `κ` with `m + 1` elements, the root `r₀` pinned at `o` and the
other labels in `T`: after a relabelling `σ : Fin (m + 1) ≃ κ` sending `0` to the root, they are
the positions `(o, y)`, `y ∈ T^m`. -/
theorem blockEq_btsa_sum_rooted (T : Finset V) (o : V) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (r₀ : κ) {m : ℕ} (hc : Fintype.card κ = m + 1) :
    ∃ σ : Fin (m + 1) ≃ κ, σ 0 = r₀ ∧ ∀ F : (Fin (m + 1) → V) → ℝ,
      ∑ x ∈ Fintype.piFinset (fun i : κ ↦ if i = r₀ then {o} else T), F (fun a ↦ x (σ a)) =
        ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ T), F (Fin.cons o y) := by
  obtain ⟨σ, hσ⟩ := blockEq_expf_exists_equiv_root r₀ hc
  refine ⟨σ, hσ, fun F ↦ ?_⟩
  have hiff : ∀ a, σ a = r₀ ↔ a = 0 := fun a ↦ by rw [← hσ, σ.apply_eq_iff_eq]
  rw [blockEq_expf_sum_pi_congr _ σ F, ← blockEq_expf_sum_cons T o F]
  simp only [hiff]

/-- `N°_m = Σ_{y ∈ T^m} Σ_{H connected on m+1 labels, root not a cut vertex}
Π_{ij ∈ E(H)} f(x_i, x_j)`, `x = (o, y)`: the truncated rooted sum over the connected graphs
whose root is not a cut vertex. -/
def blockEq_btsa_ncSumRooted (f : V → V → ℝ) (T : Finset V) (o : V) (m : ℕ) : ℝ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ T),
    ∑ H ∈ blockEq_bt_ncGraphs m, blockEq_gweight f H (Fin.cons o y : Fin (m + 1) → V)

/-- The root-non-cut sum over the positions of a rooted label type with `m + 1` elements (root
pinned at `o`, the other labels in `T`) is `N°_m`. -/
theorem blockEq_btsa_ncSum_rooted (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) {κ : Type*} [Fintype κ] [DecidableEq κ] (r₀ : κ) {m : ℕ}
    (hc : Fintype.card κ = m + 1) (Ts : κ → Finset V)
    (hTs : ∀ i, Ts i = if i = r₀ then {o} else T) :
    ∑ x ∈ Fintype.piFinset Ts,
        blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) r₀ Finset.univ =
      blockEq_btsa_ncSumRooted f T o m := by
  obtain ⟨σ, hσ, hsum⟩ := blockEq_btsa_sum_rooted T o r₀ hc
  obtain rfl : Ts = fun i ↦ if i = r₀ then {o} else T := funext hTs
  unfold blockEq_btsa_ncSumRooted
  rw [← hsum (fun z ↦ ∑ H ∈ blockEq_bt_ncGraphs m, blockEq_gweight f H z)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) (σ 0) Finset.univ =
      blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ ((e.map σ).map x)) 0 Finset.univ :=
    blockEq_btsa_ncSum_map σ.toEmbedding 0 (Finset.map_univ_equiv σ) _
  rw [hσ] at h1
  rw [h1, ← blockEq_bt_ncSum_fin f hf]
  simp only [Sym2.map_map]
  rfl

/-- The connected sum over the positions of a rooted label type with `m + 1` elements (root
pinned at `o`, the other labels in `T`) is `C°_m`. -/
theorem blockEq_btsa_connSum_rooted (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) {κ : Type*} [Fintype κ] [DecidableEq κ] (r₀ : κ) {m : ℕ}
    (hc : Fintype.card κ = m + 1) (Ts : κ → Finset V)
    (hTs : ∀ i, Ts i = if i = r₀ then {o} else T) :
    ∑ x ∈ Fintype.piFinset Ts,
        blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Finset.univ =
      blockEq_ursellSumRooted f T o m := by
  obtain ⟨σ, -, hsum⟩ := blockEq_btsa_sum_rooted T o r₀ hc
  obtain rfl : Ts = fun i ↦ if i = r₀ then {o} else T := funext hTs
  unfold blockEq_ursellSumRooted
  rw [← hsum (fun z ↦ ∑ H ∈ blockRed_connGraphs (m + 1), blockEq_gweight f H z)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Finset.univ =
      blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ ((e.map σ).map x)) Finset.univ :=
    blockEq_btsa_connSum_map σ.toEmbedding (Finset.map_univ_equiv σ) _
  rw [h1, ← blockEq_bt_connSum_fin f hf]
  simp only [Sym2.map_map]
  rfl

end Positions

/-- A sum over the subsets `S` of `Fin (n+2)` with `1 ∈ S`, `0 ∉ S` of a function of the
cardinality: there are `(n choose k)` such subsets of cardinality `k + 1`. -/
theorem blockEq_btsa_sum_card (n : ℕ) (Φ : ℕ → ℝ) :
    ∑ S : Finset (Fin (n + 2)) with (1 : Fin (n + 2)) ∈ S ∧ (0 : Fin (n + 2)) ∉ S, Φ S.card =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Φ (k + 1) := by
  have h01 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
  have h1 : ∑ S : Finset (Fin (n + 2)) with (1 : Fin (n + 2)) ∈ S ∧ (0 : Fin (n + 2)) ∉ S,
      Φ S.card =
      ∑ A ∈ ((Finset.univ.erase (0 : Fin (n + 2))).erase 1).powerset, Φ (A.card + 1) := by
    refine Finset.sum_nbij' (fun S ↦ S.erase 1) (fun A ↦ insert 1 A) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      have h0 := (Finset.mem_filter.mp hS).2.2
      refine Finset.mem_powerset.mpr (Finset.erase_subset_erase _ fun a ha ↦ ?_)
      exact Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ ha), Finset.mem_univ _⟩
    · intro A hA
      have hA' := Finset.mem_powerset.mp hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, fun h ↦ ?_⟩
      rcases Finset.mem_insert.mp h with h | h
      · exact h01 h.symm
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hA' h))).1 rfl
    · intro S hS
      exact Finset.insert_erase (Finset.mem_filter.mp hS).2.1
    · intro A hA
      exact Finset.erase_insert fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).1 rfl
    · intro S hS
      have h1S := (Finset.mem_filter.mp hS).2.1
      have hpos := Finset.card_pos.mpr ⟨1, h1S⟩
      rw [Finset.card_erase_of_mem h1S, Nat.sub_add_cancel hpos]
  have hcard : ((Finset.univ.erase (0 : Fin (n + 2))).erase 1).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  rw [h1, Finset.sum_powerset_apply_card (fun m ↦ Φ (m + 1)), hcard]
  simp [nsmul_eq_mul]

/-- The fibre over `S` (`r ∉ S`) of the position sum of the pointwise expansion: the sum over
the positions (root `r` pinned at `o`, the other labels in `T`) of `nc(S ∪ {r}) · conn(Sᶜ)` is
`N°_{|S|} · C°_{|ι|-1-|S|}`. -/
theorem blockEq_btsa_fibre {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι} {S : Finset ι}
    (hr : r ∉ S) :
    ∑ x ∈ Fintype.piFinset (fun i : ι ↦ if i = r then {o} else T),
        blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) r (insert r S) *
          blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Sᶜ =
      blockEq_btsa_ncSumRooted f T o S.card *
        blockEq_ursellSumRooted f T o (Fintype.card ι - 1 - S.card) := by
  have hS1 : (Finset.univ : Finset {i : ι // i ∈ insert r S}).map
      (Function.Embedding.subtype _) = insert r S := by
    ext i
    constructor
    · intro h
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp h
      exact j.2
    · intro h
      exact Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩
  have hS2 : (Finset.univ : Finset {i : ι // i ∉ S}).map (Function.Embedding.subtype _) =
      Sᶜ := by
    ext i
    constructor
    · intro h
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_compl.mpr j.2
    · intro h
      exact Finset.mem_map.mpr ⟨⟨i, Finset.mem_compl.mp h⟩, Finset.mem_univ _, rfl⟩
  have hcard : S.card < Fintype.card ι := Finset.card_lt_univ_of_notMem hr
  have hc1 : Fintype.card {i : ι // i ∈ insert r S} = S.card + 1 := by
    rw [Fintype.card_of_subtype (insert r S) (fun _ ↦ Iff.rfl),
      Finset.card_insert_of_notMem hr]
  have hc2 : Fintype.card {i : ι // i ∉ S} = Fintype.card ι - 1 - S.card + 1 := by
    rw [Fintype.card_of_subtype Sᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl]
    omega
  have hN := blockEq_btsa_ncSum_rooted f hf T o
    (⟨r, Finset.mem_insert_self _ _⟩ : {i : ι // i ∈ insert r S}) hc1
    (fun i ↦ if (i : ι) = r then {o} else T)
    (fun i ↦ by by_cases h : (i : ι) = r <;> simp [h, Subtype.ext_iff])
  have hU := blockEq_btsa_connSum_rooted f hf T o (⟨r, hr⟩ : {i : ι // i ∉ S}) hc2
    (fun i ↦ if (i : ι) = r then {o} else T)
    (fun i ↦ by by_cases h : (i : ι) = r <;> simp [h, Subtype.ext_iff])
  have hsplit := blockEq_btsa_sum_pi_split
    (fun i : ι ↦ if i = r then ({o} : Finset V) else T) (r := r) (o := o) (by simp) S
    (fun u ↦ blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map u))
      (⟨r, Finset.mem_insert_self _ _⟩ : {i : ι // i ∈ insert r S}) Finset.univ)
    (fun v ↦ blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map v)) Finset.univ)
  rw [← hN, ← hU]
  refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) hsplit
  have e1 : blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) r (insert r S) =
      blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ ((e.map Subtype.val).map x))
        (⟨r, Finset.mem_insert_self _ _⟩ : {i : ι // i ∈ insert r S}) Finset.univ :=
    blockEq_btsa_ncSum_map (Function.Embedding.subtype _) ⟨r, Finset.mem_insert_self _ _⟩
      hS1 _
  have e2 : blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Sᶜ =
      blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ ((e.map Subtype.val).map x))
        (Finset.univ : Finset {i : ι // i ∉ S}) :=
    blockEq_btsa_connSum_map (Function.Embedding.subtype _) hS2 _
  rw [e1, e2]
  simp only [Sym2.map_map]
  rfl

/-- **The recursion for the truncated rooted sums**: for a symmetric pair function `f`, a
finite set `T` of positions and a root position `o`,
`C°_{n+1} = Σ_{k ≤ n} (n choose k) N°_{k+1} C°_{n-k}` (classify the connected graphs on the
labels `0, …, n+1` by the component of the label `1` in the graph minus the root `0`, which has
`k + 1` elements). -/
theorem blockEq_btsa_rec {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    (T : Finset V) (o : V) (n : ℕ) :
    blockEq_ursellSumRooted f T o (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) *
        (blockEq_btsa_ncSumRooted f T o (k + 1) * blockEq_ursellSumRooted f T o (n - k)) := by
  have h01 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
  calc blockEq_ursellSumRooted f T o (n + 1)
      = ∑ x ∈ Fintype.piFinset (fun i : Fin (n + 2) ↦ if i = 0 then {o} else T),
          blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Finset.univ :=
        (blockEq_btsa_connSum_rooted f hf T o (0 : Fin (n + 2)) (Fintype.card_fin _) _
          (fun _ ↦ rfl)).symm
    _ = ∑ x ∈ Fintype.piFinset (fun i : Fin (n + 2) ↦ if i = 0 then {o} else T),
          ∑ S : Finset (Fin (n + 2)) with (1 : Fin (n + 2)) ∈ S ∧ (0 : Fin (n + 2)) ∉ S,
            blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) 0 (insert 0 S) *
              blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Sᶜ :=
        Finset.sum_congr rfl fun x _ ↦ blockEq_bt_conn_expansion _ h01
    _ = ∑ S : Finset (Fin (n + 2)) with (1 : Fin (n + 2)) ∈ S ∧ (0 : Fin (n + 2)) ∉ S,
          blockEq_btsa_ncSumRooted f T o S.card *
            blockEq_ursellSumRooted f T o (n + 1 - S.card) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have h := blockEq_btsa_fibre f hf T o (Finset.mem_filter.mp hS).2.2
        rwa [Fintype.card_fin, show n + 2 - 1 = n + 1 from rfl] at h
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (blockEq_btsa_ncSumRooted f T o (k + 1) *
            blockEq_ursellSumRooted f T o (n + 1 - (k + 1))) :=
        blockEq_btsa_sum_card n
          (fun m ↦ blockEq_btsa_ncSumRooted f T o m * blockEq_ursellSumRooted f T o (n + 1 - m))
    _ = _ := by simp only [Nat.add_sub_add_right]

/-- **Step A, summed.** `c_{n+2} = Σ_{k ≤ n} (n choose k) N_{k+1} c_{n-k+1}` for a locally finite
host graph (the component of the label `1` in the graph minus the root has `k + 1` labels). -/
theorem blockEq_bt_connSum_succ {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (β : ℝ) (n : ℕ) :
    blockRed_connSum G o β (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (blockEq_bt_ncRootSum G o β (k + 1) * blockRed_connSum G o β (n - k)) := by
  have hT : ∀ m ≤ n + 1, ∀ v, G.Reachable o v → G.dist o v ≤ m →
      v ∈ blockEq_bt_ball G hG o (n + 1) := fun m hm v hr hd ↦
    (blockEq_bt_mem_ball G hG o (n + 1) v).mpr ⟨hr, hd.trans hm⟩
  have hC : ∀ m ≤ n + 1, blockRed_connSum G o β m =
      blockEq_ursellSumRooted (blockRed_mayerF G β) (blockEq_bt_ball G hG o (n + 1)) o m :=
    fun m hm ↦ blockEq_bt_tsum_eq_sum G β o m (blockRed_connGraphs (m + 1))
      (fun H hH ↦ (Finset.mem_filter.mp hH).2) _ (hT m hm)
  have hN : ∀ m ≤ n + 1, blockEq_bt_ncRootSum G o β m =
      blockEq_btsa_ncSumRooted (blockRed_mayerF G β) (blockEq_bt_ball G hG o (n + 1)) o m :=
    fun m hm ↦ blockEq_bt_tsum_eq_sum G β o m (blockEq_bt_ncGraphs m)
      (fun H hH ↦ (Finset.mem_filter.mp hH).2.1) _ (hT m hm)
  rw [hC (n + 1) le_rfl, blockEq_btsa_rec _ (blockEq_local_mayerF_comm G β)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hN (k + 1) (by omega), hC (n - k) (by omega)]

end

end Ising3D
