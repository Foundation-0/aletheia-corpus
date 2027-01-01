import Ising.Shared.HighField.BlockTrees.Fin

/-!
# The block-tree identity, step B: summing the positions of one term (stage K3)

Position sums for one term of the pointwise expansion `blockEq_bt_nc_expansion`.  Fix a root
label `r`, a set `M ∌ r` of labels and a retraction `a` onto `M` away from the root (`a r = r`,
`a v = v` on `M`, `a i ∈ M` for `i ≠ r`).  The term of `(M, a)` is
`block(M ∪ {r}; x) · Π_{v ∈ M} conn(a⁻¹(v); x)`.

* `blockEq_btsb_blockSum_map`: block sums are invariant under relabelling along an embedding;
  `blockEq_btsb_blockSum_set`: the block sum on a set of `m + 1` labels is the sum over
  `blockRed_blocks (m + 1)`.
* `blockEq_btsb_sum_pi_pin`: Fubini, first the positions of the labels in a set `S`, then all
  positions with those of `S` pinned.
* `blockEq_btsb_sum_pi_fibres`: Fubini along the fibres of a map of label types.
* `blockEq_btsb_pendant_sum`: with the positions of `M ∪ {r}` pinned at `q`, the sum over the
  positions in `T` of the other labels of `Π_{v ∈ M} conn(a⁻¹(v); x)` is the product of the
  rooted connected sums `C°_{|a⁻¹(v)| - 1}` with root positions `q v`.
* `blockEq_btsb_term`: for a host graph with root-independent rooted connected sums and a
  finite set `T` of positions containing a large ball around `o`, the position sum of the term
  of `(M, a)` is `S_{|M|+1} · Π_{v ∈ M} c_{|a⁻¹(v)|}`.  (A nonzero block weight keeps the
  positions of `M` within distance `|M|` of `o`, so that the pendant sums are not truncated.)
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

section Relabel

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Being a block is invariant under relabelling along an embedding. -/
theorem blockEq_btsb_blockOn_map_iff (φ : κ ↪ ι) (S : Finset κ) (E : Finset (Sym2 κ)) :
    blockEq_bt_blockOn (S.map φ) (E.map φ.sym2Map) ↔ blockEq_bt_blockOn S E := by
  have hfil : ∀ v : κ, (E.map φ.sym2Map).filter (fun e ↦ φ v ∉ e) =
      (E.filter fun e ↦ v ∉ e).map φ.sym2Map := by
    intro v
    rw [Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun e _ ↦ ?_
    simp only [Function.comp_apply, Function.Embedding.sym2Map_apply, Sym2.mem_map]
    constructor
    · intro h hv
      exact h ⟨v, hv, rfl⟩
    · rintro h ⟨u, hu, huv⟩
      exact h (φ.injective huv ▸ hu)
  unfold blockEq_bt_blockOn
  rw [blockEq_expf_connOn_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have h' := h (φ v) (Finset.mem_map_of_mem φ hv)
    rwa [← Finset.map_erase, hfil, blockEq_expf_connOn_map_iff] at h'
  · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    rw [← Finset.map_erase, hfil, blockEq_expf_connOn_map_iff]
    exact h v' hv'

/-- Relabelling of the block sum of edge weights along an embedding with image `S'`. -/
theorem blockEq_btsb_blockSum_map (φ : κ ↪ ι) {S : Finset κ} {S' : Finset ι}
    (hS : S.map φ = S') (t : Sym2 ι → ℝ) :
    blockEq_bt_blockSum t S' = blockEq_bt_blockSum (fun e ↦ t (e.map φ)) S := by
  subst hS
  unfold blockEq_bt_blockSum
  symm
  refine Finset.sum_nbij (fun E ↦ E.map φ.sym2Map) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      (blockEq_btsb_blockOn_map_iff φ S E).mpr hE2⟩
    rw [blockEq_expf_pairs_map]
    exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hE1)
  · exact (Finset.map_injective _).injOn
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    rw [Finset.mem_powerset, blockEq_expf_pairs_map, Finset.subset_map_iff] at hE1
    obtain ⟨E', hE', rfl⟩ := hE1
    exact ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE',
      (blockEq_btsb_blockOn_map_iff φ S E').mp hE2⟩, rfl⟩
  · intro E _
    rw [Finset.prod_map]
    rfl

end Relabel

section Positions

variable {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The block sum on a set `S` of `m + 1` labels, for the pair function `f` at the positions
`x`, is the sum over the blocks on `Fin (m + 1)` at the relabelled positions. -/
theorem blockEq_btsb_blockSum_set (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) {S : Finset ι}
    {m : ℕ} (σ : Fin (m + 1) ≃ {i // i ∈ S}) (x : ι → V) :
    blockEq_bt_blockSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) S =
      ∑ H ∈ blockRed_blocks (m + 1), blockEq_gweight f H (fun k ↦ x (σ k)) := by
  have hS : (Finset.univ : Finset (Fin (m + 1))).map
      (σ.toEmbedding.trans (Function.Embedding.subtype _)) = S := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨k, rfl⟩
      exact (σ k).2
    · intro hi
      exact ⟨σ.symm ⟨i, hi⟩, by simp⟩
  rw [blockEq_btsb_blockSum_map _ hS, ← blockEq_bt_blockSum_fin f hf]
  congr 1
  funext e
  rw [Sym2.map_map]
  rfl

/-- Extension of positions given on a set `S` of labels by a default position `d`. -/
def blockEq_btsb_ext (S : Finset ι) (d : V) (y : {i // i ∈ S} → V) (i : ι) : V :=
  if h : i ∈ S then y ⟨i, h⟩ else d

omit [Fintype ι] in
/-- The extension agrees with the given positions on `S`. -/
theorem blockEq_btsb_ext_mem (S : Finset ι) (d : V) (y : {i // i ∈ S} → V) {i : ι}
    (h : i ∈ S) : blockEq_btsb_ext S d y i = y ⟨i, h⟩ := by
  simp only [blockEq_btsb_ext, h, ↓reduceDIte]

/-- **Fubini with pinned positions.** A sum over all positions is the sum over the positions
`y` of the labels in `S` of the sum over all positions agreeing with `y` on `S`. -/
theorem blockEq_btsb_sum_pi_pin (Ts : ι → Finset V) (S : Finset ι) (d : V)
    (Φ : (ι → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset Ts, Φ x =
      ∑ y ∈ Fintype.piFinset (fun i : {i // i ∈ S} ↦ Ts i),
        ∑ x ∈ Fintype.piFinset (fun i ↦ if i ∈ S then {blockEq_btsb_ext S d y i} else Ts i),
          Φ x := by
  have hmaps : ∀ x ∈ Fintype.piFinset Ts,
      (fun i : {i // i ∈ S} ↦ x i) ∈ Fintype.piFinset (fun i : {i // i ∈ S} ↦ Ts i) :=
    fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hx i
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hx, rfl⟩ i
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte, Finset.mem_singleton]
      exact (blockEq_btsb_ext_mem S d (fun i : {i // i ∈ S} ↦ x i) h).symm
    · simp only [h, ↓reduceIte]
      exact hx i
  · intro hx
    have hxS : ∀ i (h : i ∈ S), x i = y ⟨i, h⟩ := by
      intro i h
      have h' := hx i
      simp only [h, ↓reduceIte, Finset.mem_singleton] at h'
      rw [h', blockEq_btsb_ext_mem S d y h]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases h : i ∈ S
      · rw [hxS i h]
        exact Fintype.mem_piFinset.mp hy ⟨i, h⟩
      · have h' := hx i
        simpa only [h, ↓reduceIte] using h'
    · funext i
      exact hxS i i.2

/-- **Fubini along the fibres of a map.** For a map `p : κ → μ` of finite label types, a sum
over all positions of a product over `v : μ` of functions of the positions of the fibre
`p⁻¹(v)` is the product of the sums over the positions of the fibres. -/
theorem blockEq_btsb_sum_pi_fibres {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (p : κ → μ) (Ts : κ → Finset V)
    (F : ∀ v : μ, ({i // p i = v} → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset Ts, ∏ v : μ, F v (fun i ↦ x i) =
      ∏ v : μ, ∑ w ∈ Fintype.piFinset (fun i : {i // p i = v} ↦ Ts i), F v w := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun x v i ↦ x i) (fun w i ↦ w (p i) ⟨i, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Fintype.mem_piFinset.mpr fun v ↦ Fintype.mem_piFinset.mpr fun i ↦
      Fintype.mem_piFinset.mp hx i
  · intro w hw
    exact Fintype.mem_piFinset.mpr fun i ↦
      Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hw (p i)) ⟨i, rfl⟩
  · intro x _
    rfl
  · intro w _
    funext v i
    obtain ⟨i, rfl⟩ := i
    rfl
  · intro x _
    rfl

/-- The connected sum of a finite label type with `k + 1` elements, the root label `ρ` pinned at
`p` and the other positions in `T`, is the rooted connected sum `C°_k`. -/
theorem blockEq_btsb_urs_rooted (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) (T : Finset V)
    (p : V) {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : κ) {k : ℕ}
    (hc : Fintype.card κ = k + 1) :
    blockEq_expf_urs (Sym2.lift ⟨f, hf⟩) (fun i : κ ↦ if i = ρ then {p} else T) =
      blockEq_ursellSumRooted f T p k := by
  obtain ⟨σ, hσ⟩ := blockEq_expf_exists_equiv_root ρ hc
  rw [blockEq_expf_urs_congr _ _ σ, ← blockEq_expf_urs_fin_rooted f hf]
  congr 1
  funext a
  have hiff : σ a = ρ ↔ a = 0 := by
    rw [← hσ, σ.apply_eq_iff_eq]
  simp only [hiff]

/-- **The pendant sums.** Let `a` be a retraction onto `M` away from the root `r`, and let the
positions of the labels of `M ∪ {r}` be pinned at `q` while the other positions range over `T`.
Then the position sum of `Π_{v ∈ M} conn(a⁻¹(v); x)` is the product over `v ∈ M` of the rooted
connected sums with root position `q v` and `|a⁻¹(v)| - 1` further labels in `T`. -/
theorem blockEq_btsb_pendant_sum (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) (T : Finset V)
    {r : ι} {M : Finset ι} (hr : r ∉ M) {a : ι → ι} (har : a r = r)
    (haM : ∀ v ∈ M, a v = v) (ha : ∀ i, i ≠ r → a i ∈ M) (q : ι → V) (Ts : ι → Finset V)
    (h1 : ∀ i ∈ insert r M, Ts i = {q i}) (h2 : ∀ i, i ∉ insert r M → Ts i = T) :
    ∑ x ∈ Fintype.piFinset Ts, ∏ v ∈ M,
        blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x))
          (Finset.univ.filter fun i ↦ a i = v) =
      ∏ v ∈ M, blockEq_ursellSumRooted f T (q v)
        ((Finset.univ.filter fun i ↦ a i = v).card - 1) := by
  let F : ∀ v : ι, ({i // a i = v} → V) → ℝ := fun v w ↦
    if v ∈ M then
      ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset {i // a i = v})).powerset with
        blockEq_expf_connOn Finset.univ E, ∏ e ∈ E, Sym2.lift ⟨f, hf⟩ (e.map w)
    else 1
  have hF : ∀ x : ι → V, ∏ v ∈ M, blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x))
      (Finset.univ.filter fun i ↦ a i = v) = ∏ v : ι, F v (fun i ↦ x i) := by
    intro x
    rw [← Finset.univ_inter M, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ M
    · simp only [F, hv, ↓reduceIte]
      have hS : (Finset.univ : Finset {i // a i = v}).map (Function.Embedding.subtype _) =
          Finset.univ.filter fun i ↦ a i = v := by
        ext i
        simp
      unfold blockEq_bt_connSum
      rw [blockEq_expf_conn_sum_map _ hS]
      refine Finset.sum_congr rfl fun E _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
      rw [Sym2.map_map]
      rfl
    · simp only [F, hv, ↓reduceIte]
  simp only [hF]
  rw [blockEq_btsb_sum_pi_fibres a Ts F, ← Finset.univ_inter M, ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ M
  · simp only [F, hv, ↓reduceIte]
    have hTs : (fun i : {i // a i = v} ↦ Ts i) =
        fun i ↦ if i = ⟨v, haM v hv⟩ then {q v} else T := by
      funext i
      by_cases hi : i = ⟨v, haM v hv⟩
      · subst hi
        simp only [↓reduceIte]
        exact h1 v (Finset.mem_insert_of_mem hv)
      · simp only [hi, ↓reduceIte]
        refine h2 _ fun hmem ↦ hi ?_
        rcases Finset.mem_insert.mp hmem with h | h
        · have h3 : v = r := by rw [← i.2, h, har]
          exact absurd (h3 ▸ hv) hr
        · have h3 := i.2
          rw [haM _ h] at h3
          exact Subtype.ext h3
    have hcard : Fintype.card {i // a i = v} =
        ((Finset.univ.filter fun i ↦ a i = v).card - 1) + 1 := by
      rw [Fintype.card_subtype]
      have hpos : 0 < (Finset.univ.filter fun i ↦ a i = v).card :=
        Finset.card_pos.mpr ⟨v, by simp [haM v hv]⟩
      omega
    rw [← blockEq_btsb_urs_rooted f hf T (q v) (⟨v, haM v hv⟩ : {i // a i = v}) hcard, ← hTs]
    rfl
  · simp only [F, hv, ↓reduceIte]
    have hone : (Fintype.piFinset fun i : {i // a i = v} ↦ Ts i).card = 1 := by
      rw [Fintype.card_piFinset]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : (i : ι) = r := by
        by_contra hne
        exact hv (i.2 ▸ ha i hne)
      rw [h1 i (hi ▸ Finset.mem_insert_self r M), Finset.card_singleton]
    simp [hone]

/-- The rooted connected sum over the positions in `T` is the full rooted connected sum as soon
as `T` contains the ball of radius `k` around the root position. -/
theorem blockEq_btsb_ursellSumRooted_eq (G : SimpleGraph V) (β : ℝ) (p : V) (k : ℕ)
    (T : Finset V) (hT : ∀ v, G.Reachable p v → G.dist p v ≤ k → v ∈ T) :
    blockEq_ursellSumRooted (blockRed_mayerF G β) T p k = blockRed_connSum G p β k := by
  unfold blockEq_ursellSumRooted blockRed_connSum
  exact (blockEq_bt_tsum_eq_sum G β p k (blockRed_connGraphs (k + 1))
    (fun H hH ↦ (Finset.mem_filter.mp hH).2) T hT).symm

/-- **The position sum of one term.** For a host graph with root-independent rooted connected
sums, a finite set `T` of positions containing the ball of radius `2|ι|` around `o`, a root
label `r`, a set `M ∌ r` of labels and a retraction `a` onto `M` away from the root:
`Σ_x block(M ∪ {r}; x) · Π_{v ∈ M} conn(a⁻¹(v); x) = S_{|M|+1} · Π_{v ∈ M} c_{|a⁻¹(v)|}`,
the root label pinned at `o` and the other positions in `T`. -/
theorem blockEq_btsb_term (G : SimpleGraph V) (o : V) (β : ℝ)
    (hroot : ∀ (x : V) (m : ℕ), blockRed_connSum G x β m = blockRed_connSum G o β m)
    (T : Finset V) (hT : ∀ v, G.Reachable o v → G.dist o v ≤ 2 * Fintype.card ι → v ∈ T)
    {r : ι} {M : Finset ι} (hr : r ∉ M) {a : ι → ι} (har : a r = r)
    (haM : ∀ v ∈ M, a v = v) (ha : ∀ i, i ≠ r → a i ∈ M) :
    ∑ x ∈ Fintype.piFinset (fun i : ι ↦ if i = r then ({o} : Finset V) else T),
        blockEq_bt_blockSum (fun e ↦ Sym2.lift
            ⟨blockRed_mayerF G β, blockEq_local_mayerF_comm G β⟩ (e.map x)) (insert r M) *
          ∏ v ∈ M, blockEq_bt_connSum (fun e ↦ Sym2.lift
            ⟨blockRed_mayerF G β, blockEq_local_mayerF_comm G β⟩ (e.map x))
              (Finset.univ.filter fun i ↦ a i = v) =
      blockRed_blockSum G o β M.card *
        ∏ v ∈ M, blockRed_connSum G o β ((Finset.univ.filter fun i ↦ a i = v).card - 1) := by
  have hf : ∀ x y, blockRed_mayerF G β x y = blockRed_mayerF G β y x :=
    blockEq_local_mayerF_comm G β
  have hrS : r ∈ insert r M := Finset.mem_insert_self r M
  have hcS : Fintype.card {i // i ∈ insert r M} = M.card + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hr]
  have hMle : M.card + 1 ≤ Fintype.card ι := by
    rw [← hcS]
    exact Fintype.card_subtype_le _
  obtain ⟨σ, hσ⟩ := blockEq_expf_exists_equiv_root (⟨r, hrS⟩ : {i // i ∈ insert r M}) hcS
  have hterm : ∀ y ∈ Fintype.piFinset
      (fun i : {i // i ∈ insert r M} ↦ if (i : ι) = r then ({o} : Finset V) else T),
      ∑ x ∈ Fintype.piFinset (fun i ↦ if i ∈ insert r M then
          {blockEq_btsb_ext (insert r M) o y i} else if i = r then ({o} : Finset V) else T),
        blockEq_bt_blockSum (fun e ↦ Sym2.lift ⟨blockRed_mayerF G β, hf⟩ (e.map x))
            (insert r M) *
          ∏ v ∈ M, blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨blockRed_mayerF G β, hf⟩ (e.map x))
            (Finset.univ.filter fun i ↦ a i = v) =
      (∑ H ∈ blockRed_blocks (M.card + 1),
          blockEq_gweight (blockRed_mayerF G β) H (fun k ↦ y (σ k))) *
        ∏ v ∈ M, blockRed_connSum G o β ((Finset.univ.filter fun i ↦ a i = v).card - 1) := by
    intro y hy
    have hblock : ∀ x ∈ Fintype.piFinset (fun i ↦ if i ∈ insert r M then
        {blockEq_btsb_ext (insert r M) o y i} else if i = r then ({o} : Finset V) else T),
        blockEq_bt_blockSum (fun e ↦ Sym2.lift ⟨blockRed_mayerF G β, hf⟩ (e.map x))
          (insert r M) = ∑ H ∈ blockRed_blocks (M.card + 1),
            blockEq_gweight (blockRed_mayerF G β) H (fun k ↦ y (σ k)) := by
      intro x hx
      rw [blockEq_btsb_blockSum_set (blockRed_mayerF G β) hf σ x]
      have hxy : (fun k ↦ x (σ k)) = fun k ↦ y (σ k) := by
        funext k
        have h' := Fintype.mem_piFinset.mp hx (σ k)
        simp only [(σ k).2, ↓reduceIte, Finset.mem_singleton] at h'
        rw [h', blockEq_btsb_ext_mem _ o y (σ k).2]
      rw [hxy]
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [hblock x hx], ← Finset.mul_sum,
      blockEq_btsb_pendant_sum (blockRed_mayerF G β) hf T hr har haM ha
        (blockEq_btsb_ext (insert r M) o y) _
        (fun i hi ↦ by simp only [hi, ↓reduceIte])
        (fun i hi ↦ by
          have hir : i ≠ r := fun h ↦ hi (h ▸ hrS)
          simp only [hi, hir, ↓reduceIte])]
    by_cases hB : (∑ H ∈ blockRed_blocks (M.card + 1),
        blockEq_gweight (blockRed_mayerF G β) H (fun k ↦ y (σ k))) = 0
    · rw [hB, zero_mul, zero_mul]
    · congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      obtain ⟨H, hH, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB
      have hHc : H.Connected := (Finset.mem_filter.mp hH).2.1
      have hvS : v ∈ insert r M := Finset.mem_insert_of_mem hv
      have hyr : y ⟨r, hrS⟩ = o := by
        have h' := Fintype.mem_piFinset.mp hy ⟨r, hrS⟩
        simpa using h'
      obtain ⟨hreach, hd, hlt⟩ := blockEq_weight_dist G β hHc hw 0 (σ.symm ⟨v, hvS⟩)
      simp only [hσ, Equiv.apply_symm_apply, hyr] at hreach hd
      rw [blockEq_btsb_ext_mem _ o y hvS, blockEq_btsb_ursellSumRooted_eq G β _ _ T ?_, hroot]
      intro u hu hdu
      refine hT u (hreach.trans hu) ?_
      have h3 := hreach.dist_triangle_left u
      have h4 : (Finset.univ.filter fun i ↦ a i = v).card ≤ Fintype.card ι :=
        Finset.card_le_univ _
      omega
  rw [blockEq_btsb_sum_pi_pin _ (insert r M) o, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  rw [blockEq_expf_sum_pi_congr
    (fun i : {i // i ∈ insert r M} ↦ if (i : ι) = r then ({o} : Finset V) else T) σ
    (fun w ↦ ∑ H ∈ blockRed_blocks (M.card + 1), blockEq_gweight (blockRed_mayerF G β) H w)]
  have hfam : (fun k : Fin (M.card + 1) ↦
      if ((σ k : {i // i ∈ insert r M}) : ι) = r then ({o} : Finset V) else T) =
      fun k ↦ if k = 0 then {o} else T := by
    funext k
    have hiff : ((σ k : {i // i ∈ insert r M}) : ι) = r ↔ k = 0 := by
      rw [← σ.apply_eq_iff_eq (x := k) (y := 0), hσ, Subtype.ext_iff]
    simp only [hiff]
  rw [hfam, blockEq_expf_sum_cons]
  unfold blockRed_blockSum
  exact (blockEq_bt_tsum_eq_sum G β o M.card (blockRed_blocks (M.card + 1))
    (fun H hH ↦ (Finset.mem_filter.mp hH).2.1) T
    (fun v hv hd ↦ hT v hv (by omega))).symm

end Positions

end

end Ising3D
