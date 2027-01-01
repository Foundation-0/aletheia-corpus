import Ising.Shared.HighField.BlockTrees.Fin

/-!
# The cavity equations: the lattice gas on a finite set of a general graph (stage K4a, part 1)

For a graph `G` on `V`, a real `β` and a finite set `T ⊆ V`:

* `blockEq_cav_wt G β S = β^{e(S)}` (as a product of the bond factors over the unordered pairs
  of `S`), `e(S)` the number of `G`-edges inside `S`;
* `blockEq_cav_xiF G β c T = Σ_{S ⊆ T} β^{e(S)} (Π_{v ∈ S} c v) X^{|S|}`, the gas polynomial
  with site factors `c`; `blockEq_cav_xi G β T` is the case `c = 1`;
* `blockEq_cav_xiR G β T o = X · Ξ_{T ∖ o}[c_o]`, `c_o v = β` on the neighbours of `o` and `1`
  elsewhere (`blockEq_cav_field`): for `o ∈ T` this is the sum over the subsets containing `o`;
* `blockEq_cav_occ G β T o = X · Σ_n C°_n(T) Xⁿ/n!`, the rooted connected series with positions
  restricted to `T`.

Results: the labelled gas sums of the Mayer bond are the coefficients of the gas polynomials
(`blockEq_cav_mk_gasSum`, `blockEq_cav_mk_gasSumRooted`; a position vector with a repeated
position has weight `0`, an injective one with image `S` has weight `β^{e(S)}`), hence by the
rooted exponential formula `occ(T, o) · Ξ_T = Ξ°_{T,o}` (`blockEq_cav_occ_mul_xi`): the rooted
connected series is the occupation probability of `o` in the gas on `T`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-! ## The Boltzmann weight of a finite set -/

/-- The bond factor of an unordered pair: `β` on the edges of `G`, `1` otherwise. -/
def blockEq_cav_bond {V : Type*} (G : SimpleGraph V) (β : ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ G.edgeSet then β else 1

/-- The Boltzmann weight `β^{e(S)}` of a finite set `S`, `e(S)` the number of edges of `G`
inside `S`, as the product of the bond factors over the unordered pairs of `S`. -/
def blockEq_cav_wt {V : Type*} (G : SimpleGraph V) (β : ℝ) (S : Finset V) : ℝ :=
  ∏ e ∈ S.sym2, blockEq_cav_bond G β e

/-- The site factor induced by an occupied site `o`: `β` on the neighbours of `o`, `1`
elsewhere. -/
def blockEq_cav_field {V : Type*} (G : SimpleGraph V) (β : ℝ) (o v : V) : ℝ :=
  if G.Adj o v then β else 1

/-- The bond factor of the pair `{p, q}`. -/
theorem blockEq_cav_bond_mk {V : Type*} (G : SimpleGraph V) (β : ℝ) (p q : V) :
    blockEq_cav_bond G β s(p, q) = blockEq_cav_field G β p q := by
  simp [blockEq_cav_bond, blockEq_cav_field]

/-- The bond factor of a diagonal pair is `1`. -/
theorem blockEq_cav_field_self {V : Type*} (G : SimpleGraph V) (β : ℝ) (p : V) :
    blockEq_cav_field G β p p = 1 := by
  simp [blockEq_cav_field]

/-- `1 + f(p, p) = 0`: coinciding positions are excluded. -/
theorem blockEq_cav_one_add_mayerF_self {V : Type*} (G : SimpleGraph V) (β : ℝ) (p : V) :
    1 + blockRed_mayerF G β p p = 0 := by
  simp [blockRed_mayerF]

/-- For distinct points, `1 + f(p, q)` is the bond factor. -/
theorem blockEq_cav_one_add_mayerF_of_ne {V : Type*} (G : SimpleGraph V) (β : ℝ) {p q : V}
    (h : p ≠ q) : 1 + blockRed_mayerF G β p q = blockEq_cav_field G β p q := by
  unfold blockRed_mayerF blockEq_cav_field
  by_cases ha : G.Adj p q <;> simp [h, ha]

/-- The weight of the empty set is `1`. -/
theorem blockEq_cav_wt_empty {V : Type*} (G : SimpleGraph V) (β : ℝ) :
    blockEq_cav_wt G β ∅ = 1 := by
  simp [blockEq_cav_wt]

/-- Adding a site `o ∉ S` multiplies the weight by the site factors of `o` over `S`. -/
theorem blockEq_cav_wt_insert {V : Type*} (G : SimpleGraph V) (β : ℝ) {o : V} {S : Finset V}
    (ho : o ∉ S) :
    blockEq_cav_wt G β (insert o S) =
      blockEq_cav_wt G β S * ∏ v ∈ S, blockEq_cav_field G β o v := by
  unfold blockEq_cav_wt
  rw [Finset.sym2_insert, Finset.prod_union, Finset.prod_image, Finset.prod_insert ho,
    blockEq_cav_bond_mk, blockEq_cav_field_self, one_mul, mul_comm]
  · congr 1
  · intro a _ b _ hab
    rcases Sym2.eq_iff.mp hab with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · refine Finset.disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp he
    exact ho (Finset.mk_mem_sym2_iff.mp he').1

/-- The weight is multiplicative over disjoint sets without edges between them. -/
theorem blockEq_cav_wt_union {V : Type*} (G : SimpleGraph V) (β : ℝ) {A B : Finset V}
    (hAB : Disjoint A B) (hE : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    blockEq_cav_wt G β (A ∪ B) = blockEq_cav_wt G β A * blockEq_cav_wt G β B := by
  unfold blockEq_cav_wt
  have hdisj : Disjoint A.sym2 B.sym2 := by
    refine Finset.disjoint_left.mpr fun e ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mk_mem_sym2_iff]
      exact fun h h' ↦ Finset.disjoint_left.mp hAB h.1 h'.1
  rw [← Finset.prod_union hdisj]
  symm
  refine Finset.prod_subset
    (Finset.union_subset (Finset.sym2_mono Finset.subset_union_left)
      (Finset.sym2_mono Finset.subset_union_right)) fun e ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mk_mem_sym2_iff, Finset.mem_union, not_or, not_and]
    rintro ⟨ha, hb⟩ ⟨h1, h2⟩
    rw [blockEq_cav_bond_mk]
    unfold blockEq_cav_field
    refine ite_eq_right fun hadj ↦ ?_
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact absurd hb (h1 ha)
      · exact absurd hadj (hE a ha b hb)
    · rcases hb with hb | hb
      · exact absurd hadj.symm (hE b hb a ha)
      · exact absurd hb (h2 ha)

/-! ## Position vectors and subsets -/

/-- A position vector with a repeated position has gas weight `0`. -/
theorem blockEq_cav_gasProd_eq_zero {V : Type*} (G : SimpleGraph V) (β : ℝ) {n : ℕ}
    {x : Fin n → V} (hx : ¬Function.Injective x) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i < j then 1 + blockRed_mayerF G β (x i) (x j) else 1) = 0 := by
  have hex : ∃ i j, i < j ∧ x i = x j := by
    by_contra hcon
    push Not at hcon
    refine hx fun i j hij ↦ ?_
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hcon i j h)
    · exact h
    · exact absurd hij.symm (hcon j i h)
  obtain ⟨i, j, hij, hxij⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [ite_eq_left hij, hxij, blockEq_cav_one_add_mayerF_self]

/-- An injective position vector with image `S` has gas weight `β^{e(S)}`. -/
theorem blockEq_cav_gasProd_of_injective {V : Type*} (G : SimpleGraph V) (β : ℝ) {n : ℕ}
    {x : Fin n → V} (hx : Function.Injective x) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i < j then 1 + blockRed_mayerF G β (x i) (x j) else 1) =
      blockEq_cav_wt G β (Finset.univ.image x) := by
  rw [← blockEq_expf_pairs_prod_fin _ (blockEq_local_mayerF_comm G β) x]
  unfold blockEq_cav_wt blockEq_expf_pairs
  rw [Finset.sym2_image, Finset.prod_image (Sym2.map.injective hx).injOn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, blockEq_cav_bond_mk]
    by_cases hab : a = b
    · subst hab
      simp [blockEq_cav_field_self]
    · have hne : x a ≠ x b := fun h ↦ hab (hx h)
      simp [hab, blockEq_cav_one_add_mayerF_of_ne G β hne]

/-- A set `S ⊆ T` of `n` points is the image of exactly `n!` injective position vectors. -/
theorem blockEq_cav_card_injective {V : Type*} {n : ℕ} {T S : Finset V} (hST : S ⊆ T)
    (hS : S.card = n) :
    ((Fintype.piFinset fun _ : Fin n ↦ T).filter fun x ↦
      Finset.univ.image x = S ∧ Function.Injective x).card = n.factorial := by
  have hcard : Fintype.card (Fin n ↪ S) = n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hS, Nat.descFactorial_self]
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun e _ ↦ fun k ↦ (e k : V)) ?_ ?_ ?_
  · intro e _
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    have hinj : Function.Injective fun k ↦ (e k : V) :=
      fun a b hab ↦ e.injective (Subtype.ext hab)
    refine ⟨fun k ↦ hST (e k).2, ?_, hinj⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      exact (e k).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hS]
  · intro e₁ _ e₂ _ h
    exact DFunLike.ext _ _ fun k ↦ Subtype.ext (congrFun h k)
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hx
    obtain ⟨-, himg, hinj⟩ := hx
    have hmem : ∀ k, x k ∈ S := fun k ↦ himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ k)
    exact ⟨⟨fun k ↦ ⟨x k, hmem k⟩, fun a b hab ↦ hinj (congrArg Subtype.val hab)⟩,
      Finset.mem_univ _, rfl⟩

/-- Summing a function of the image over the injective position vectors in `Tⁿ` counts every
subset of `T` of cardinality `n` exactly `n!` times. -/
theorem blockEq_cav_sum_injective {V : Type*} (F : Finset V → ℝ) (T : Finset V) (n : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
        (if Function.Injective x then F (Finset.univ.image x) else 0) =
      ∑ S ∈ T.powerset, if S.card = n then (n.factorial : ℝ) * F S else 0 := by
  have hmaps : ∀ x ∈ Fintype.piFinset fun _ : Fin n ↦ T, Finset.univ.image x ∈ T.powerset := by
    intro x hx
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    exact Fintype.mem_piFinset.1 hx k
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  split_ifs with hcard
  · have hterm : ∀ x ∈ (Fintype.piFinset fun _ : Fin n ↦ T).filter
        (fun x ↦ Finset.univ.image x = S),
        (if Function.Injective x then F (Finset.univ.image x) else 0) =
        if Function.Injective x then F S else 0 := by
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, Finset.filter_filter,
      blockEq_cav_card_injective (Finset.mem_powerset.1 hS) hcard, nsmul_eq_mul]
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    refine ite_eq_right fun hinj ↦ absurd ?_ hcard
    rw [← (Finset.mem_filter.1 hx).2, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]

/-- The labelled gas sum of the Mayer bond over positions in `T` counts the subsets of `T`:
`W_n(T) = n! Σ_{S ⊆ T, |S| = n} β^{e(S)}`. -/
theorem blockEq_cav_gasSum_eq {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) (n : ℕ) :
    blockEq_gasSum (blockRed_mayerF G β) T n =
      ∑ S ∈ T.powerset, if S.card = n then (n.factorial : ℝ) * blockEq_cav_wt G β S else 0 := by
  rw [← blockEq_cav_sum_injective]
  unfold blockEq_gasSum
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hinj
  · exact blockEq_cav_gasProd_of_injective G β hinj
  · exact blockEq_cav_gasProd_eq_zero G β hinj

/-- The rooted labelled gas sum counts the subsets of `T` avoiding the root:
`W°_n(T) = n! Σ_{S ⊆ T, |S| = n, o ∉ S} β^{e(S ∪ o)}`. -/
theorem blockEq_cav_gasSumRooted_eq {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V)
    (o : V) (n : ℕ) :
    blockEq_gasSumRooted (blockRed_mayerF G β) T o n =
      ∑ S ∈ T.powerset, if S.card = n then
        (n.factorial : ℝ) * (if o ∈ S then 0 else blockEq_cav_wt G β (insert o S)) else 0 := by
  rw [← blockEq_cav_sum_injective (fun S ↦ if o ∈ S then 0 else blockEq_cav_wt G β (insert o S))]
  unfold blockEq_gasSumRooted
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have himg : Finset.univ.image (Fin.cons o y : Fin (n + 1) → V) =
      insert o (Finset.univ.image y) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ,
      Fin.cons_zero, Fin.cons_succ, eq_comm]
  have hinj : Function.Injective (Fin.cons o y : Fin (n + 1) → V) ↔
      o ∉ Finset.univ.image y ∧ Function.Injective y := by
    rw [Fin.cons_injective_iff]
    simp
  by_cases h : Function.Injective (Fin.cons o y : Fin (n + 1) → V)
  · rw [blockEq_cav_gasProd_of_injective G β h, himg]
    have h' := hinj.mp h
    simp only [h'.2, h'.1, ↓reduceIte]
  · rw [blockEq_cav_gasProd_eq_zero G β h]
    by_cases h2 : Function.Injective y
    · have h3 : o ∈ Finset.univ.image y := by
        by_contra h3
        exact h (hinj.mpr ⟨h3, h2⟩)
      simp only [h2, h3, ↓reduceIte]
    · simp only [h2, ↓reduceIte]

/-! ## The gas polynomials -/

/-- The gas polynomial with site factors `c`:
`Ξ_T[c] = Σ_{S ⊆ T} β^{e(S)} (Π_{v ∈ S} c v) X^{|S|}`. -/
def blockEq_cav_xiF {V : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ) (T : Finset V) : ℝ⟦X⟧ :=
  ∑ S ∈ T.powerset, PowerSeries.C (blockEq_cav_wt G β S * ∏ v ∈ S, c v) * PowerSeries.X ^ S.card

/-- The gas polynomial `Ξ_T = Σ_{S ⊆ T} β^{e(S)} X^{|S|}`. -/
def blockEq_cav_xi {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) : ℝ⟦X⟧ :=
  blockEq_cav_xiF G β (fun _ ↦ 1) T

/-- The rooted gas polynomial `Ξ°_{T,o} = X · Ξ_{T ∖ o}[c_o]`, `c_o` the site factor induced by
`o`; for `o ∈ T` this is `Σ_{S ⊆ T, o ∈ S} β^{e(S)} X^{|S|}`. -/
def blockEq_cav_xiR {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) (o : V) : ℝ⟦X⟧ :=
  PowerSeries.X * blockEq_cav_xiF G β (blockEq_cav_field G β o) (T.erase o)

/-- The rooted connected series with positions restricted to `T`:
`occ(T, o) = X · Σ_n C°_n(T) Xⁿ/n!` (the occupation probability of `o` in the gas on `T`). -/
def blockEq_cav_occ {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) (o : V) : ℝ⟦X⟧ :=
  PowerSeries.X * PowerSeries.mk fun n ↦
    blockEq_ursellSumRooted (blockRed_mayerF G β) T o n / n.factorial

/-- The coefficients of the gas polynomial with site factors. -/
theorem blockEq_cav_coeff_xiF {V : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ)
    (T : Finset V) (n : ℕ) :
    PowerSeries.coeff n (blockEq_cav_xiF G β c T) =
      ∑ S ∈ T.powerset, if S.card = n then blockEq_cav_wt G β S * ∏ v ∈ S, c v else 0 := by
  unfold blockEq_cav_xiF
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : S.card = n
  · subst h
    simp
  · have h' : ¬n = S.card := fun h' ↦ h h'.symm
    simp [h, h']

/-- The gas polynomial depends only on the site factors on `T`. -/
theorem blockEq_cav_xiF_congr {V : Type*} (G : SimpleGraph V) (β : ℝ) {c c' : V → ℝ}
    {T : Finset V} (h : ∀ v ∈ T, c v = c' v) :
    blockEq_cav_xiF G β c T = blockEq_cav_xiF G β c' T := by
  unfold blockEq_cav_xiF
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_congr rfl fun v hv ↦ h v (Finset.mem_powerset.mp hS hv)]

/-- The constant coefficient of a gas polynomial is `1`. -/
theorem blockEq_cav_constantCoeff_xiF {V : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ)
    (T : Finset V) : PowerSeries.constantCoeff (blockEq_cav_xiF G β c T) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, blockEq_cav_coeff_xiF,
    Finset.sum_eq_single ∅]
  · simp [blockEq_cav_wt_empty]
  · intro S _ hS
    exact ite_eq_right fun h ↦ absurd (Finset.card_eq_zero.mp h) hS
  · intro h
    exact absurd (Finset.empty_mem_powerset T) h

/-- A gas polynomial is not zero. -/
theorem blockEq_cav_xiF_ne_zero {V : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ)
    (T : Finset V) : blockEq_cav_xiF G β c T ≠ 0 := by
  intro h
  have := blockEq_cav_constantCoeff_xiF G β c T
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- **Removing a site.** For `o ∉ T`,
`Ξ_{T ∪ o}[c] = Ξ_T[c] + c(o) X Ξ_T[c · c_o]`: the subsets not containing `o`, and those
containing it, in which `o` contributes its site factor, the activity `X`, and the bond factors
to its neighbours. -/
theorem blockEq_cav_xiF_insert {V : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ) {o : V}
    {T : Finset V} (ho : o ∉ T) :
    blockEq_cav_xiF G β c (insert o T) = blockEq_cav_xiF G β c T +
      PowerSeries.C (c o) * PowerSeries.X *
        blockEq_cav_xiF G β (fun v ↦ c v * blockEq_cav_field G β o v) T := by
  unfold blockEq_cav_xiF
  rw [Finset.sum_powerset_insert ho, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hoS : o ∉ S := fun h ↦ ho (Finset.mem_powerset.mp hS h)
  rw [blockEq_cav_wt_insert G β hoS, Finset.prod_insert hoS, Finset.card_insert_of_notMem hoS,
    Finset.prod_mul_distrib, pow_succ]
  simp only [map_mul]
  ring

/-- **Disjoint unions.** The gas polynomial is multiplicative over disjoint sets without edges
between them. -/
theorem blockEq_cav_xiF_union {V : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ)
    {A B : Finset V} (hAB : Disjoint A B) (hE : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    blockEq_cav_xiF G β c (A ∪ B) = blockEq_cav_xiF G β c A * blockEq_cav_xiF G β c B := by
  unfold blockEq_cav_xiF
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun S ↦ (S ∩ A, S ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp h.1)
      (Finset.mem_powerset.mp h.2))
  · intro S _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    have h := Finset.mem_product.mp hp
    have h1 := Finset.mem_powerset.mp h.1
    have h2 := Finset.mem_powerset.mp h.2
    refine Prod.ext ?_ ?_
    · ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hv, hA⟩ ↦ hv.resolve_right fun hv2 ↦ Finset.disjoint_left.mp hAB hA (h2 hv2),
        fun hv ↦ ⟨Or.inl hv, h1 hv⟩⟩
    · ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hv, hB⟩ ↦ hv.resolve_left fun hv1 ↦ Finset.disjoint_left.mp hAB (h1 hv1) hB,
        fun hv ↦ ⟨Or.inr hv, h2 hv⟩⟩
  · intro S hS
    have h := Finset.mem_powerset.mp hS
    change S ∩ A ∪ S ∩ B = S
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr h
  · intro p hp
    have h := Finset.mem_product.mp hp
    have h1 := Finset.mem_powerset.mp h.1
    have h2 := Finset.mem_powerset.mp h.2
    have hd : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left h1
      (Finset.disjoint_of_subset_right h2 hAB)
    rw [blockEq_cav_wt_union G β hd fun x hx y hy ↦ hE x (h1 hx) y (h2 hy),
      Finset.prod_union hd, Finset.card_union_of_disjoint hd, pow_add]
    simp only [map_mul]
    ring

/-- The gas polynomial of a disjoint union of finitely many sets without edges between
different ones is the product of the gas polynomials. -/
theorem blockEq_cav_xiF_biUnion {V ι : Type*} (G : SimpleGraph V) (β : ℝ) (c : V → ℝ)
    (A : ι → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hE : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ¬G.Adj x y) (s : Finset ι) :
    blockEq_cav_xiF G β c (s.biUnion A) = ∏ i ∈ s, blockEq_cav_xiF G β c (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [blockEq_cav_xiF, blockEq_cav_wt_empty]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hi, ← ih]
    refine blockEq_cav_xiF_union G β c ?_ ?_
    · rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ hd i j fun h ↦ hi (h ▸ hj)
    · intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
      exact hE i j (fun h ↦ hi (h ▸ hj)) x hx y hyj

/-! ## Gas sums and gas polynomials -/

/-- **Step (a), unrooted.** The exponential generating series of the labelled gas sums of the
Mayer bond over `T` is the gas polynomial `Ξ_T`. -/
theorem blockEq_cav_mk_gasSum {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) :
    PowerSeries.mk (fun n ↦ blockEq_gasSum (blockRed_mayerF G β) T n / n.factorial) =
      blockEq_cav_xi G β T := by
  ext n
  rw [PowerSeries.coeff_mk, blockEq_cav_xi, blockEq_cav_coeff_xiF, blockEq_cav_gasSum_eq,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · simp [mul_div_cancel_left₀ _ hfac]
  · simp

/-- **Step (a), rooted.** `X` times the exponential generating series of the rooted labelled gas
sums of the Mayer bond over `T` is the rooted gas polynomial `Ξ°_{T,o}`. -/
theorem blockEq_cav_mk_gasSumRooted {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V)
    (o : V) :
    PowerSeries.X * PowerSeries.mk
        (fun n ↦ blockEq_gasSumRooted (blockRed_mayerF G β) T o n / n.factorial) =
      blockEq_cav_xiR G β T o := by
  unfold blockEq_cav_xiR
  congr 1
  ext n
  rw [PowerSeries.coeff_mk, blockEq_cav_coeff_xiF, blockEq_cav_gasSumRooted_eq, Finset.sum_div]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  symm
  refine (Finset.sum_congr rfl fun S hS ↦ ?_).trans
    (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.erase_subset o T)) ?_)
  · have hoS : o ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
    split_ifs with h
    · rw [mul_div_cancel_left₀ _ hfac, blockEq_cav_wt_insert G β hoS]
    · simp
  · intro S hS hS'
    have hoS : o ∈ S := by
      by_contra hoS
      refine hS' (Finset.mem_powerset.mpr fun v hv ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · rintro rfl
        exact hoS hv
      · exact Finset.mem_powerset.mp hS hv
    simp [hoS]

/-- **The occupation probability.** `occ(T, o) · Ξ_T = Ξ°_{T,o}`: by the rooted exponential
formula, the rooted connected series over `T` is the ratio of the rooted and the full gas
polynomial. -/
theorem blockEq_cav_occ_mul_xi {V : Type*} (G : SimpleGraph V) (β : ℝ) (T : Finset V) (o : V) :
    blockEq_cav_occ G β T o * blockEq_cav_xi G β T = blockEq_cav_xiR G β T o := by
  rw [← blockEq_cav_mk_gasSumRooted, ← blockEq_cav_mk_gasSum,
    blockEq_exp_formula_rooted _ (blockEq_local_mayerF_comm G β) T o, blockEq_cav_occ, mul_assoc]

end

end Ising3D
