import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Int.Basic
namespace AvianSync
section KNN
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K K' : Type*} [LinearOrder K] [LinearOrder K']

/-- Points strictly closer to `i` than `j` is. -/
def closer (d : ι → ι → K) (i j : ι) : Finset ι :=
  Finset.univ.filter fun l => l ≠ i ∧ d i l < d i j

/-- Directed `k`-nearest-neighbour relation of a distance table. -/
def knn (d : ι → ι → K) (k : ℕ) (i j : ι) : Prop := j ≠ i ∧ (closer d i j).card < k

instance (d : ι → ι → K) (k : ℕ) (i j : ι) : Decidable (knn d k i j) := by
  unfold knn; infer_instance

/-- Only the order of distances matters. -/
theorem knn_order_invariant {f : K → K'} (hf : StrictMono f) (d : ι → ι → K) (k : ℕ) :
    knn (fun i j => f (d i j)) k = knn d k := by
  funext i j
  simp only [knn, closer, hf.lt_iff_lt]

theorem knn_similarity_invariant {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} {α : ℝ} (hα : 0 < α) (hf : ∀ x y, dist (f x) (f y) = α * dist x y)
    (X : ι → E) (k : ℕ) :
    knn (fun i j => dist (f (X i)) (f (X j))) k = knn (fun i j => dist (X i) (X j)) k := by
  simp only [hf]
  exact knn_order_invariant (f := fun r : ℝ => α * r)
    (fun a b h => mul_lt_mul_of_pos_left h hα) (fun i j => dist (X i) (X j)) k

theorem knn_homothety_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) (t : E) {α : ℝ} (hα : 0 < α) (X : ι → E) (k : ℕ) :
    knn (fun i j => dist (α • R (X i) + t) (α • R (X j) + t)) k
      = knn (fun i j => dist (X i) (X j)) k := by
  refine knn_similarity_invariant (f := fun x => α • R x + t) hα (fun x y => ?_) X k
  rw [dist_add_right, dist_smul₀, R.dist_map, Real.norm_of_nonneg hα.le]

/-- Graph Laplacian of a weight table. -/
def lap {R : Type*} [AddCommGroup R] (W : ι → ι → R) (i j : ι) : R :=
  if i = j then (∑ l, W i l) - W i i else -W i j

/-- Unweighted adjacency of a decidable relation. -/
def adj (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (i j : ι) : ℝ := if R i j then 1 else 0

theorem knn_laplacian_homothety_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) (t : E) {α : ℝ} (hα : 0 < α) (X : ι → E) (k : ℕ) :
    lap (adj (knn (fun i j => dist (α • R (X i) + t) (α • R (X j) + t)) k))
      = lap (adj (knn (fun i j => dist (X i) (X j)) k)) := by
  have h := knn_homothety_invariant R t hα X k
  funext i j
  simp only [lap, adj, h]

theorem closer_card_lt (d : ι → ι → K) {i j : ι} (h : j ≠ i) :
    (closer d i j).card + 1 < Fintype.card ι := by
  have hs : closer d i j ⊆ (Finset.univ.erase i).erase j := by
    intro l hl
    simp only [closer, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun e => by rw [e] at hl; exact lt_irrefl _ hl.2, hl.1⟩
  have h1 := Finset.card_le_card hs
  have h2 : j ∈ Finset.univ.erase i := by simp [h]
  have h3 := Finset.card_erase_add_one h2
  have h4 := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ] at h4
  omega

/-- In general distance position every out-degree is exactly `k`. -/
theorem knn_out_degree (d : ι → ι → K) (i : ι)
    (hd : ∀ a b, a ≠ i → b ≠ i → d i a = d i b → a = b) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    (Finset.univ.filter fun j => knn d k i j).card = k := by
  set S := Finset.univ.erase i with hS
  have hScard : S.card + 1 = Fintype.card ι := by
    rw [hS, Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  have hlt : ∀ a b, a ≠ i → d i a < d i b → (closer d i a).card < (closer d i b).card := by
    intro a b ha hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [closer, ha, hab], by simp [closer]⟩
    · intro l hl
      simp only [closer, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact ⟨hl.1, hl.2.trans hab⟩
  have hinj : Set.InjOn (fun j => (closer d i j).card) S := by
    intro a ha b hb hab
    simp only [hS, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    simp only at hab
    rcases lt_trichotomy (d i a) (d i b) with h | h | h
    · exact absurd hab (hlt a b ha.2 h).ne
    · exact hd a b ha.2 hb.2 h
    · exact absurd hab (hlt b a hb.2 h).ne'
  have himg : S.image (fun j => (closer d i j).card) = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      have := closer_card_lt d (i := i) (j := j) (by simpa [hS] using hj)
      rw [Finset.mem_range]; omega
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have hset : (Finset.univ.filter fun j => knn d k i j)
      = S.filter fun j => (closer d i j).card < k := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [knn, hS, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [hset, ← Finset.card_image_of_injOn
    (hinj.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1))]
  have : (S.filter fun j => (closer d i j).card < k).image (fun j => (closer d i j).card)
      = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, h⟩, rfl⟩; exact h
    · intro hm
      have : m ∈ S.image (fun j => (closer d i j).card) := by
        rw [himg, Finset.mem_range]; omega
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 this
      exact ⟨j, ⟨hj, hm⟩, rfl⟩
  rw [this, Finset.card_range]

/-- Fixed metric radius. -/
def metricAdj {E : Type*} [Dist E] (X : ι → E) (r : ℝ) (i j : ι) : Prop :=
  i ≠ j ∧ dist (X i) (X j) ≤ r

omit [DecidableEq ι] in
theorem metric_disconnects {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} (hX : Function.Injective X) {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ, 0 < α ∧ ∀ i j, ¬ metricAdj (fun i => α • X i) r i j := by
  set S := ∑ p : ι × ι, r / dist (X p.1) (X p.2) with hS
  have hterm : ∀ p : ι × ι, 0 ≤ r / dist (X p.1) (X p.2) := fun p => by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => hterm p
  refine ⟨1 + S, by linarith, fun i j => ?_⟩
  rintro ⟨hij, hd⟩
  have hdpos : 0 < dist (X i) (X j) := dist_pos.2 (hX.ne hij)
  rw [dist_smul₀, Real.norm_of_nonneg (by linarith)] at hd
  have h1 : r / dist (X i) (X j) ≤ S :=
    Finset.single_le_sum (f := fun p : ι × ι => r / dist (X p.1) (X p.2))
      (fun p _ => hterm p) (Finset.mem_univ (i, j))
  rw [div_le_iff₀ hdpos] at h1
  nlinarith

omit [DecidableEq ι] in
theorem metric_completes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ι → E) {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ, 0 < α ∧ ∀ i j, i ≠ j → metricAdj (fun i => α • X i) r i j := by
  set S := ∑ p : ι × ι, dist (X p.1) (X p.2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => dist_nonneg
  refine ⟨r / (1 + S), by positivity, fun i j hij => ⟨hij, ?_⟩⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have h1 : dist (X i) (X j) ≤ S :=
    Finset.single_le_sum (f := fun p : ι × ι => dist (X p.1) (X p.2))
      (fun p _ => dist_nonneg) (Finset.mem_univ (i, j))
  nlinarith

/-- No edges: the Laplacian vanishes, so every eigenvalue is zero. -/
theorem edgeless_laplacian_zero (R : ι → ι → Prop) [∀ i j, Decidable (R i j)]
    (h : ∀ i j, ¬ R i j) : lap (adj R) = 0 := by
  funext i j; simp [lap, adj, h]

/-- With two points or fewer the relation is always reciprocal. -/
theorem knn_reciprocal_of_card_le_two (h : Fintype.card ι ≤ 2) (d : ι → ι → K) (k : ℕ)
    (i j : ι) : knn d k i j ↔ knn d k j i := by
  have key : ∀ a b : ι, b ≠ a → (closer d a b).card = 0 := fun a b hab => by
    have := closer_card_lt d hab; omega
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [key j i h1.symm]; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [key i j h1.symm]; omega⟩

/-- Union and mutual symmetrisations. -/
def unionRel (R : ι → ι → Prop) (i j : ι) : Prop := R i j ∨ R j i
def mutualRel (R : ι → ι → Prop) (i j : ι) : Prop := R i j ∧ R j i

omit [Fintype ι] [DecidableEq ι] in
theorem unionRel_symm (R : ι → ι → Prop) (i j : ι) : unionRel R i j ↔ unionRel R j i := or_comm
omit [Fintype ι] [DecidableEq ι] in
theorem mutualRel_symm (R : ι → ι → Prop) (i j : ι) : mutualRel R i j ↔ mutualRel R j i :=
  and_comm

omit [Fintype ι] [DecidableEq ι] in
/-- Directed reachability in the union graph is weak connectivity of the original. -/
theorem union_reach_iff_weak (R : ι → ι → Prop) (i j : ι) :
    Relation.ReflTransGen (unionRel R) i j ↔ Relation.EqvGen R i j := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih =>
      rcases hbc with h | h
      · exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ h)
      · exact ih.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
  · intro h
    have hsymm : ∀ a b, Relation.ReflTransGen (unionRel R) a b →
        Relation.ReflTransGen (unionRel R) b a := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih => exact (Relation.ReflTransGen.single ((unionRel_symm R _ _).1 hbc)).trans ih
    induction h with
    | rel a b hab => exact Relation.ReflTransGen.single (Or.inl hab)
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact hsymm _ _ ih
    | trans a b c _ _ h1 h2 => exact h1.trans h2
end KNN

section Witness
/-- Distance table of integer points on a line. -/
def lineDist {n : ℕ} (X : Fin n → ℤ) (i j : Fin n) : ℤ := |X i - X j|

/-- Points 0, 2, 3 with `k = 1`: 0 points to 2, 2 does not point back. -/
theorem knn_not_reciprocal :
    knn (lineDist ![0, 2, 3]) 1 0 1 ∧ ¬ knn (lineDist ![0, 2, 3]) 1 1 0 := by decide

/-- The same witness on the real line. -/
theorem knn_not_reciprocal_real :
    knn (fun i j => dist ((![0, 2, 3] : Fin 3 → ℤ) i : ℝ) ((![0, 2, 3] : Fin 3 → ℤ) j : ℝ)) 1 0 1 ∧
      ¬ knn (fun i j => dist ((![0, 2, 3] : Fin 3 → ℤ) i : ℝ)
        ((![0, 2, 3] : Fin 3 → ℤ) j : ℝ)) 1 1 0 := by
  have h : (fun i j => dist ((![0, 2, 3] : Fin 3 → ℤ) i : ℝ) ((![0, 2, 3] : Fin 3 → ℤ) j : ℝ))
      = fun i j => ((lineDist ![0, 2, 3] i j : ℤ) : ℝ) := by
    funext i j; simp [lineDist, Real.dist_eq]
  rw [h, knn_order_invariant (f := fun z : ℤ => (z : ℝ)) Int.cast_strictMono]
  exact knn_not_reciprocal

/-- Points 0, 1, 3 with `k = 1`: the mutual graph isolates the last point. -/
theorem mutual_can_disconnect :
    (∀ j, ¬ mutualRel (knn (lineDist ![0, 1, 3]) 1) 2 j) ∧
      ∀ i j, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 3]) 1)) i j := by
  constructor
  · unfold mutualRel; decide
  · have e01 : unionRel (knn (lineDist ![0, 1, 3]) 1) 0 1 := by unfold unionRel; decide
    have e21 : unionRel (knn (lineDist ![0, 1, 3]) 1) 2 1 := by unfold unionRel; decide
    have to1 : ∀ i, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 3]) 1)) i 1 := by
      intro i; fin_cases i
      · exact .single e01
      · exact .refl
      · exact .single e21
    have from1 : ∀ i, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 3]) 1)) 1 i := by
      intro i; fin_cases i
      · exact .single ((unionRel_symm _ _ _).1 e01)
      · exact .refl
      · exact .single ((unionRel_symm _ _ _).1 e21)
    exact fun i j => (to1 i).trans (from1 j)

/-- Points 0, 1, 10, 11 with `k = 1`: even the union graph is disconnected. -/
theorem union_can_disconnect :
    ¬ Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 10, 11]) 1)) 0 2 := by
  intro h
  have key : ∀ j, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 10, 11]) 1)) 0 j →
      j = 0 ∨ j = 1 := by
    intro j hj
    induction hj with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      have aux : ∀ b c : Fin 4, unionRel (knn (lineDist ![0, 1, 10, 11]) 1) b c →
          (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) := by unfold unionRel; decide
      exact aux b c hbc ih
  have := key 2 h
  revert this; decide

/-- Row normalisation breaks symmetry even on an undirected path of three. -/
theorem row_normalised_not_symmetric :
    let A : Fin 3 → Fin 3 → ℚ := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
    (∀ i j, A i j = A j i) ∧ A 0 1 / (∑ l, A 0 l) ≠ A 1 0 / (∑ l, A 1 l) := by
  constructor
  · decide
  · simp [Fin.sum_univ_three]
end Witness
end AvianSync
