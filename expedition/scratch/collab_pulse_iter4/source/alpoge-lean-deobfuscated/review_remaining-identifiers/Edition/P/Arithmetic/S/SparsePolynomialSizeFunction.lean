/- Reading edition
Defines a sparse monomial size for polynomials and proves it forms a size function, with
bounds on degree, coefficients, maps, monomials, evaluation, composition and derivatives
in terms of iterated growth.
-/

module
public import P.Arithmetic.S.SizeFunctionIteratedGrowthBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace RingSize2

variable {R S : Type*} [CommRing R] [CommRing S] (ν : RingSize2 R)

def hasSparseRep (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def weightedPolySize (p : R[X]) : ℕ := sInf {N | ν.hasSparseRep N p}

private theorem hasSparseRep_mono {N M : ℕ} {p : R[X]} (h : ν.hasSparseRep N p) (hNM : N ≤ M) :
    ν.hasSparseRep M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem finset_sum_range_eq_list_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem hasSparseRep_of_degree_coeff {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.hasSparseRep (a + c) p := by
  refine ⟨(List.range (a + 1)).map fun k => (k, p.coeff k), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
    calc a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have h₁ := List.mem_range.1 hk
    have h₂ := hc k
    dsimp only
    omega
  · rw [List.map_map, ← finset_sum_range_eq_list_sum]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem exists_hasSparseRep (p : R[X]) : ∃ N, ν.hasSparseRep N p :=
  ⟨_, hasSparseRep_of_degree_coeff ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem list_monomial_sum_neg (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem list_monomial_sum_shift_mul (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem list_monomial_sum_product (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, list_monomial_sum_shift_mul, List.map_cons,
      List.sum_cons, add_mul]

private theorem length_flatMap_product (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem coeff_list_sum_monomials (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem size_list_sum_le (μ : RingSize2 S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.auxStep5 x l.sum
    omega

private theorem map_list_sum_monomials (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem eval2_list_monomial_sum (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem weightedPolySize_le_iff {N : ℕ} {p : R[X]} : ν.weightedPolySize p ≤ N ↔ ν.hasSparseRep N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.exists_hasSparseRep p
    exact hasSparseRep_mono ν (Nat.sInf_mem (s := {N | ν.hasSparseRep N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem weightedPolySize_zero : ν.weightedPolySize 0 = 0 := by
  exact Nat.le_zero.1 (ν.weightedPolySize_le_iff.2 ⟨[], by simp, by simp, by simp⟩)

theorem weightedPolySize_one : ν.weightedPolySize 1 = 0 := by
  exact Nat.le_zero.1 (ν.weightedPolySize_le_iff.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem weightedPolySize_neg_le (p : R[X]) : ν.weightedPolySize (-p) ≤ ν.weightedPolySize p := by
  obtain ⟨l, hl, hs, e⟩ := ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize p))
  refine ν.weightedPolySize_le_iff.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [list_monomial_sum_neg, e]

theorem weighted_poly_size_neg (p : R[X]) : ν.weightedPolySize (-p) = ν.weightedPolySize p := by
  exact le_antisymm (ν.weightedPolySize_neg_le p) (by simpa using ν.weightedPolySize_neg_le (-p))

theorem weighted_poly_size_mul_le (p q : R[X]) : ν.weightedPolySize (p * q) ≤ ν.weightedPolySize p + ν.weightedPolySize q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize q))
  refine ν.weightedPolySize_le_iff.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [length_flatMap_product, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.bounded_mul5 s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [list_monomial_sum_product, ← e₁, ← e₂]

theorem weighted_poly_size_add_le (p q : R[X]) : ν.weightedPolySize (p + q) ≤ max (ν.weightedPolySize p) (ν.weightedPolySize q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    hasSparseRep_mono ν (ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize p))) (le_max_left _ (ν.weightedPolySize q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    hasSparseRep_mono ν (ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize q))) (le_max_right (ν.weightedPolySize p) _)
  refine ν.weightedPolySize_le_iff.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def doubleCoverPoly : RingSize2 R[X] where
  size := ν.weightedPolySize
  size_zero := ν.weightedPolySize_zero
  size_one := ν.weightedPolySize_one
  bounded_add10 := ν.weighted_poly_size_neg
  bounded_mul5 := ν.weighted_poly_size_mul_le
  auxStep5 p q := (ν.weighted_poly_size_add_le p q).trans (by omega)

abbrev bivariatePolySize : RingSize2 R[X][Y] := ν.doubleCoverPoly.doubleCoverPoly

theorem polySize_add_le_max (p q : R[X]) : ν.doubleCoverPoly.size (p + q) ≤ max (ν.doubleCoverPoly.size p) (ν.doubleCoverPoly.size q) + 1 :=
  ν.weighted_poly_size_add_le p q

theorem natDegree_le_polySize (p : R[X]) : p.natDegree ≤ ν.doubleCoverPoly.size p := by
  show p.natDegree ≤ ν.weightedPolySize p
  obtain ⟨l, -, hs, e⟩ := ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize p))
  generalize ν.weightedPolySize p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_list_sum_monomials]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem size_coeff_le_polySize (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.doubleCoverPoly.size p * (ν.doubleCoverPoly.size p + 1) := by
  show _ ≤ 2 ^ ν.weightedPolySize p * (ν.weightedPolySize p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize p))
  generalize ν.weightedPolySize p = N at hl hs ⊢
  subst e
  rw [coeff_list_sum_monomials]
  refine (size_list_sum_le ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem polySize_le_degree_add_coeff {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.doubleCoverPoly.size p ≤ a + c := by
  exact ν.weightedPolySize_le_iff.2 (hasSparseRep_of_degree_coeff ν hp hc)

theorem polySize_monomial_le (k : ℕ) (c : R) : ν.doubleCoverPoly.size (monomial k c) ≤ ν.size c + k := by
  exact ν.weightedPolySize_le_iff.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem polySize_C_le (c : R) : ν.doubleCoverPoly.size (C c) ≤ ν.size c := by
  have := ν.polySize_monomial_le 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem polySize_X_le : ν.doubleCoverPoly.size (X : R[X]) ≤ 1 := by
  have := ν.polySize_monomial_le 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem polySize_map_le (μ : RingSize2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.doubleCoverPoly.size (p.map f) ≤ ν.doubleCoverPoly.size p := by
  show μ.weightedPolySize _ ≤ ν.weightedPolySize p
  obtain ⟨l, hl, hs, e⟩ := ν.weightedPolySize_le_iff.1 (le_refl (ν.weightedPolySize p))
  refine μ.weightedPolySize_le_iff.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, map_list_sum_monomials]

theorem bivariateSize_map_le (μ : RingSize2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.bivariatePolySize.size (p.map (mapRingHom f)) ≤ ν.bivariatePolySize.size p := by
  exact ν.doubleCoverPoly.polySize_map_le μ.doubleCoverPoly (mapRingHom f) (fun r => ν.polySize_map_le μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : Good G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem natDegree_le2 (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.natDegree_le_polySize p).trans hp) le_rfl

theorem size_coeff_le_iterate (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.size_coeff_le_polySize p k).trans ?_
  have h₁ : 2 ^ ν.doubleCoverPoly.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.doubleCoverPoly.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.doubleCoverPoly.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.doubleCoverPoly.size p * (ν.doubleCoverPoly.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.mul_le_next_iterate2 le_rfl le_rfl

theorem polySize_le_of_degree_coeff_bound (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.doubleCoverPoly.size p ≤ G^[i + 1] b := by
  exact (ν.polySize_le_degree_add_coeff hp hc).trans (hG.val_add_le le_rfl le_rfl)

theorem bivariateSize_le_of_bounds (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.bivariatePolySize.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.doubleCoverPoly.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.polySize_le_of_degree_coeff_bound hG (hu' l) fun k => hc k l
  exact (ν.doubleCoverPoly.polySize_le_degree_add_coeff (hG.up hu (Nat.le_succ i)) hc').trans (hG.val_add_le le_rfl le_rfl)

theorem size_monomial_le_iterate (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.doubleCoverPoly.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.polySize_monomial_le n x).trans (hG.val_add_le hx hn)

theorem polySize_C_le_iterate (hx : ν.size x ≤ G^[i] b) : ν.doubleCoverPoly.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.polySize_C_le x).trans hx) le_rfl

theorem polySize_X_le_iterate : ν.doubleCoverPoly.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.add_le_iterate (i + 1) b
  exact ν.polySize_X_le.trans (by omega)

theorem size_derivative_le_iterate (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) : ν.doubleCoverPoly.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.natDegree_le2 hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.size_coeff_le_iterate hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.size_natCast_le (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.bounded_mul5 _ _).trans (hG.val_add_le h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.polySize_le_of_degree_coeff_bound hG hd' hc) (by omega)

private theorem size_eval2_le_iterate (μ : RingSize2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.weightedPolySize_le_iff.1 hp
  have hSizeBound : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.bounded_mul5 (f t.2) (y ^ t.1)
    have h₂ := μ.size_pow_le_mul y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, eval2_list_monomial_sum]
  refine (size_list_sum_le μ _ hSizeBound).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.two_pow_le_growth le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.val_add_le (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.val_prod_le_add le_rfl le_rfl)
  have hB := hG.add_le_iterate 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.val_prod_le_add hL hC

theorem size_eval_le_iterate (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.size_eval2_le_iterate hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem bounded_comp (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) :
    ν.doubleCoverPoly.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.size_eval2_le_iterate hG ν.doubleCoverPoly C ν.polySize_C_le hp hq

theorem bivariateSize_map_C_le (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) : ν.bivariatePolySize.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.polySize_map_le ν.doubleCoverPoly C ν.polySize_C_le p).trans hp) le_rfl

end Level

end RingSize2

end ArithmeticCore.FrobeniusProjectiveFiltration
