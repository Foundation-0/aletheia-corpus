import Ising.Shared.Lattice.Determinants.Perm

/-!
# In characteristic two, `det = hafnian²` for symmetric matrices with zero diagonal

For a finite type `n`, a *perfect matching* is a set `m : Finset (Sym2 n)` of non-diagonal
unordered pairs such that every point of `n` lies in exactly one element of `m`
(`evenDetMatchings n`). The *hafnian* of a weight `w : Sym2 n → R` on unordered pairs is
`evenDetHaf w = ∑_m ∏_{e ∈ m} w e`, the sum running over the perfect matchings.

Main statements, over a commutative ring `R` of characteristic two:

* `evenDet_det_eq_haf_sq`: if `w s(i, i) = 0` for all `i`, the matrix `(w s(i, j))_{i, j}` has
  determinant `evenDetHaf w ^ 2`;
* `evenDet_det_symm_eq_haf_sq`: a symmetric matrix `M` with zero diagonal has determinant
  `evenDetHaf w ^ 2`, where `w s(i, j) = M i j`.

Proof: by `evenDet_det_eq_sum_fpf` the determinant is the sum over the fixed-point-free
involutions `σ` of `∏ i, M (σ i) i`. Such a `σ` is the same thing as the perfect matching
`{s(i, σ i)}` (`evenDetPermMatching`), every pair of which is visited twice by the product, so
the weight of `σ` is the square of the weight of its matching; the Frobenius endomorphism turns
the sum of the squares into the square of the sum.
-/

open Finset

namespace Ising3D

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The perfect matchings of a finite type `n`: the sets `m` of non-diagonal unordered pairs
such that every point of `n` lies in exactly one element of `m`. -/
def evenDetMatchings (n : Type*) [Fintype n] [DecidableEq n] : Finset (Finset (Sym2 n)) :=
  univ.filter fun m ↦ (∀ e ∈ m, ¬ e.IsDiag) ∧ ∀ i : n, (m.filter fun e ↦ i ∈ e).card = 1

/-- Membership in `evenDetMatchings n` spelled out: `m` is a perfect matching iff it contains
no diagonal pair and every point lies in exactly one element of `m`. -/
theorem evenDetMatchings_mem_iff {m : Finset (Sym2 n)} :
    m ∈ evenDetMatchings n ↔ (∀ e ∈ m, ¬ e.IsDiag) ∧ ∀ i : n, ∃! e, e ∈ m ∧ i ∈ e := by
  simp only [evenDetMatchings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one,
    Finset.eq_singleton_iff_unique_mem, ExistsUnique, and_imp]

/-- The hafnian of a weight `w` on the unordered pairs of a finite type: the sum over the
perfect matchings `m` of the products `∏_{e ∈ m} w e`. -/
def evenDetHaf (w : Sym2 n → R) : R :=
  ∑ m ∈ evenDetMatchings n, ∏ e ∈ m, w e

/-- The set of unordered pairs `s(i, σ i)` attached to a permutation `σ`; for a
fixed-point-free involution this is the perfect matching whose pairs are the orbits of `σ`. -/
def evenDetPermMatching (σ : Equiv.Perm n) : Finset (Sym2 n) :=
  univ.image fun i ↦ s(i, σ i)

/-- The pairs `s(i, σ i)` of a fixed-point-free involution `σ` form a perfect matching. -/
theorem evenDetPermMatching_mem {σ : Equiv.Perm n} (hσ : σ⁻¹ = σ) (hfix : ∀ i, σ i ≠ i) :
    evenDetPermMatching σ ∈ evenDetMatchings n := by
  simp only [evenDetMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun i ↦ ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact fun h ↦ hfix j h.symm
  · have hset : (evenDetPermMatching σ).filter (fun e ↦ i ∈ e) = {s(i, σ i)} := by
      ext e
      simp only [evenDetPermMatching, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hi⟩
        rcases Sym2.mem_iff.mp hi with h | h
        · rw [h]
        · have h1 : σ i = j := by rw [h, evenDet_perm_apply_apply hσ]
          rw [h1, ← h]
          exact Sym2.eq_swap
      · rintro rfl
        exact ⟨⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
    rw [hset, Finset.card_singleton]

omit [DecidableEq n] in
/-- A fixed-point-free involution is determined by its perfect matching. -/
theorem evenDetPermMatching_inj [DecidableEq n] {σ τ : Equiv.Perm n} (hτ : τ⁻¹ = τ)
    (h : evenDetPermMatching σ = evenDetPermMatching τ) : σ = τ := by
  ext i
  have h1 : s(i, σ i) ∈ evenDetPermMatching τ := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
  rcases Sym2.eq_iff.mp hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [← h3, h2]
  · rw [← h2, ← h3, evenDet_perm_apply_apply hτ]

/-- Every perfect matching is the matching of a fixed-point-free involution, which sends each
point to the other point of the unique pair containing it. -/
theorem evenDetMatchings_exists_perm {m : Finset (Sym2 n)} (hm : m ∈ evenDetMatchings n) :
    ∃ σ : Equiv.Perm n, (σ⁻¹ = σ ∧ ∀ i, σ i ≠ i) ∧ evenDetPermMatching σ = m := by
  simp only [evenDetMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  obtain ⟨hdiag, hone⟩ := hm
  choose f hf using fun i ↦ Finset.card_eq_one.mp (hone i)
  have hfm : ∀ i, f i ∈ m ∧ i ∈ f i := by
    intro i
    have h1 := Finset.mem_singleton_self (f i)
    rw [← hf i, Finset.mem_filter] at h1
    exact h1
  have huniq : ∀ i e, e ∈ m → i ∈ e → e = f i := by
    intro i e he hie
    have h1 : e ∈ m.filter (fun e ↦ i ∈ e) := Finset.mem_filter.mpr ⟨he, hie⟩
    rw [hf i] at h1
    exact Finset.mem_singleton.mp h1
  set g : n → n := fun i ↦ Sym2.Mem.other (hfm i).2 with hg
  have hspec : ∀ i, s(i, g i) = f i := fun i ↦ Sym2.other_spec (hfm i).2
  have hne : ∀ i, g i ≠ i := by
    intro i hc
    apply hdiag (f i) (hfm i).1
    rw [← hspec i, Sym2.mk_isDiag_iff]
    exact hc.symm
  have hgf : ∀ i, f (g i) = f i := by
    intro i
    refine (huniq (g i) (f i) (hfm i).1 ?_).symm
    rw [← hspec i]
    exact Sym2.mem_mk_right _ _
  have hinv : Function.Involutive g := by
    intro i
    have h1 : s(g i, g (g i)) = s(i, g i) := by rw [hspec (g i), hgf i, hspec i]
    rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h3⟩
    · exact absurd h2 (hne i)
    · exact h3
  refine ⟨hinv.toPerm g, ⟨hinv.toPerm_symm, fun i ↦ hne i⟩, ?_⟩
  ext e
  simp only [evenDetPermMatching, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Involutive.coe_toPerm]
  constructor
  · rintro ⟨i, rfl⟩
    rw [hspec i]
    exact (hfm i).1
  · intro he
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨a, ?_⟩
      rw [hspec a]
      exact (huniq a _ he (Sym2.mem_mk_left a b)).symm

/-- The weight `∏ i, w s(σ i, i)` of a fixed-point-free involution `σ` is the square of the
weight of its perfect matching: each pair `s(i, σ i)` is visited by exactly the two points
`i` and `σ i`. -/
theorem evenDetPermMatching_prod_sq {σ : Equiv.Perm n} (hσ : σ⁻¹ = σ) (hfix : ∀ i, σ i ≠ i)
    (w : Sym2 n → R) :
    ∏ i, w s(σ i, i) = (∏ e ∈ evenDetPermMatching σ, w e) ^ 2 := by
  rw [← Finset.prod_pow, evenDetPermMatching]
  symm
  have h0 : ∏ i, w s(σ i, i) = ∏ i, w s(i, σ i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Sym2.eq_swap]
  rw [h0]
  refine Finset.prod_image' (fun i ↦ w s(i, σ i)) fun i _ ↦ ?_
  have hset : (univ.filter fun j ↦ s(j, σ j) = s(i, σ i)) = {i, σ i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨h, by rw [h]⟩
      · exact Or.inr ⟨h, by rw [h, evenDet_perm_apply_apply hσ]⟩
  rw [hset, Finset.prod_pair (fun h ↦ hfix i h.symm), evenDet_perm_apply_apply hσ,
    Sym2.eq_swap (a := σ i), sq]

/-- **Determinant = hafnian squared, characteristic two.** If `w` is a weight on the unordered
pairs of a finite type vanishing on the diagonal, then over a commutative ring of
characteristic two the symmetric matrix `(w s(i, j))_{i, j}` has determinant
`(∑_{m perfect matching} ∏_{e ∈ m} w e) ^ 2`. -/
theorem evenDet_det_eq_haf_sq [CharP R 2] (w : Sym2 n → R) (hw : ∀ i, w s(i, i) = 0) :
    (Matrix.of fun i j ↦ w s(i, j)).det = evenDetHaf w ^ 2 := by
  have hsymm : (Matrix.of fun i j ↦ w s(i, j)).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.of_apply]; rw [Sym2.eq_swap]
  rw [evenDet_det_eq_sum_fpf _ hsymm (fun i ↦ hw i), evenDetHaf, sum_pow_char 2]
  refine Finset.sum_bij (fun σ _ ↦ evenDetPermMatching σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact evenDetPermMatching_mem hσ.1 hσ.2
  · intro σ _ τ hτ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact evenDetPermMatching_inj hτ.1 h
  · intro m hm
    obtain ⟨σ, hσ, rfl⟩ := evenDetMatchings_exists_perm hm
    exact ⟨σ, by simpa using hσ, rfl⟩
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact evenDetPermMatching_prod_sq hσ.1 hσ.2 w

/-- **Determinant = hafnian squared, matrix form.** Over a commutative ring of characteristic
two, the determinant of a symmetric matrix `M` with zero diagonal, indexed by an arbitrary
finite type, is the square of the sum over the perfect matchings `m` of the products of the
entries `M i j` over the pairs `s(i, j) ∈ m`. -/
theorem evenDet_det_symm_eq_haf_sq [CharP R 2] (M : Matrix n n R) (hM : M.IsSymm)
    (h0 : ∀ i, M i i = 0) :
    M.det = evenDetHaf (Sym2.lift ⟨fun i j ↦ M i j, fun i j ↦ hM.apply j i⟩) ^ 2 := by
  rw [← evenDet_det_eq_haf_sq _ (fun i ↦ by simpa using h0 i)]
  congr 1

end Ising3D
