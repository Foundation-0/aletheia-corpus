import Ising.Shared.Strips.ConstantTerms.Truth
import Ising.Shared.Strips.PathIdentity.Translate

/-!
# Hard-core hop counts, summed over translations, as row sums of constant terms (stage E2b)

For two `n`-element sets `A`, `A'` of `ℤ²` (`n ≥ 1`) and a number `v` of vertical moves, the
sequence

`h ↦ Σ_{t ∈ ℤ²} hopHardCount h v A (A' + t)`

(hard-core paths with `h` horizontal and `v` vertical moves from `A` to a translate of `A'`) is
the sequence of the row sums of a constant term of a rational element
(`hopCT_seq_hardCount`). Steps:

* `hopCT_seq_freeSum_plane`: the same for the signed free sums
  `Σ_{t ∈ ℤ²} hopFreeSum h v c (e + t)` — the vertical translations lie in a window that depends
  on `v` only (`hopCT_freeSum_eq_zero_of_snd`), the horizontal ones are summed by
  `hopCT_seq_freeSum`;
* the hop identity `hopInv_count` and `hopCanon_translate` write the hard-core count as a signed
  sum over permutations of free sums.
-/

noncomputable section

open Finset

namespace Ising3D

variable {n : ℕ}

section free

variable (K : Type*) [CommRing K]

/-- The free sums to the translates `e + t` vanish outside a box of translations. -/
theorem hopCT_freeSum_translate_support (h v : ℕ) (c e : Fin n → ℤ × ℤ) (i₀ : Fin n) :
    (Function.support fun t : ℤ × ℤ ↦ ((hopFreeSum h v c fun i ↦ e i + t : ℤ) : K)) ⊆
      ↑(Finset.Icc ((c i₀).1 - (e i₀).1 - h) ((c i₀).1 - (e i₀).1 + h) ×ˢ
        Finset.Icc ((c i₀).2 - (e i₀).2 - v) ((c i₀).2 - (e i₀).2 + v)) := by
  intro t ht
  rw [Function.mem_support] at ht
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  by_contra hnot
  apply ht
  by_cases h1 : (c i₀).1 - (e i₀).1 - h ≤ t.1 ∧ t.1 ≤ (c i₀).1 - (e i₀).1 + h
  · have h2 : ¬ ((c i₀).2 - (e i₀).2 - v ≤ t.2 ∧ t.2 ≤ (c i₀).2 - (e i₀).2 + v) :=
      fun h2 ↦ hnot ⟨h1, h2⟩
    rw [hopCT_freeSum_eq_zero_of_snd h v c _ i₀, Int.cast_zero]
    simp only [Prod.snd_add]
    rw [lt_abs]
    omega
  · rw [hopCT_freeSum_eq_zero_of_fst h v c _ i₀, Int.cast_zero]
    simp only [Prod.fst_add]
    rw [lt_abs]
    omega

/-- **Free sums over all translations.** For `n ≥ 1` labels the sequence
`h ↦ Σ_{t ∈ ℤ²} hopFreeSum h v c (e + t)` is a sequence of row sums of a constant term of a
rational element. -/
theorem hopCT_seq_freeSum_plane (hn : 0 < n) (v : ℕ) (c e : Fin n → ℤ × ℤ) :
    hopCT_seq fun h ↦ ∑ᶠ t : ℤ × ℤ, ((hopFreeSum h v c fun i ↦ e i + t : ℤ) : K) := by
  obtain ⟨i₀, -⟩ : ∃ i₀ : Fin n, i₀ = ⟨0, hn⟩ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset ℤ,
      W = Finset.Icc ((c i₀).2 - (e i₀).2 - v) ((c i₀).2 - (e i₀).2 + v) := ⟨_, rfl⟩
  refine hopCT_seq_congr (fun h ↦ ?_) (hopCT_seq_sum W _ fun t₂ _ ↦
    hopCT_seq_freeSum K hn v c fun i ↦ e i + (0, t₂))
  have hsupp := hopCT_freeSum_translate_support K h v c e i₀
  rw [← hW] at hsupp
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hadd : ∀ t₁ : ℤ, (fun i ↦ e i + (0, t₂) + (t₁, 0)) = fun i ↦ e i + (t₁, t₂) := by
    intro t₁
    funext i
    rw [add_assoc]
    congr 1
    exact Prod.ext (zero_add _) (add_zero _)
  simp only [hadd]
  refine finsum_eq_sum_of_support_subset _ fun t₁ ht₁ ↦ ?_
  have := hsupp (a := (t₁, t₂)) ht₁
  exact (Finset.mem_product.mp (Finset.mem_coe.mp this)).1

end free

section hard

variable (K : Type*) [CommRing K]

/-- The hop identity for a translate of the final set, in a ring. -/
theorem hopCT_hardCount_translate_eq (h v : ℕ) (A A' : Finset (ℤ × ℤ)) (hA : A.card = n)
    (hA' : A'.card = n) (t : ℤ × ℤ) :
    ((hopHardCount h v A (A'.image (· + t)) : ℕ) : K) = ∑ π : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : K) *
        ((hopFreeSum h v (hopCanon A hA) fun i ↦ hopCanon A' hA' (π i) + t : ℤ) : K) := by
  have hB : (A'.image (· + t)).card = n := by
    rw [Finset.card_image_of_injective _ (add_left_injective t), hA']
  have h1 := hopInv_count h v A (A'.image (· + t)) hA hB
  rw [hopCanon_translate A' hA' t hB] at h1
  have h2 := congrArg (Int.cast : ℤ → K) h1
  rw [Int.cast_natCast] at h2
  rw [h2, Int.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Int.cast_mul]
  rfl

/-- **Stage E2b for one pair of sets.** For `n`-element sets `A`, `A'` of `ℤ²`, `n ≥ 1`, and a
number `v` of vertical moves, the sequence `h ↦ Σ_{t ∈ ℤ²} hopHardCount h v A (A' + t)` is a
sequence of row sums of a constant term of a rational element. -/
theorem hopCT_seq_hardCount (hn : 0 < n) (v : ℕ) (A A' : Finset (ℤ × ℤ)) (hA : A.card = n)
    (hA' : A'.card = n) :
    hopCT_seq fun h ↦ ∑ᶠ t : ℤ × ℤ, ((hopHardCount h v A (A'.image (· + t)) : ℕ) : K) := by
  obtain ⟨i₀, -⟩ : ∃ i₀ : Fin n, i₀ = ⟨0, hn⟩ := ⟨_, rfl⟩
  refine hopCT_seq_congr (fun h ↦ ?_) (hopCT_seq_sum Finset.univ _
    fun π (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) ↦
      hopCT_seq_smul (((Equiv.Perm.sign π : ℤˣ) : ℤ) : K)
        (hopCT_seq_freeSum_plane K hn v (hopCanon A hA) fun i ↦ hopCanon A' hA' (π i)))
  have hfin : ∀ π : Equiv.Perm (Fin n), Function.HasFiniteSupport fun t : ℤ × ℤ ↦
      ((hopFreeSum h v (hopCanon A hA) fun i ↦ hopCanon A' hA' (π i) + t : ℤ) : K) :=
    fun π ↦ (Finset.finite_toSet _).subset
      (hopCT_freeSum_translate_support K h v (hopCanon A hA)
        (fun i ↦ hopCanon A' hA' (π i)) i₀)
  simp only [hopCT_hardCount_translate_eq K h v A A' hA hA']
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [mul_finsum' _ _ (hfin π)]
  · intro π _
    refine (hfin π).subset fun t ht ↦ ?_
    rw [Function.mem_support] at ht ⊢
    exact fun h0 ↦ ht (by rw [h0, mul_zero])

end hard

end Ising3D
