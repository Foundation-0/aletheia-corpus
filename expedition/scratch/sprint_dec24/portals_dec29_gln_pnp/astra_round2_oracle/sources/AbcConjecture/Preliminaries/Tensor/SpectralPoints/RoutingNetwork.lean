module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Degeneration
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.WalshHadamard
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.Statements

@[expose] public section

namespace SpectralPoints
open Finset

variable {k : ℕ}
lemma orth (x y : Bits k) : ∑ t, WalshHadamardMatrix ℝ k x t * WalshHadamardMatrix ℝ k y t = ind (x = y) * 2 ^ k := by
  rw [← walshHadamard_orthogonality two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [walshHadamard_comm t]; field_simp
lemma walshHadamard_zero_left (x : Bits k) : WalshHadamardMatrix ℝ k 0 x = 1 := by simp [WalshHadamardMatrix]
lemma four (f : Bits k → ℝ) : ∃ c : Bits k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * WalshHadamardMatrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * WalshHadamardMatrix ℝ k ξ v, by simp [walshHadamard_zero_left, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, walshHadamard_comm _ u]
  rw [← sum_ind' u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [walshHadamard_comm _ v, orth]; field_simp
lemma conv (c : Bits k → ℝ) (g : Bits k) :
    ∑ u, (∑ ξ, c ξ * WalshHadamardMatrix ℝ k ξ u) * (∑ ξ, c ξ * WalshHadamardMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * WalshHadamardMatrix ℝ k ξ g := by
  simp only [sum_mul_sum, walshHadamard_add_right]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => ind (ξ = η) * (2 ^ k * (c ξ * c η * WalshHadamardMatrix ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← orth, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_ind, sq]

lemma gens (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → Bits k, ∀ ξ ≠ 0,
    2 * ∑ p, WalshHadamardMatrix ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ Bits a × Bits a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : Bits a → Bits a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => WalshHadamardMatrix ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => ind (w u = 0) * 2 ^ a) fun u _ => by
      rw [← orth]
      refine sum_congr rfl fun v _ => ?_
      simp only [walshHadamard_zero_left, mul_one]
      simp only [WalshHadamardMatrix, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [ind_neg (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [ind_neg h0, ind_eq]; split_ifs <;> simp

end SpectralPoints
