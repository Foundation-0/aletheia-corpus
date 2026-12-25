import Conjectures.TriangularDnQuadruples.Pell
import Mathlib.Data.Finset.Card

/-!
# From a quadruple to the Pell system

`quadruple n s` is the statement of the conjecture's `quadruple`.  `pellSolution_of_quadruple`
turns a quadruple `{n, 2n, c, d}` with `n = (p² - 1)/8`, `p ≡ 3, 5 (mod 8)` prime, into a solution
of the Pell system (1) of the written proof.
-/

namespace TriangularDnQuadruples

/-- A Triangular `D(n)`-quadruple: four distinct positive integers such that `ab + n` is a
triangular number for every two of them. -/
def quadruple (n : ℕ) (s : Finset ℕ) : Prop :=
  s.card = 4 ∧ (∀ a ∈ s, 0 < a) ∧
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ r : ℕ, 2 * (a * b + n) = r * (r + 1)

/-- A solution of the Pell system (1) of the written proof. -/
def PellSolution (p n c' d' Z' l j : ℕ) : Prop :=
  1 ≤ l ∧ l < j ∧
    8 * n * c' + 1 = Sp l ^ 2 ∧ 16 * n * c' + 1 = Tp l ^ 2 ∧
    8 * n * d' + 1 = Sp j ^ 2 ∧ 16 * n * d' + 1 = Tp j ^ 2 ∧
    8 * p ^ 2 * c' * d' + 1 = Z' ^ 2

theorem p_mod_eight (k p : ℕ) (hk : 0 < k) (odd : Odd k) (h : p = 4 * k - 1 ∨ p = 4 * k + 1) :
    p % 8 = 3 ∨ p % 8 = 5 := by
  obtain ⟨t, rfl⟩ := odd
  omega

theorem eight_mul_add_one (p : ℕ) (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    8 * ((p ^ 2 - 1) / 8) + 1 = p ^ 2 := by
  have : p ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]; rcases hp8 with h | h <;> rw [h]
  have : 1 ≤ p ^ 2 := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at hp8
    · exact Nat.one_le_pow _ _ h0
  omega

theorem sq_of_triangular (a b n p : ℕ) (hn : 8 * n + 1 = p ^ 2) (r : ℕ)
    (h : 2 * (a * b + n) = r * (r + 1)) : 8 * a * b + p ^ 2 = (2 * r + 1) ^ 2 := by
  nlinarith

/-- A quadruple `{n, 2n, c, d}` gives a solution of the Pell system. -/
theorem pellSolution_of_quadruple (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (s : Finset ℕ) (hn1 : (p ^ 2 - 1) / 8 ∈ s) (hn2 : 2 * ((p ^ 2 - 1) / 8) ∈ s)
    (hq : quadruple ((p ^ 2 - 1) / 8) s) :
    ∃ c' d' Z' l j : ℕ, PellSolution p ((p ^ 2 - 1) / 8) c' d' Z' l j := by
  set n := (p ^ 2 - 1) / 8
  have hn : 8 * n + 1 = p ^ 2 := eight_mul_add_one p hp8
  obtain ⟨hcard, hpos, htri⟩ := hq
  have hn0 : 0 < n := hpos n hn1
  have hne : n ≠ 2 * n := by omega
  -- the two other elements
  have hcard2 : ((s.erase (2 * n)).erase n).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hn1⟩),
      Finset.card_erase_of_mem hn2, hcard]
  obtain ⟨c₀, d₀, hcd₀, hs⟩ := Finset.card_eq_two.mp hcard2
  have mem : ∀ x, x ∈ ({c₀, d₀} : Finset ℕ) → x ∈ s ∧ x ≠ n ∧ x ≠ 2 * n := by
    intro x hx
    rw [← hs] at hx
    simp only [Finset.mem_erase] at hx
    exact ⟨hx.2.2, hx.1, hx.2.1⟩
  -- order them
  obtain ⟨c, d, hcd, hc, hd⟩ : ∃ c d, c < d ∧ (c ∈ s ∧ c ≠ n ∧ c ≠ 2 * n) ∧
      (d ∈ s ∧ d ≠ n ∧ d ≠ 2 * n) := by
    rcases lt_or_gt_of_ne hcd₀ with h | h
    · exact ⟨c₀, d₀, h, mem c₀ (by simp), mem d₀ (by simp)⟩
    · exact ⟨d₀, c₀, h, mem d₀ (by simp), mem c₀ (by simp)⟩
  have tri : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ R : ℕ, 8 * a * b + p ^ 2 = R ^ 2 := by
    intro a ha b hb hab
    obtain ⟨r, hr⟩ := htri a ha b hb hab
    exact ⟨2 * r + 1, sq_of_triangular a b n p hn r hr⟩
  obtain ⟨S, hS⟩ := tri n hn1 c hc.1 (Ne.symm hc.2.1)
  obtain ⟨T, hT⟩ := tri (2 * n) hn2 c hc.1 (Ne.symm hc.2.2)
  obtain ⟨X, hX⟩ := tri n hn1 d hd.1 (Ne.symm hd.2.1)
  obtain ⟨Y, hY⟩ := tri (2 * n) hn2 d hd.1 (Ne.symm hd.2.2)
  obtain ⟨Z, hZ⟩ := tri c hc.1 d hd.1 hcd.ne
  obtain ⟨c', d', Z', l, j, -, -, hl, hlj, h1, h2, h3, h4, h5⟩ :=
    reduction p n c d S T X Y Z hp hp8 hn (hpos c hc.1) hcd hS (by rw [← hT]; ring) hX
      (by rw [← hY]; ring) hZ
  exact ⟨c', d', Z', l, j, hl, hlj, h1, h2, h3, h4, h5⟩

end TriangularDnQuadruples
