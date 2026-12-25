import Conjectures.SylverCoinage16.ThreeRounds

/-!
# Consequences for the openings `2 ^ a`, and `16` in particular
-/

namespace SylverCoinage16

/-- After the opening `2 ^ a` with `a ≥ 4` and one even reply `y` (the case `y = 2 ^ a` being the
opening itself), no reply function on large moves can be used for two rounds. -/
theorem no_two_rounds_pow {a y : ℕ} (ha : 4 ≤ a) (hy : 0 < y) (hye : Even y) :
    ¬ ∃ f N, FixedReply f N 2 (AddSubmonoid.closure {2 ^ a, y}) := by
  intro h
  have h16 : 16 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ha)
  have heven : Even (Nat.gcd (2 ^ a) y) := by
    rw [even_iff_two_dvd]
    exact Nat.dvd_gcd (dvd_pow_self 2 (by omega)) (even_iff_two_dvd.1 hye)
  -- a small element of the monoid is a multiple of `y`
  have small : ∀ z, z ∈ AddSubmonoid.closure ({2 ^ a, y} : Set ℕ) → z < 16 → y ∣ z := by
    intro z hz hlt
    obtain ⟨p, q, e⟩ := mem_pair.1 hz
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨q, by rw [e, zero_mul, zero_add, mul_comm]⟩
    · have : 2 ^ a ≤ p * 2 ^ a := Nat.le_mul_of_pos_left _ hp
      omega
  have pos : ∀ (u v z : ℕ), u ≤ v → 0 < z → z ∈ AddSubmonoid.closure ({u, v} : Set ℕ) → u ≤ z := by
    intro u v z huv hz h
    obtain ⟨p, q, e⟩ := mem_pair.1 h
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · omega
      have : v ≤ q * v := Nat.le_mul_of_pos_left _ hq
      omega
    · have : u ≤ p * u := Nat.le_mul_of_pos_left _ hp
      omega
  have yy : y ∈ AddSubmonoid.closure ({2 ^ a, y} : Set ℕ) := AddSubmonoid.subset_closure (by simp)
  rcases (fixedReply_two_iff (by positivity) hy heven).1 h with e | e
  · have d4 := small 4 (e ▸ AddSubmonoid.subset_closure (by simp)) (by omega)
    have d6 := small 6 (e ▸ AddSubmonoid.subset_closure (by simp)) (by omega)
    have d2 : y ∣ 2 := by
      have := Nat.dvd_sub d6 d4
      simpa using this
    have := Nat.le_of_dvd (by omega) d2
    have := pos 4 6 y (by omega) hy (e ▸ yy)
    omega
  · have d8 := small 8 (e ▸ AddSubmonoid.subset_closure (by simp)) (by omega)
    have d12 := small 12 (e ▸ AddSubmonoid.subset_closure (by simp)) (by omega)
    have d4 : y ∣ 4 := by
      have := Nat.dvd_sub d12 d8
      simpa using this
    have := Nat.le_of_dvd (by omega) d4
    have := pos 8 12 y (by omega) hy (e ▸ yy)
    omega

/-- No reply function on large moves can be used for two rounds after the opening `2 ^ a`,
`a ≥ 4`. -/
theorem no_two_rounds_opening {a : ℕ} (ha : 4 ≤ a) :
    ¬ ∃ f N, FixedReply f N 2 (AddSubmonoid.closure {2 ^ a}) := by
  have h := no_two_rounds_pow (a := a) (y := 2 ^ a) ha (by positivity)
    ((Nat.even_pow' (by omega)).2 even_two)
  rwa [Set.pair_eq_singleton] at h

/-- Every safe odd reply to the opening `16` leaves a position from which the player to move
wins, so a winning reply to `16` must be even. -/
theorem sixteen_odd_reply {y : ℕ} (hy : 2 ≤ y) (hodd : Odd y) :
    ¬ IsP (AddSubmonoid.closure {16, y}) := by
  have hco : Nat.Coprime 16 y := by
    have : Nat.Coprime 2 y := Nat.coprime_two_left.2 hodd
    exact this.pow_left 4
  have h3 : y ≠ 1 := by omega
  exact hutchings hco (by omega) hy (by omega) (by omega)

end SylverCoinage16
