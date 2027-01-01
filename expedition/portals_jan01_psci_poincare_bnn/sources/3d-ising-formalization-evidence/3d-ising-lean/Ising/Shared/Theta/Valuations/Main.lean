import Ising.Shared.Theta.Valuations.Tower
import Ising.Shared.Theta.Valuations.Hasse

/-!
# Stage C3, part 4: the induction along the tower

Lemma 6.2 of the article on the cubic Ising model in the coordinate `y`, by induction on the level
`n` of `L_N = artTower_Ly n` (`N = 2ⁿ`). The statement `artTowerC3_Level n η` collects:

* `V_n = -deg N_{L_N/F₂(y)}` is ultrametric on `L_N`, takes every integer value, and has residue
  field `F₂` (a single, totally ramified place above `y = ∞`);
* `L_N` is closed under Hasse derivatives and satisfies the local Hasse bound with
  `κ = 2η - N` and `0 ≤ η ≤ 2N² + N` (Lemma 6.1 with `η = δ + 1 - e`);
* a reduced Artin–Schreier generator `W = w_n + c` (`c ∈ L_N`) of `L_{2N}/L_N` with odd value
  `V_n(W² + W) ∈ [-4N², 0)`.

Level `0` is `F₂(y)` with `W = w_0 + y²`, `W² + W = y³ + y` (`artTowerC3_level_zero`). The step
(`artTowerC3_level_succ`) uses `ArtTowerC3Val.lean` and `ArtTowerC3Hasse.lean` for the first two
items, `η' = 2η + m ≤ 2(2N² + N) + 4N² = 2(2N)² + 2N`; for the third, the representative
`R = b^{2N} ρ` of the class of `A_{n+1}` has value `-4(2N)²`, Artin–Schreier reduction makes its
value odd or nonnegative, and the nonnegative case is impossible (`artTowerC3_level_succ`, the
`w_n`-coordinate argument): the `W`-coordinate of any representative of the class of `A_{n+1}`
is `≡ E_n² ≡ A_n ≡ W² + W` modulo `℘(L_N)` (`artTowerC3_E_wp`), whereas a representative of
nonnegative value has a `W`-coordinate of positive value, and `W² + W` plus such an element would
be a value of `℘` that is odd and negative.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- `R^{2^k} = R + ℘(Σ_{i<k} R^{2^i})` in characteristic two. -/
theorem artTowerC3_pow_two_pow (R : Ω) (k : ℕ) : R ^ (2 ^ k) =
    R + ((∑ i ∈ Finset.range k, R ^ (2 ^ i)) ^ 2 + ∑ i ∈ Finset.range k, R ^ (2 ^ i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, artTowerC3_wp_add, pow_succ, pow_mul]
    linear_combination ih + (-(R ^ 2 ^ k)) * artTowerC3_two

/-- The induction statement at level `n` (`N = 2ⁿ`) with offset `η`. -/
def artTowerC3_Level (n : ℕ) (η : ℤ) : Prop :=
  artTowerC3_Ultra (artTower_Ly n) ∧
  (∀ k : ℤ, ∃ c ∈ artTower_Ly n, c ≠ 0 ∧ artTowerC3_V (artTower_Ly n) c = k) ∧
  (∀ u ∈ artTower_Ly n, u ≠ 0 → artTowerC3_V (artTower_Ly n) u = 0 →
    u + 1 = 0 ∨ 0 < artTowerC3_V (artTower_Ly n) (u + 1)) ∧
  artTowerC3_HC (artTower_Ly n) ∧ 0 ≤ η ∧ η ≤ 2 * 4 ^ n + 2 ^ n ∧
  (∀ f ∈ artTower_Ly n, f ≠ 0 → artTowerC3_HB (artTower_Ly n) (2 * η - 2 ^ n) η f) ∧
  ∃ c ∈ artTower_Ly n,
    Odd (artTowerC3_V (artTower_Ly n) ((artTowerC3_w n + c) ^ 2 + (artTowerC3_w n + c))) ∧
    artTowerC3_V (artTower_Ly n) ((artTowerC3_w n + c) ^ 2 + (artTowerC3_w n + c)) < 0 ∧
    -(4 * 4 ^ n) ≤ artTowerC3_V (artTower_Ly n) ((artTowerC3_w n + c) ^ 2 + (artTowerC3_w n + c))

/-- `deg (y³ + y) = 3`. -/
theorem artTowerC3_intDegree_cubic : (RatFunc.X ^ 3 + RatFunc.X : 𝔽).intDegree = 3 := by
  have e : (RatFunc.X ^ 3 + RatFunc.X : 𝔽) =
      algebraMap (Polynomial (ZMod 2)) 𝔽 (Polynomial.X ^ 3 + Polynomial.X) := by
    simp [RatFunc.algebraMap_X]
  rw [e, RatFunc.intDegree_polynomial]
  have : (Polynomial.X ^ 3 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 3 := by
    compute_degree!
  rw [this]
  norm_num

/-- **Level `0`**: `F₂(y)`, with `η = 0` and the generator `W = w_0 + y²`, `W² + W = y³ + y`. -/
theorem artTowerC3_level_zero : artTowerC3_Level 0 0 := by
  have hK : Module.finrank 𝔽 (artTower_Ly 0) = 1 := by rw [(artIndep_S_basis 0).1]; norm_num
  refine ⟨artTowerC3_base_ultra hK, artTowerC3_base_values hK, artTowerC3_base_residue hK,
    artTowerC3_base_HC hK, le_rfl, by norm_num, ?_, ?_⟩
  · have e : (2 * 0 - 2 ^ 0 : ℤ) = -1 := by norm_num
    rw [e]
    exact artTowerC3_HB_base hK
  · set Y : Ω := algebraMap 𝔽 Ω RatFunc.X with hY
    refine ⟨Y ^ 2, pow_mem (IntermediateField.algebraMap_mem _ _) 2, ?_⟩
    have e : (artTowerC3_w 0 + Y ^ 2) ^ 2 + (artTowerC3_w 0 + Y ^ 2) =
        algebraMap 𝔽 Ω (RatFunc.X ^ 3 + RatFunc.X) := by
      rw [artTowerC3_wp_add, artTowerC3_w_sq, artTowerC3_A_zero, artTowerC3_b]
      simp only [map_add, map_mul, map_pow, map_one, ← hY]
      linear_combination (2 * Y ^ 2 + Y ^ 3 + Y ^ 4) * artTowerC3_two
    rw [e, artTowerC3_base_V hK, artTowerC3_intDegree_cubic]
    exact ⟨⟨-2, by norm_num⟩, by norm_num, by norm_num⟩

/-- **The induction step.** -/
theorem artTowerC3_level_succ (n : ℕ) {η : ℤ} (hL : artTowerC3_Level n η) :
    ∃ η', artTowerC3_Level (n + 1) η' := by
  obtain ⟨hU, hval, hres, hC, hη0, hη1, hHB, c, hc, hodd, hneg, hlow⟩ := hL
  obtain ⟨W, hWdef⟩ : ∃ W, W = artTowerC3_w n + c := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = W ^ 2 + W := ⟨_, rfl⟩
  rw [← hWdef, ← hadef] at hodd hneg hlow
  have hKK' := artTowerC3_Ly_mono n
  have hW : W ∈ artTower_Ly (n + 1) := hWdef ▸ add_mem (artTowerC3_w_mem n) (hKK' hc)
  have hWK : W ∉ artTower_Ly n := by
    intro h
    apply artTowerC3_w_not_mem n
    have := sub_mem h hc
    rwa [hWdef, add_sub_cancel_right] at this
  have hrep : ∀ x ∈ artTower_Ly (n + 1),
      ∃ α ∈ artTower_Ly n, ∃ β ∈ artTower_Ly n, x = α + β * W := by
    intro x hx
    obtain ⟨α, hα, β, hβ, rfl⟩ := artTowerC3_repr n hx
    refine ⟨α + β * c, add_mem hα (mul_mem hβ hc), β, hβ, ?_⟩
    rw [hWdef]
    linear_combination (-(β * c)) * artTowerC3_two
  have haA : a = artTowerC3_A n + (c ^ 2 + c) := by
    rw [hadef, hWdef, artTowerC3_wp_add, artTowerC3_w_sq]
  have ha : a ∈ artTower_Ly n := haA ▸ add_mem (artTowerC3_A_mem n) (add_mem (pow_mem hc 2) hc)
  have hWa : W ^ 2 + W = a := hadef.symm
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [artTowerC3_V_zero] at hneg; exact lt_irrefl _ hneg
  -- the valuation and Hasse data at level `n + 1`
  have hU' := artTowerC3_step_ultra hKK' hW hWK hrep ha hWa hU hodd hneg
  have hval' := artTowerC3_step_values hKK' hW hWK hrep ha hWa hU hodd hneg hval
  have hres' := artTowerC3_step_residue hKK' hW hWK hrep ha hWa hU hodd hneg hres
  have hC' := artTowerC3_HC_step hKK' hW hrep ha hWa hC
  have hHB' := artTowerC3_HB_step hKK' hW hWK hrep ha hWa hU hodd hneg hC hη0 hHB
  have hle := fun {α β : Ω} (hα : α ∈ artTower_Ly n) (hβ : β ∈ artTower_Ly n)
    (h0 : α + β * W ≠ 0) ↦ artTowerC3_step_le hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ h0
  set Va := artTowerC3_V (artTower_Ly n) a with hVa
  refine ⟨2 * η - Va, hU', hval', hres', hC', by omega, ?_, ?_, ?_⟩
  · have h4 : (4 : ℤ) ^ (n + 1) = 4 * 4 ^ n := by ring
    have h2 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h4, h2]
    omega
  · intro f hf hf0
    have e : (2 * (2 * η - Va) - 2 ^ (n + 1) : ℤ) = 2 * (2 * η - 2 ^ n) - 2 * Va := by ring
    rw [e]
    exact hHB' f hf hf0
  -- the reduced generator at level `n + 1`
  set R := artTowerC3_b ^ (2 ^ (n + 1)) * artTowerC3_rho n with hRdef
  have hρm := artTowerC3_rho_mem n
  have hbm := artTowerC3_b_mem (artTower_Ly (n + 1))
  have hR : R ∈ artTower_Ly (n + 1) := mul_mem (pow_mem hbm _) hρm
  have hAR : artTowerC3_A (n + 1) = R ^ (2 ^ (n + 1)) := artTowerC3_A_eq_R n
  have hw0 : artTowerC3_w n ≠ 0 := fun h ↦ artTowerC3_w_not_mem n (h ▸ zero_mem _)
  have hwm := artTowerC3_w_mem n
  have hwV : artTowerC3_V (artTower_Ly (n + 1)) (artTowerC3_w n) < 0 := by
    have e : artTowerC3_w n = c + 1 * W := by
      rw [hWdef]; linear_combination (-c) * artTowerC3_two
    have hne : c + 1 * W ≠ 0 := by
      rw [← e]; exact hw0
    have := (hle hc (one_mem _) hne).2 one_ne_zero
    rw [artTowerC3_V_one] at this
    rw [e]
    omega
  have hρ0 : artTowerC3_rho n ≠ 0 := by
    intro h
    have h1 := artTowerC3_rho_pow n
    rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at h1
    have h2 : artTowerC3_w n = 1 := by
      have h3 : 1 / artTowerC3_w n = 1 := artTowerC3_eq_of_add_eq_zero h1.symm
      rw [one_div, inv_eq_one] at h3
      exact h3
    rw [h2, artTowerC3_V_one] at hwV
    exact lt_irrefl _ hwV
  have hρV : artTowerC3_V (artTower_Ly (n + 1)) (artTowerC3_rho n) = 0 := by
    have hinv : 0 < artTowerC3_V (artTower_Ly (n + 1)) (1 / artTowerC3_w n) := by
      rw [one_div, artTowerC3_V_inv hwm hw0]; omega
    have hs := artTowerC3_strict hU' (one_mem (artTower_Ly (n + 1)))
      (div_mem (one_mem (artTower_Ly (n + 1))) hwm) one_ne_zero
      (one_div_ne_zero hw0) (by rw [artTowerC3_V_one]; exact hinv)
    have h1 := artTowerC3_V_pow hρm hρ0 (2 ^ n)
    rw [artTowerC3_rho_pow, hs.2, artTowerC3_V_one] at h1
    have h2 : (0 : ℤ) < 2 ^ n := by positivity
    rcases mul_eq_zero.mp h1.symm with h | h
    · push_cast at h; omega
    · exact h
  have hb0 := artTowerC3_b_ne_zero
  have hR0 : R ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) hρ0
  have hRV : -(4 * 4 ^ (n + 1)) ≤ artTowerC3_V (artTower_Ly (n + 1)) R := by
    rw [hRdef, artTowerC3_V_mul (pow_mem hbm _) hρm (pow_ne_zero _ hb0) hρ0,
      artTowerC3_V_pow hbm hb0, hρV, artTowerC3_V_b, (artIndep_S_basis (n + 1)).1]
    have : (4 : ℤ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by rw [← mul_pow]; norm_num
    push_cast
    rw [this]
    nlinarith
  obtain ⟨c', hc', hred⟩ := artTowerC3_reduce hU' hres' hval' hR hR0
  set S := ∑ i ∈ Finset.range (n + 1), R ^ (2 ^ i) with hSdef
  have hS : S ∈ artTower_Ly (n + 1) := sum_mem fun i _ ↦ pow_mem hR _
  refine ⟨c' + S, add_mem hc' hS, ?_⟩
  have key : (artTowerC3_w (n + 1) + (c' + S)) ^ 2 + (artTowerC3_w (n + 1) + (c' + S)) =
      R + (c' ^ 2 + c') := by
    rw [artTowerC3_wp_add, artTowerC3_w_sq, hAR, artTowerC3_pow_two_pow R (n + 1),
      artTowerC3_wp_add]
    linear_combination (S ^ 2 + S) * artTowerC3_two
  rw [key]
  -- the unramified case is impossible
  have hnot : ¬(R + (c' ^ 2 + c') = 0 ∨
      0 ≤ artTowerC3_V (artTower_Ly (n + 1)) (R + (c' ^ 2 + c'))) := by
    intro hbad
    set a' := R + (c' ^ 2 + c') with ha'def
    set γ := c' + S
    have hγ : γ ∈ artTower_Ly (n + 1) := add_mem hc' hS
    have ha'γ : a' = artTowerC3_A (n + 1) + (γ ^ 2 + γ) := by
      rw [← key, artTowerC3_wp_add, artTowerC3_w_sq]
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hγe⟩ := hrep γ hγ
    obtain ⟨E, hEdef⟩ : ∃ E, E = artTower_PhiL (artTowerC3_E n) := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P, P = artTower_PhiL (artTowerC3_P n) := ⟨_, rfl⟩
    have hE : E ∈ artTower_Ly n := hEdef ▸ artTowerC3_PhiL_mem_Ly n (artTowerC3_E_mem n)
    have hP : P ∈ artTower_Ly n := hPdef ▸ artTowerC3_PhiL_mem_Ly n (artTowerC3_P_mem n)
    have hAy : artTowerC3_A (n + 1) = P + E ^ 2 * artTowerC3_w n := by
      rw [hEdef, hPdef]; exact artTowerC3_Ay_succ n
    obtain ⟨a₁, ha₁def⟩ : ∃ x, x = P + E ^ 2 * c + (γ₁ ^ 2 + γ₁) + γ₂ ^ 2 * a := ⟨_, rfl⟩
    obtain ⟨a₂, ha₂def⟩ : ∃ x, x = E ^ 2 + (γ₂ ^ 2 + γ₂) := ⟨_, rfl⟩
    have ha₁ : a₁ ∈ artTower_Ly n := ha₁def ▸ add_mem (add_mem (add_mem hP
      (mul_mem (pow_mem hE 2) hc)) (add_mem (pow_mem hγ₁ 2) hγ₁)) (mul_mem (pow_mem hγ₂ 2) ha)
    have ha₂ : a₂ ∈ artTower_Ly n := ha₂def ▸ add_mem (pow_mem hE 2) (add_mem (pow_mem hγ₂ 2) hγ₂)
    have hcoord : a' = a₁ + a₂ * W := by
      rw [ha'γ, hAy, hγe, ha₁def, ha₂def]
      linear_combination γ₂ ^ 2 * hWa + (-E ^ 2) * hWdef +
        (γ₁ * γ₂ * W - E ^ 2 * c - γ₂ ^ 2 * W) * artTowerC3_two
    -- the `W`-coordinate has positive value
    have hpos : a₂ = 0 ∨ 0 < artTowerC3_V (artTower_Ly n) a₂ := by
      by_cases h20 : a₂ = 0
      · exact Or.inl h20
      refine Or.inr ?_
      rcases hbad with h0 | hge
      · exfalso
        apply hWK
        have hW' : W = -a₁ / a₂ := by
          field_simp
          linear_combination -(h0.symm.trans hcoord)
        rw [hW']
        exact div_mem (neg_mem ha₁) ha₂
      · by_cases h0 : a' = 0
        · exfalso
          apply hWK
          have hW' : W = -a₁ / a₂ := by
            field_simp
            linear_combination -(h0.symm.trans hcoord)
          rw [hW']
          exact div_mem (neg_mem ha₁) ha₂
        have := (hle ha₁ ha₂ (hcoord ▸ h0)).2 h20
        rw [← hcoord] at this
        omega
    -- `a₂ + a ∈ ℘(L_N)`
    obtain ⟨g₀, hg₀, hg₀e⟩ := artTowerC3_Ey_wp n
    rw [← hEdef] at hg₀e
    have hg : E + g₀ + γ₂ + c ∈ artTower_Ly n := add_mem (add_mem (add_mem hE hg₀) hγ₂) hc
    have hwp : (E + g₀ + γ₂ + c) ^ 2 + (E + g₀ + γ₂ + c) = a + a₂ := by
      rw [artTowerC3_wp_add, artTowerC3_wp_add, artTowerC3_wp_add, ← hg₀e, haA, ha₂def]
      linear_combination E * artTowerC3_two
    have hwpv := artTowerC3_wp_val hU hg
    rw [hwp] at hwpv
    obtain ⟨t, ht⟩ := hodd
    rcases hpos with h20 | h2pos
    · rw [h20, add_zero] at hwpv
      rcases hwpv ha0 with ⟨s, hs⟩ | hs
      · omega
      · omega
    · have h20 : a₂ ≠ 0 := fun h ↦ by rw [h, artTowerC3_V_zero] at h2pos; exact lt_irrefl _ h2pos
      have hs := artTowerC3_strict hU ha ha₂ ha0 h20 (by omega)
      rw [hs.2] at hwpv
      rcases hwpv hs.1 with ⟨s, hs'⟩ | hs'
      · omega
      · omega
  rcases hred with h0 | ⟨hge, hcases⟩
  · exact absurd (Or.inl h0) hnot
  rcases hcases with hnn | hoddV
  · exact absurd (Or.inr hnn) hnot
  refine ⟨hoddV, ?_, by omega⟩
  by_contra hcon
  push Not at hcon
  exact hnot (Or.inr hcon)

/-- **Every level satisfies the induction statement.** -/
theorem artTowerC3_level (n : ℕ) : ∃ η, artTowerC3_Level n η := by
  induction n with
  | zero => exact ⟨0, artTowerC3_level_zero⟩
  | succ n ih =>
    obtain ⟨η, hη⟩ := ih
    exact artTowerC3_level_succ n hη

end Ising3D
