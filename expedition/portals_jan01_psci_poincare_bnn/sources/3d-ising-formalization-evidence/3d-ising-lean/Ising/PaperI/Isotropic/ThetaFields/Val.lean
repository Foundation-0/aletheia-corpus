import Ising.PaperI.Isotropic.ThetaFields.Deg

/-!
# The theta tower over `𝔽₂(x)`: the place at infinity

`lem:diff` and Appendix D.2 of the combined manuscript in the coordinate `x`: for
`K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`) the norm valuation `V = -deg N_{K_d/F₂(x)}` is
ultrametric with value group `ℤ` and residue field `F₂`, and `V(x) = -d`: the place `x = ∞` has a
unique, totally ramified place above it (`combR_thetaX_infty`).

The proof is the induction of `ArtTowerC3Main.lean` (written there for the tower in `y`) along the
Artin–Schreier steps `K_{2d} = K_d(w_n)`, `w_n² + w_n = A_n`, with the library's generic step
lemmas (`artTowerC3_step_ultra`, `artTowerC3_step_values`, `artTowerC3_step_residue`): at level `0`
the generator `w_0` has `w_0² + w_0 = x` of odd value `-1`; at level `n + 1` the parameter
`A_{n+1}` is reduced modulo `℘(K_{2d})` (`artTowerC3_reduce`) to a representative of odd or
nonnegative value, and a nonnegative value is excluded by the `w_n`-coordinate argument:
`A_{n+1} = P_n + E_n² w_n` with `E_n + A_n ∈ ℘(K_d)` (`combR_thetaX_A_succ_coeff`,
`combR_thetaX_E_wp`, with `E_n = x^{2·4ⁿ}/A_n`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The Artin–Schreier parameters -/

/-- `x ≠ 0` in `F₂((x))`. -/
theorem combR_thetaX_X_ne_zero : algebraMap 𝔽 Ω RatFunc.X ≠ 0 := by
  rw [← combI2_x_eq_aux]
  exact combI2_x_ne_zero

/-- `A_n ≠ 0`. -/
theorem combR_thetaX_A_ne_zero (n : ℕ) : combR_thetaX_A n ≠ 0 := fun h ↦
  combR_thetaX_A_not_wp n 0 (zero_mem _) (by rw [h]; ring)

/-- `w_n ≠ 0`. -/
theorem combR_thetaX_w_ne_zero (n : ℕ) : combR_thetaX_w n ≠ 0 := fun h ↦
  combR_thetaX_A_ne_zero n (by rw [← combR_thetaX_w_sq, h]; ring)

/-- `w_n + 1 ≠ 0`. -/
theorem combR_thetaX_w_add_one_ne_zero (n : ℕ) : combR_thetaX_w n + 1 ≠ 0 := fun h ↦
  combR_thetaX_A_ne_zero n (by
    have h1 : combR_thetaX_w n = 1 := (artTowerC3_eq_of_add_eq_zero h).symm
    rw [← combR_thetaX_w_sq, h1]
    linear_combination artTowerC3_two)

/-- `A_{n+1} = x^{4^{n+1}} ((w_n + 1)/w_n)²`. -/
theorem combR_thetaX_A_succ_eq (n : ℕ) : combR_thetaX_A (n + 1) =
    algebraMap 𝔽 Ω RatFunc.X ^ (4 ^ (n + 1)) *
      ((combR_thetaX_w n + 1) / combR_thetaX_w n) ^ 2 := by
  have h1 := combR_thetaX_seq_ne n
  have h2 := combR_thetaX_seq_ne (n + 1)
  rw [combR_thetaX_A, combR_thetaX_w_eq]
  congr 2
  field_simp

/-- `E_n = x^{2·4ⁿ}/A_n`. -/
noncomputable def combR_thetaX_E (n : ℕ) : Ω :=
  algebraMap 𝔽 Ω RatFunc.X ^ (2 * 4 ^ n) / combR_thetaX_A n

/-- **`E_{n+1} + A_{n+1} = E_n²`**. -/
theorem combR_thetaX_E_sq (n : ℕ) :
    combR_thetaX_E (n + 1) + combR_thetaX_A (n + 1) = combR_thetaX_E n ^ 2 := by
  have hw := combR_thetaX_w_ne_zero n
  have hw1 := combR_thetaX_w_add_one_ne_zero n
  have hB := combR_thetaX_X_ne_zero
  have hA := combR_thetaX_w_sq n
  rw [combR_thetaX_E, combR_thetaX_E, combR_thetaX_A_succ_eq, ← hA]
  set B := algebraMap 𝔽 Ω RatFunc.X
  set w := combR_thetaX_w n
  have e1 : B ^ (2 * 4 ^ (n + 1)) = (B ^ (4 ^ n)) ^ 8 := by rw [← pow_mul]; ring_nf
  have e2 : B ^ (4 ^ (n + 1)) = (B ^ (4 ^ n)) ^ 4 := by rw [← pow_mul]; ring_nf
  have e3 : B ^ (2 * 4 ^ n) = (B ^ (4 ^ n)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [e1, e2, e3]
  have hC : B ^ (4 ^ n) ≠ 0 := pow_ne_zero _ hB
  set C := B ^ (4 ^ n)
  have hww : w ^ 2 + w ≠ 0 := by
    rw [show w ^ 2 + w = w * (w + 1) by ring]
    exact mul_ne_zero hw hw1
  field_simp
  linear_combination (w ^ 4 + 2 * w ^ 3 + 3 * w ^ 2 + 2 * w) * artTowerC3_two

/-- `E_n ∈ K_d`. -/
theorem combR_thetaX_E_mem (n : ℕ) : combR_thetaX_E n ∈ thetaTowerField combI2_q0 n :=
  div_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (combR_thetaX_A_mem n)

/-- **The cyclicity input**: `E_n + A_n = g² + g` for some `g ∈ K_d`. -/
theorem combR_thetaX_E_wp (n : ℕ) :
    ∃ g ∈ thetaTowerField combI2_q0 n, combR_thetaX_E n + combR_thetaX_A n = g ^ 2 + g := by
  induction n with
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    have hA0 : combR_thetaX_A 0 = algebraMap 𝔽 Ω RatFunc.X := by
      rw [combR_thetaX_A, combR_thetaX_seq_one, show artTowerC4I_seq combI2_q0 1 0 = 0 from rfl]
      simp
    rw [combR_thetaX_E, hA0]
    have hB := combR_thetaX_X_ne_zero
    field_simp
    linear_combination (algebraMap 𝔽 Ω RatFunc.X) ^ 2 * artTowerC3_two
  | succ n ih =>
    obtain ⟨g, hg, hge⟩ := ih
    have hmono := thetaTower_mono combI2_q0 (Nat.le_succ n)
    refine ⟨combR_thetaX_E n + g + combR_thetaX_w n, add_mem (add_mem
      (hmono (combR_thetaX_E_mem n)) (hmono hg)) (combR_thetaX_w_mem n), ?_⟩
    rw [combR_thetaX_E_sq, artTowerC3_wp_add, artTowerC3_wp_add, ← hge, combR_thetaX_w_sq]
    linear_combination (-(combR_thetaX_E n) - combR_thetaX_A n) * artTowerC3_two

/-- The `K_d`-coordinate `P_n = x^{4^{n+1}} (1 + (A_n + 1)/A_n²)` of `A_{n+1}`. -/
noncomputable def combR_thetaX_P (n : ℕ) : Ω :=
  algebraMap 𝔽 Ω RatFunc.X ^ (4 ^ (n + 1)) *
    (1 + (combR_thetaX_A n + 1) / combR_thetaX_A n ^ 2)

/-- `P_n ∈ K_d`. -/
theorem combR_thetaX_P_mem (n : ℕ) : combR_thetaX_P n ∈ thetaTowerField combI2_q0 n :=
  mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (add_mem (one_mem _)
    (div_mem (add_mem (combR_thetaX_A_mem n) (one_mem _)) (pow_mem (combR_thetaX_A_mem n) 2)))

/-- **The `w_n`-coordinate of `A_{n+1}` is `E_n²`**: `A_{n+1} = P_n + E_n² w_n`. -/
theorem combR_thetaX_A_succ_coeff (n : ℕ) :
    combR_thetaX_A (n + 1) = combR_thetaX_P n + combR_thetaX_E n ^ 2 * combR_thetaX_w n := by
  have hw := combR_thetaX_w_ne_zero n
  have hw1 := combR_thetaX_w_add_one_ne_zero n
  have hA := combR_thetaX_w_sq n
  rw [combR_thetaX_A_succ_eq, combR_thetaX_P, combR_thetaX_E, ← hA]
  set B := algebraMap 𝔽 Ω RatFunc.X
  set w := combR_thetaX_w n
  have e2 : B ^ (4 ^ (n + 1)) = (B ^ (4 ^ n)) ^ 4 := by rw [← pow_mul]; ring_nf
  have e3 : B ^ (2 * 4 ^ n) = (B ^ (4 ^ n)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [e2, e3]
  set C := B ^ (4 ^ n)
  have hww : w ^ 2 + w ≠ 0 := by
    rw [show w ^ 2 + w = w * (w + 1) by ring]
    exact mul_ne_zero hw hw1
  field_simp
  linear_combination (C ^ 4 * w * (w + 1) ^ 2) * artTowerC3_two

/-! ## The induction along the tower -/

/-- The induction statement at level `n`: `V = -deg N_{K_d/F₂(x)}` is ultrametric, takes every
integer value, has residue field `F₂`, and the step `K_{2d}/K_d` has a reduced Artin–Schreier
generator `W = w_n + c` with odd negative `V(W² + W)`. -/
def combR_thetaX_Level (n : ℕ) : Prop :=
  artTowerC3_Ultra (thetaTowerField combI2_q0 n) ∧
  (∀ k : ℤ, ∃ c ∈ thetaTowerField combI2_q0 n, c ≠ 0 ∧
    artTowerC3_V (thetaTowerField combI2_q0 n) c = k) ∧
  (∀ u ∈ thetaTowerField combI2_q0 n, u ≠ 0 → artTowerC3_V (thetaTowerField combI2_q0 n) u = 0 →
    u + 1 = 0 ∨ 0 < artTowerC3_V (thetaTowerField combI2_q0 n) (u + 1)) ∧
  ∃ c ∈ thetaTowerField combI2_q0 n,
    Odd (artTowerC3_V (thetaTowerField combI2_q0 n)
      ((combR_thetaX_w n + c) ^ 2 + (combR_thetaX_w n + c))) ∧
    artTowerC3_V (thetaTowerField combI2_q0 n)
      ((combR_thetaX_w n + c) ^ 2 + (combR_thetaX_w n + c)) < 0

/-- **Level `0`**: `F₂(x)`, with the generator `w_0`, `w_0² + w_0 = x`. -/
theorem combR_thetaX_level_zero : combR_thetaX_Level 0 := by
  have hK : Module.finrank 𝔽 (thetaTowerField combI2_q0 0) = 1 := by
    rw [combR_thetaX_finrank]
    rfl
  refine ⟨artTowerC3_base_ultra hK, artTowerC3_base_values hK, artTowerC3_base_residue hK, 0,
    zero_mem _, ?_⟩
  have hA0 : combR_thetaX_A 0 = algebraMap 𝔽 Ω RatFunc.X := by
    rw [combR_thetaX_A, combR_thetaX_seq_one, show artTowerC4I_seq combI2_q0 1 0 = 0 from rfl]
    simp
  rw [add_zero, combR_thetaX_w_sq, hA0, artTowerC3_base_V hK, RatFunc.intDegree_X]
  exact ⟨⟨-1, by norm_num⟩, by norm_num⟩

/-- **The induction step.** -/
theorem combR_thetaX_level_succ (n : ℕ) (hL : combR_thetaX_Level n) :
    combR_thetaX_Level (n + 1) := by
  obtain ⟨hU, hval, hres, c, hc, hodd, hneg⟩ := hL
  obtain ⟨W, hWdef⟩ : ∃ W, W = combR_thetaX_w n + c := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = W ^ 2 + W := ⟨_, rfl⟩
  rw [← hWdef, ← hadef] at hodd hneg
  have hKK' := thetaTower_mono combI2_q0 (Nat.le_succ n)
  have hW : W ∈ thetaTowerField combI2_q0 (n + 1) :=
    hWdef ▸ add_mem (combR_thetaX_w_mem n) (hKK' hc)
  have hWK : W ∉ thetaTowerField combI2_q0 n := by
    intro h
    apply combR_thetaX_w_not_mem n
    have := sub_mem h hc
    rwa [hWdef, add_sub_cancel_right] at this
  have hrep : ∀ x ∈ thetaTowerField combI2_q0 (n + 1),
      ∃ α ∈ thetaTowerField combI2_q0 n, ∃ β ∈ thetaTowerField combI2_q0 n, x = α + β * W := by
    intro x hx
    obtain ⟨α, hα, β, hβ, rfl⟩ := combR_thetaX_repr n hx
    refine ⟨α + β * c, add_mem hα (mul_mem hβ hc), β, hβ, ?_⟩
    rw [hWdef]
    linear_combination (-(β * c)) * artTowerC3_two
  have haA : a = combR_thetaX_A n + (c ^ 2 + c) := by
    rw [hadef, hWdef, artTowerC3_wp_add, combR_thetaX_w_sq]
  have ha : a ∈ thetaTowerField combI2_q0 n :=
    haA ▸ add_mem (combR_thetaX_A_mem n) (add_mem (pow_mem hc 2) hc)
  have hWa : W ^ 2 + W = a := hadef.symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [artTowerC3_V_zero] at hneg
    exact lt_irrefl _ hneg
  have hU' := artTowerC3_step_ultra hKK' hW hWK hrep ha hWa hU hodd hneg
  have hval' := artTowerC3_step_values hKK' hW hWK hrep ha hWa hU hodd hneg hval
  have hres' := artTowerC3_step_residue hKK' hW hWK hrep ha hWa hU hodd hneg hres
  have hle := fun {α β : Ω} (hα : α ∈ thetaTowerField combI2_q0 n)
    (hβ : β ∈ thetaTowerField combI2_q0 n) (h0 : α + β * W ≠ 0) ↦
      artTowerC3_step_le hKK' hW hWK hrep ha hWa hU hodd hneg hα hβ h0
  refine ⟨hU', hval', hres', ?_⟩
  -- the reduced generator at level `n + 1`
  obtain ⟨γ, hγ, hred⟩ := artTowerC3_reduce hU' hres' hval' (combR_thetaX_A_mem (n + 1))
    (combR_thetaX_A_ne_zero (n + 1))
  refine ⟨γ, hγ, ?_⟩
  have key : (combR_thetaX_w (n + 1) + γ) ^ 2 + (combR_thetaX_w (n + 1) + γ) =
      combR_thetaX_A (n + 1) + (γ ^ 2 + γ) := by
    rw [artTowerC3_wp_add, combR_thetaX_w_sq]
  rw [key]
  -- the unramified case is impossible
  have hnot : ¬(combR_thetaX_A (n + 1) + (γ ^ 2 + γ) = 0 ∨
      0 ≤ artTowerC3_V (thetaTowerField combI2_q0 (n + 1))
        (combR_thetaX_A (n + 1) + (γ ^ 2 + γ))) := by
    intro hbad
    set a' := combR_thetaX_A (n + 1) + (γ ^ 2 + γ) with ha'def
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hγe⟩ := hrep γ hγ
    set E := combR_thetaX_E n with hEdef
    set P := combR_thetaX_P n with hPdef
    have hE : E ∈ thetaTowerField combI2_q0 n := combR_thetaX_E_mem n
    have hP : P ∈ thetaTowerField combI2_q0 n := combR_thetaX_P_mem n
    have hAy : combR_thetaX_A (n + 1) = P + E ^ 2 * combR_thetaX_w n :=
      combR_thetaX_A_succ_coeff n
    obtain ⟨a₁, ha₁def⟩ : ∃ x, x = P + E ^ 2 * c + (γ₁ ^ 2 + γ₁) + γ₂ ^ 2 * a := ⟨_, rfl⟩
    obtain ⟨a₂, ha₂def⟩ : ∃ x, x = E ^ 2 + (γ₂ ^ 2 + γ₂) := ⟨_, rfl⟩
    have ha₁ : a₁ ∈ thetaTowerField combI2_q0 n := ha₁def ▸ add_mem (add_mem (add_mem hP
      (mul_mem (pow_mem hE 2) hc)) (add_mem (pow_mem hγ₁ 2) hγ₁)) (mul_mem (pow_mem hγ₂ 2) ha)
    have ha₂ : a₂ ∈ thetaTowerField combI2_q0 n :=
      ha₂def ▸ add_mem (pow_mem hE 2) (add_mem (pow_mem hγ₂ 2) hγ₂)
    have hcoord : a' = a₁ + a₂ * W := by
      rw [ha'def, hAy, hγe, ha₁def, ha₂def]
      linear_combination γ₂ ^ 2 * hWa + (-E ^ 2) * hWdef +
        (γ₁ * γ₂ * W - E ^ 2 * c - γ₂ ^ 2 * W) * artTowerC3_two
    -- the `W`-coordinate has positive value
    have hpos : a₂ = 0 ∨ 0 < artTowerC3_V (thetaTowerField combI2_q0 n) a₂ := by
      by_cases h20 : a₂ = 0
      · exact Or.inl h20
      refine Or.inr ?_
      have hW0 : a' = 0 → False := fun h0 ↦ by
        apply hWK
        have hW' : W = -a₁ / a₂ := by
          field_simp
          linear_combination -(h0.symm.trans hcoord)
        rw [hW']
        exact div_mem (neg_mem ha₁) ha₂
      rcases hbad with h0 | hge
      · exact (hW0 h0).elim
      · by_cases h0 : a' = 0
        · exact (hW0 h0).elim
        have h3 : artTowerC3_V (thetaTowerField combI2_q0 (n + 1)) a' ≤
            2 * artTowerC3_V (thetaTowerField combI2_q0 n) a₂ +
              artTowerC3_V (thetaTowerField combI2_q0 n) a := by
          have := (hle ha₁ ha₂ (hcoord ▸ h0)).2 h20
          rwa [← hcoord] at this
        omega
    -- `a₂ + a ∈ ℘(K_d)`
    obtain ⟨g₀, hg₀, hg₀e⟩ := combR_thetaX_E_wp n
    rw [← hEdef] at hg₀e
    have hg : E + g₀ + γ₂ + c ∈ thetaTowerField combI2_q0 n :=
      add_mem (add_mem (add_mem hE hg₀) hγ₂) hc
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
    · have h20 : a₂ ≠ 0 := fun h ↦ by
        rw [h, artTowerC3_V_zero] at h2pos
        exact lt_irrefl _ h2pos
      have hs := artTowerC3_strict hU ha ha₂ ha0 h20 (by omega)
      rw [hs.2] at hwpv
      rcases hwpv hs.1 with ⟨s, hs'⟩ | hs'
      · omega
      · omega
  rcases hred with h0 | ⟨-, hcases⟩
  · exact absurd (Or.inl h0) hnot
  rcases hcases with hnn | hoddV
  · exact absurd (Or.inr hnn) hnot
  refine ⟨hoddV, ?_⟩
  by_contra hcon
  exact hnot (Or.inr (not_lt.mp hcon))

/-- Every level satisfies the induction statement. -/
theorem combR_thetaX_level (n : ℕ) : combR_thetaX_Level n := by
  induction n with
  | zero => exact combR_thetaX_level_zero
  | succ n ih => exact combR_thetaX_level_succ n ih

/-- **The infinite place of `K_d/F₂(x)`** (`lem:diff`): `V = -deg N_{K_d/F₂(x)}` is ultrametric
with value group `ℤ` and residue field `F₂`, and `V(x) = -d`. -/
theorem combR_thetaX_infty (n : ℕ) :
    artTowerC3_Ultra (thetaTowerField combI2_q0 n) ∧
      (∀ k : ℤ, ∃ c ∈ thetaTowerField combI2_q0 n, c ≠ 0 ∧
        artTowerC3_V (thetaTowerField combI2_q0 n) c = k) ∧
      (∀ u ∈ thetaTowerField combI2_q0 n, u ≠ 0 →
        artTowerC3_V (thetaTowerField combI2_q0 n) u = 0 →
          u + 1 = 0 ∨ 0 < artTowerC3_V (thetaTowerField combI2_q0 n) (u + 1)) ∧
      artTowerC3_V (thetaTowerField combI2_q0 n) (algebraMap 𝔽 Ω RatFunc.X) = -2 ^ n := by
  obtain ⟨hU, hval, hres, -⟩ := combR_thetaX_level n
  refine ⟨hU, hval, hres, ?_⟩
  rw [artTowerC3_V_algebraMap, combR_thetaX_finrank, RatFunc.intDegree_X]
  push_cast
  ring

end Ising3D
