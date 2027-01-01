import Ising.Shared.Theta.Growth.Theta

/-!
# Stage C1: the exact degree of the theta tower

Proposition 4.1 of the article on the cubic Ising model, after base change to the coordinate
`z` of the library: the theta field `L_n = F₂(z)(u_{l,r} : l ≤ n)` (`thetaTowerField modTwoS n`)
has degree exactly `2ⁿ` over `F₂(z)` (`artIndep_tower_finrank`).

* `artTower_B n = F₂(z)(b₁, …, b_{n+1})`, `b_{i+1} = u_{i,1}` (`thetaTowerGen`), has degree `2ⁿ`
  by the library's Artin–Schreier tower lemma `thetaTower_artinSchreier` with `c = β`.
* `artTower_U_mem_B`: every theta ratio `u_{l,r}`, `r` odd, lies in `artTower_B l`. By induction
  on the level, `u_{l+1,1} = b_{l+2}` and `u_{l+1,2^{l+2}-1} = b_{l+2} + b_{l+1}`; the adjacent
  identity `artTower_U_adj` recovers `u_{l+1,r+2}` from `u_{l+1,r}` with coefficients of lower
  levels, successively for `r = 1, 3, …` (the argument of Appendix B of the article).
* Hence `L_n = artTower_B n` (`artTower_field_eq_B`), and `L_{n+1}` is the quadratic
  Artin–Schreier extension `L_n(w)`, `w = u_{n+1,1}/u_{n,1}`, `w² + w = A_n ∉ ℘(L_n)`
  (`artTower_w_sq`, `artTower_A_not_wp`, `artTower_repr`), used for the last involution in
  `ArtTowerInvolution.lean`.
-/

open PowerSeries

namespace Ising3D

/-- The Artin–Schreier field `F₂(z)(b₀, …, b_{n+1})` of the generators `b_{i+1} = u_{i,1}`. -/
noncomputable def artTower_B (n : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  IntermediateField.adjoin (RatFunc (ZMod 2)) (thetaTowerGen '' Set.Iic (n + 1))

/-- The generators `b_i`, `i ≤ n + 1`, lie in `artTower_B n`. -/
theorem artTower_gen_mem_B {n i : ℕ} (hi : i ≤ n + 1) : thetaTowerGen i ∈ artTower_B n :=
  IntermediateField.subset_adjoin _ _ ⟨i, Set.mem_Iic.mpr hi, rfl⟩

/-- The fields `artTower_B n` increase with `n`. -/
theorem artTower_B_mono {m n : ℕ} (h : m ≤ n) : artTower_B m ≤ artTower_B n :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr (by omega)))

/-- `b_{n+1} = u_{n,1}` is nonzero. -/
theorem artTower_gen_succ_ne_zero (n : ℕ) : thetaTowerGen (n + 1) ≠ 0 := by
  rw [thetaTowerField_gen_succ]
  have h := thetaTowerField_U_ne_zero modTwoS modTwo_S_spec.2.1 thetaTowerField_S_ne_zero n 1
    ((thetaTowerField_mem_odd n 1).mpr ⟨Nat.one_lt_two_pow (by omega), odd_one⟩)
  rwa [Nat.cast_one] at h

/-- `b₁ = u_{0,1} = 1`. -/
theorem artTower_gen_one : thetaTowerGen 1 = 1 := by
  have h := thetaTowerField_U_zero modTwoS modTwo_S_spec.2.1
  rw [Nat.cast_one] at h
  rw [thetaTowerField_gen_succ, h]

/-- **Every theta ratio of level `l` lies in `F₂(z)(b₁, …, b_{l+1})`.** -/
theorem artTower_U_mem_B (l : ℕ) : ∀ r : ℤ, Odd r → thetaTowerU modTwoS l r ∈ artTower_B l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  have hS0 := modTwo_S_spec.2.1
  suffices hrep : ∀ ρ ∈ thetaTowerOdd l, thetaTowerU modTwoS l (ρ : ℤ) ∈ artTower_B l by
    intro r hr
    obtain ⟨ρ, hρ, e⟩ := artTower_U_rep modTwoS l hr
    rw [e]
    exact hrep ρ hρ
  rcases l with _ | l
  · intro ρ hρ
    have hodd : thetaTowerOdd 0 = {1} := by decide
    rw [hodd, Finset.mem_singleton] at hρ
    subst hρ
    rw [thetaTowerField_U_zero modTwoS hS0]
    exact one_mem _
  · have hlow : ∀ l' ≤ l, ∀ r : ℤ, Odd r → thetaTowerU modTwoS l' r ∈ artTower_B (l + 1) :=
      fun l' hl' r hr ↦ artTower_B_mono (by omega) (ih l' (by omega) r hr)
    have h1 : thetaTowerU modTwoS (l + 1) 1 ∈ artTower_B (l + 1) := by
      rw [← thetaTowerField_gen_succ]
      exact artTower_gen_mem_B le_rfl
    have hlast : thetaTowerU modTwoS (l + 1) (2 ^ (l + 2) - 1) ∈ artTower_B (l + 1) := by
      have h := thetaTowerField_gen_sibling (l + 1)
      rw [h]
      exact add_mem (artTower_gen_mem_B le_rfl) (artTower_gen_mem_B (by omega))
    have key : ∀ i : ℕ, 2 * i + 1 < 2 ^ (l + 2) →
        thetaTowerU modTwoS (l + 1) ((2 * i + 1 : ℕ) : ℤ) ∈ artTower_B (l + 1) := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa using h1
      | succ i ihi =>
        intro hi
        have hprev := ihi (by omega)
        obtain ⟨v, b, hb, hib⟩ := Nat.exists_eq_two_pow_mul_odd (n := i + 1) (by omega)
        have hv : v ≤ l := by
          have h2 : 2 ^ v ≤ i + 1 := hib ▸ Nat.le_mul_of_pos_right _ hb.pos
          have h3 : i + 1 < 2 ^ (l + 1) := by
            have : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by ring
            omega
          by_contra hcon
          have : 2 ^ (l + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hbz : Odd (b : ℤ) := (Int.odd_natCast b).mpr hb
        have hr : ((2 * i + 1 : ℕ) : ℤ) + 1 = 2 ^ (v + 1) * (b : ℤ) := by
          have : ((i + 1 : ℕ) : ℤ) = 2 ^ v * b := by rw [hib]; push_cast; ring
          push_cast at this ⊢
          linear_combination 2 * this
        have hadj := artTower_U_adj modTwoS hS0 (l - v) v hbz hr
        rw [show l - v + v = l from Nat.sub_add_cancel hv, thetaTowerField_delta] at hadj
        have hro : Odd ((2 * i + 1 : ℕ) : ℤ) := by
          push_cast
          exact ⟨i, rfl⟩
        have hne := artTower_U_ne_zero modTwoS hS0 thetaTowerField_S_ne_zero (l + 1) hro
        have e : thetaTowerU modTwoS (l + 1) ((2 * (i + 1) + 1 : ℕ) : ℤ) =
            algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta ^ 4 ^ v *
              (thetaTowerU modTwoS (l - v) b ^ (8 * 4 ^ v) * thetaTowerU modTwoS (l + 1) 1 ^ 2 +
                thetaTowerU modTwoS (l - v) (b + 2 ^ (l - v + 1)) ^ (8 * 4 ^ v) *
                  thetaTowerU modTwoS (l + 1) (2 ^ (l + 2) - 1) ^ 2) /
              thetaTowerU modTwoS (l + 1) ((2 * i + 1 : ℕ) : ℤ) := by
          rw [eq_div_iff hne, ← hadj, show ((2 * (i + 1) + 1 : ℕ) : ℤ) =
            ((2 * i + 1 : ℕ) : ℤ) + 2 by push_cast; ring]
          ring
        rw [e]
        refine div_mem (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
          (add_mem (mul_mem (pow_mem (hlow _ (by omega) _ hbz) _) (pow_mem h1 2))
            (mul_mem (pow_mem (hlow _ (by omega) _ ?_) _) (pow_mem hlast 2)))) hprev
        exact hbz.add_even (Even.pow_of_ne_zero even_two (by omega))
    intro ρ hρ
    obtain ⟨hlt, ⟨i, hi⟩⟩ := (thetaTowerField_mem_odd (l + 1) ρ).mp hρ
    subst hi
    exact key i hlt

/-- **The theta field is the Artin–Schreier field**: `L_n = F₂(z)(b₁, …, b_{n+1})`. -/
theorem artTower_field_eq_B (n : ℕ) : thetaTowerField modTwoS n = artTower_B n := by
  refine le_antisymm ?_ ?_
  · rw [thetaTowerField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, hl, r, hr, rfl⟩
    exact artTower_B_mono hl (artTower_U_mem_B l r
      ((Int.odd_natCast r).mpr ((thetaTowerField_mem_odd l r).mp hr).2))
  · rw [artTower_B, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    rcases i with _ | i
    · exact zero_mem _
    · rw [thetaTowerField_gen_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨i, by have := Set.mem_Iic.mp hi; omega, 1,
        (thetaTowerField_mem_odd i 1).mpr ⟨Nat.one_lt_two_pow (by omega), odd_one⟩,
        by rw [Nat.cast_one]⟩

/-- The Artin–Schreier tower data of the generators, with `c = β` (`thetaTower_as_tower`). -/
theorem artTower_as_tower (n : ℕ) :
    Module.finrank (RatFunc (ZMod 2)) (artTower_B n) = 2 ^ n ∧
      (∀ t ∈ artTower_B n, t ^ 2 + t ≠
        algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta ^ (4 ^ n) *
          ((thetaTowerGen (n + 1) + thetaTowerGen n) / thetaTowerGen (n + 1)) ^ 2) := by
  have := modTwo_laurent_charP
  have h := thetaTower_as_tower modTwoBeta modTwo_beta_not_wp thetaTowerGen rfl artTower_gen_one
    thetaTower_gen_rec artTower_gen_succ_ne_zero n
  exact ⟨h.1, h.2.1⟩

/-- **Exact degree of the theta tower (Proposition 4.1 after base change).** The theta field of
level `n` (`d = 2ⁿ`) has degree exactly `2ⁿ` over `F₂(z)`. -/
theorem artIndep_tower_finrank (n : ℕ) :
    Module.finrank (RatFunc (ZMod 2)) (thetaTowerField modTwoS n) = 2 ^ n := by
  rw [artTower_field_eq_B]
  exact (artTower_as_tower n).1

/-! ## The last quadratic step as an Artin–Schreier extension -/

/-- The Artin–Schreier generator `w_n = b_{n+2}/b_{n+1} = u_{n+1,1}/u_{n,1}` of `L_{n+1}/L_n`. -/
noncomputable def artTower_w (n : ℕ) : LaurentSeries (ZMod 2) :=
  thetaTowerGen (n + 2) / thetaTowerGen (n + 1)

/-- The Artin–Schreier parameter `A_n = β^{4ⁿ} ((b_{n+1} + b_n)/b_{n+1})²` of `L_{n+1}/L_n`. -/
noncomputable def artTower_A (n : ℕ) : LaurentSeries (ZMod 2) :=
  algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) modTwoBeta ^ (4 ^ n) *
    ((thetaTowerGen (n + 1) + thetaTowerGen n) / thetaTowerGen (n + 1)) ^ 2

/-- `w_n² + w_n = A_n`. -/
theorem artTower_w_sq (n : ℕ) : artTower_w n ^ 2 + artTower_w n = artTower_A n := by
  have hb := artTower_gen_succ_ne_zero n
  have h := thetaTower_gen_rec n
  rw [artTower_w, artTower_A]
  field_simp
  linear_combination h

/-- `A_n ∈ L_n`. -/
theorem artTower_A_mem (n : ℕ) : artTower_A n ∈ thetaTowerField modTwoS n := by
  rw [artTower_field_eq_B]
  exact mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (pow_mem (div_mem
    (add_mem (artTower_gen_mem_B le_rfl) (artTower_gen_mem_B (by omega)))
    (artTower_gen_mem_B le_rfl)) 2)

/-- `A_n ∉ ℘(L_n)`: the equation `t² + t = A_n` has no solution in `L_n`. -/
theorem artTower_A_not_wp (n : ℕ) :
    ∀ t ∈ thetaTowerField modTwoS n, t ^ 2 + t ≠ artTower_A n := by
  rw [artTower_field_eq_B]
  exact (artTower_as_tower n).2

/-- `u_{n+1,1} = u_{n,1} w_n`. -/
theorem artTower_U_eq_w (n : ℕ) :
    thetaTowerU modTwoS (n + 1) 1 = thetaTowerU modTwoS n 1 * artTower_w n := by
  have hb := artTower_gen_succ_ne_zero n
  rw [artTower_w, ← thetaTowerField_gen_succ, ← thetaTowerField_gen_succ]
  field_simp

/-- `w_n ∈ L_{n+1}`. -/
theorem artTower_w_mem (n : ℕ) : artTower_w n ∈ thetaTowerField modTwoS (n + 1) := by
  rw [artTower_field_eq_B]
  exact div_mem (artTower_gen_mem_B le_rfl) (artTower_gen_mem_B (by omega))

/-- **Representation in the last quadratic step**: every `x ∈ L_{n+1}` is `a + b w_n` with
`a, b ∈ L_n` (`thetaTower_as_repr`). -/
theorem artTower_repr (n : ℕ) (x : LaurentSeries (ZMod 2))
    (hx : x ∈ thetaTowerField modTwoS (n + 1)) :
    ∃ a ∈ thetaTowerField modTwoS n, ∃ b ∈ thetaTowerField modTwoS n, x = a + b * artTower_w n := by
  rw [artTower_field_eq_B] at hx ⊢
  have hb := artTower_gen_succ_ne_zero n
  refine thetaTower_as_repr (artTower_B n) (artTower_w n) (artTower_A n) (artTower_w_sq n)
    (by rw [← artTower_field_eq_B]; exact artTower_A_mem n)
    (by rw [← artTower_field_eq_B]; exact artTower_A_not_wp n) _ ?_ x hx
  rintro _ ⟨i, hi, rfl⟩
  rcases Nat.lt_or_ge i (n + 2) with hlt | hge
  · exact ⟨thetaTowerGen i, artTower_gen_mem_B (by omega), 0, zero_mem _, by ring⟩
  · have hi2 : i = n + 2 := le_antisymm (Set.mem_Iic.mp hi) hge
    subst hi2
    refine ⟨0, zero_mem _, thetaTowerGen (n + 1), artTower_gen_mem_B le_rfl, ?_⟩
    rw [artTower_w, zero_add]
    field_simp

/-- **Uniqueness of the representation** `a + b w_n` with `a, b ∈ L_n`. -/
theorem artTower_repr_unique (n : ℕ) {a b : LaurentSeries (ZMod 2)}
    (ha : a ∈ thetaTowerField modTwoS n) (hb : b ∈ thetaTowerField modTwoS n)
    (h : a + b * artTower_w n = 0) : a = 0 ∧ b = 0 :=
  thetaTower_as_unique (thetaTowerField modTwoS n) (artTower_w n) (artTower_A n)
    (artTower_w_sq n) (artTower_A_not_wp n) ha hb h

end Ising3D
