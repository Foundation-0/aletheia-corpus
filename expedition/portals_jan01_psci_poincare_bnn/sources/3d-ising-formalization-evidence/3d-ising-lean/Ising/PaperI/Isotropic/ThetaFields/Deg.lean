import Ising.PaperI.Isotropic.ThetaFields.Subst

/-!
# The theta tower over `𝔽₂(x)`: degree and the Artin–Schreier steps

For `K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`, coordinate `x`):

* `x ∉ ℘(F₂(x))` (`combR_thetaX_X_not_wp`): a pole of `t² + t` at infinity has even order;
* `K_d = F₂(x)(b₁, …, b_{n+1})` with `b_{i+1} = u_{i,1}(q₀)` (`combR_thetaX_field_eq`), the
  generators solving `b_{k+2}² + b_{k+1} b_{k+2} = x^{4^k} (b_{k+1} + b_k)²`;
* `[K_d : F₂(x)] = d` (`combR_thetaX_finrank`, from `thetaTower_as_tower` with `c = x`);
* `K_{2d} = K_d ⊕ K_d w_n`, `w_n = u_{n+1,1}/u_{n,1}`, `w_n² + w_n = A_n ∈ K_d`,
  `A_n ∉ ℘(K_d)` (`combR_thetaX_repr`, `combR_thetaX_repr_unique`, `combR_thetaX_A_not_wp`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- `x ∉ ℘(F₂(x))`: if `t² + t = x` then `deg(t²) ≤ max(1, deg t)` and `1 ≤ max(2 deg t, deg t)`,
which is impossible. -/
theorem combR_thetaX_X_not_wp : ∀ t : 𝔽, t ^ 2 + t ≠ RatFunc.X := by
  intro t h
  have hchar : CharP 𝔽 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) 𝔽).injective 2
  have h2 : (2 : 𝔽) = 0 := CharTwo.two_eq_zero
  have hX : (RatFunc.X : 𝔽) ≠ 0 := RatFunc.X_ne_zero
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hX
    rw [← h]
    ring
  have hsq : t ^ 2 = RatFunc.X + t := by linear_combination h - t * h2
  have hd2 : (t ^ 2).intDegree = 2 * t.intDegree := by
    rw [artTowerC3_intDegree_pow]
    norm_num
  have h1 := RatFunc.intDegree_add_le (x := RatFunc.X) (y := t)
    (by rw [← hsq]; exact pow_ne_zero 2 ht0)
  rw [← hsq, hd2, RatFunc.intDegree_X] at h1
  have h3 := RatFunc.intDegree_add_le (x := t ^ 2) (y := t) (by rw [h]; exact hX)
  rw [h, hd2, RatFunc.intDegree_X] at h3
  omega

/-- The generator recursion in `x`: `b_{k+2}² + b_{k+1} b_{k+2} = x^{4^k} (b_{k+1} + b_k)²`. -/
theorem combR_thetaX_seq_rec (k : ℕ) :
    artTowerC4I_seq combI2_q0 1 (k + 2) ^ 2 +
        artTowerC4I_seq combI2_q0 1 (k + 1) * artTowerC4I_seq combI2_q0 1 (k + 2) =
      algebraMap 𝔽 Ω RatFunc.X ^ (4 ^ k) *
        (artTowerC4I_seq combI2_q0 1 (k + 1) + artTowerC4I_seq combI2_q0 1 k) ^ 2 := by
  have h := artTowerC4I_seq_recur combI2_q0 combI2_q0_spec.1 odd_one k
  rwa [combI2_Delta_q0, combI2_x_eq_aux] at h

/-- `b_1 = u_{0,1} = 1`. -/
theorem combR_thetaX_seq_one : artTowerC4I_seq combI2_q0 1 1 = 1 :=
  artTowerC4I_U_zero combI2_q0 combI2_q0_spec.1 odd_one

/-- `b_{k+1} = u_{k,1} ≠ 0`. -/
theorem combR_thetaX_seq_ne (k : ℕ) : artTowerC4I_seq combI2_q0 1 (k + 1) ≠ 0 :=
  (combI2_U_int k odd_one).2.1

/-- **`K_d = F₂(x)(b₁, …, b_{n+1})`**. -/
theorem combR_thetaX_field_eq (n : ℕ) :
    thetaTowerField combI2_q0 n =
      IntermediateField.adjoin 𝔽 (artTowerC4I_seq combI2_q0 1 '' Set.Iic (n + 1)) := by
  refine le_antisymm ?_ ?_
  · induction n with
    | zero =>
      rw [thetaTowerField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, hl, r, hr, rfl⟩
      obtain rfl : l = 0 := by omega
      have hodd : thetaTowerOdd 0 = {1} := by decide
      rw [hodd, Finset.mem_singleton] at hr
      subst hr
      exact IntermediateField.subset_adjoin _ _ ⟨1, Set.mem_Iic.mpr le_rfl, rfl⟩
    | succ n ih =>
      rw [combI2_K_succ, IntermediateField.adjoin_le_iff]
      rintro _ (rfl | hx)
      · exact IntermediateField.subset_adjoin _ _ ⟨n + 2, Set.mem_Iic.mpr le_rfl, rfl⟩
      · exact IntermediateField.adjoin.mono _ _ _
          (Set.image_mono (Set.Iic_subset_Iic.mpr (by omega))) (ih hx)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    rcases i with _ | i
    · exact zero_mem _
    · exact thetaTower_mono combI2_q0 (by have := Set.mem_Iic.mp hi; omega)
        (combI2_U_mem_K i odd_one)

/-- The generators `b_i`, `i ≤ n + 1`, lie in `K_{2ⁿ}`. -/
theorem combR_thetaX_seq_mem {n i : ℕ} (hi : i ≤ n + 1) :
    artTowerC4I_seq combI2_q0 1 i ∈ thetaTowerField combI2_q0 n := by
  rw [combR_thetaX_field_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨i, Set.mem_Iic.mpr hi, rfl⟩

/-- The Artin–Schreier tower data in `x` (`thetaTower_as_tower` with `c = x`): the degree `2ⁿ`
and the non-solvability of `t² + t = A_n` in `K_{2ⁿ}`. -/
theorem combR_thetaX_tower (n : ℕ) :
    Module.finrank 𝔽 (thetaTowerField combI2_q0 n) = 2 ^ n ∧
      ∀ t ∈ thetaTowerField combI2_q0 n, t ^ 2 + t ≠ algebraMap 𝔽 Ω RatFunc.X ^ (4 ^ n) *
        ((artTowerC4I_seq combI2_q0 1 (n + 1) + artTowerC4I_seq combI2_q0 1 n) /
          artTowerC4I_seq combI2_q0 1 (n + 1)) ^ 2 := by
  have := modTwo_laurent_charP
  have h := thetaTower_as_tower RatFunc.X combR_thetaX_X_not_wp (artTowerC4I_seq combI2_q0 1)
    rfl combR_thetaX_seq_one combR_thetaX_seq_rec combR_thetaX_seq_ne n
  rw [← combR_thetaX_field_eq] at h
  exact ⟨h.1, h.2.1⟩

/-- **`[K_d : F₂(x)] = d`**, `d = 2ⁿ`. -/
theorem combR_thetaX_finrank (n : ℕ) : Module.finrank 𝔽 (thetaTowerField combI2_q0 n) = 2 ^ n :=
  (combR_thetaX_tower n).1

/-- `K_d` is finite-dimensional over `F₂(x)`. -/
instance combR_thetaX_findim (n : ℕ) : FiniteDimensional 𝔽 (thetaTowerField combI2_q0 n) :=
  Module.finite_of_finrank_pos (by rw [combR_thetaX_finrank]; positivity)

/-- The Artin–Schreier generator `w_n = u_{n+1,1}/u_{n,1}` of `K_{2d}/K_d` in `x`. -/
noncomputable def combR_thetaX_w (n : ℕ) : Ω :=
  thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1

/-- The Artin–Schreier parameter `A_n = x^{4ⁿ} ((b_{n+1} + b_n)/b_{n+1})²` of `K_{2d}/K_d`. -/
noncomputable def combR_thetaX_A (n : ℕ) : Ω :=
  algebraMap 𝔽 Ω RatFunc.X ^ (4 ^ n) *
    ((artTowerC4I_seq combI2_q0 1 (n + 1) + artTowerC4I_seq combI2_q0 1 n) /
      artTowerC4I_seq combI2_q0 1 (n + 1)) ^ 2

/-- `w_n = b_{n+2}/b_{n+1}`. -/
theorem combR_thetaX_w_eq (n : ℕ) :
    combR_thetaX_w n = artTowerC4I_seq combI2_q0 1 (n + 2) / artTowerC4I_seq combI2_q0 1 (n + 1) :=
  rfl

/-- `w_n² + w_n = A_n`. -/
theorem combR_thetaX_w_sq (n : ℕ) : combR_thetaX_w n ^ 2 + combR_thetaX_w n = combR_thetaX_A n := by
  have h := combR_thetaX_seq_rec n
  have hb := combR_thetaX_seq_ne n
  rw [combR_thetaX_w_eq, combR_thetaX_A]
  field_simp
  linear_combination h

/-- `A_n ∈ K_d`. -/
theorem combR_thetaX_A_mem (n : ℕ) : combR_thetaX_A n ∈ thetaTowerField combI2_q0 n :=
  mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    (pow_mem (div_mem (add_mem (combR_thetaX_seq_mem le_rfl)
      (combR_thetaX_seq_mem (by omega))) (combR_thetaX_seq_mem le_rfl)) 2)

/-- `A_n ∉ ℘(K_d)`. -/
theorem combR_thetaX_A_not_wp (n : ℕ) :
    ∀ t ∈ thetaTowerField combI2_q0 n, t ^ 2 + t ≠ combR_thetaX_A n :=
  (combR_thetaX_tower n).2

/-- `w_n ∈ K_{2d}`. -/
theorem combR_thetaX_w_mem (n : ℕ) : combR_thetaX_w n ∈ thetaTowerField combI2_q0 (n + 1) :=
  div_mem (combI2_U_mem_K (n + 1) odd_one)
    (thetaTower_mono combI2_q0 (Nat.le_succ n) (combI2_U_mem_K n odd_one))

/-- `w_n ∉ K_d`. -/
theorem combR_thetaX_w_not_mem (n : ℕ) : combR_thetaX_w n ∉ thetaTowerField combI2_q0 n :=
  fun h ↦ combR_thetaX_A_not_wp n _ h (combR_thetaX_w_sq n)

/-- **`K_{2d} = K_d ⊕ K_d w_n`**: every element of `K_{2d}` is `a + b w_n`, `a, b ∈ K_d`. -/
theorem combR_thetaX_repr (n : ℕ) {t : Ω} (ht : t ∈ thetaTowerField combI2_q0 (n + 1)) :
    ∃ a ∈ thetaTowerField combI2_q0 n, ∃ b ∈ thetaTowerField combI2_q0 n,
      t = a + b * combR_thetaX_w n := by
  rw [combR_thetaX_field_eq] at ht
  refine thetaTower_as_repr _ _ _ (combR_thetaX_w_sq n) (combR_thetaX_A_mem n)
    (combR_thetaX_A_not_wp n) _ ?_ t ht
  rintro _ ⟨i, hi, rfl⟩
  rcases Nat.lt_or_ge i (n + 2) with hlt | hge
  · exact ⟨_, combR_thetaX_seq_mem (n := n) (i := i) (by omega), 0, zero_mem _, by ring⟩
  · obtain rfl : i = n + 2 := le_antisymm (Set.mem_Iic.mp hi) hge
    refine ⟨0, zero_mem _, _, combR_thetaX_seq_mem le_rfl, ?_⟩
    rw [combR_thetaX_w_eq, zero_add]
    field_simp [combR_thetaX_seq_ne n]

/-- Uniqueness of the representation `a + b w_n`. -/
theorem combR_thetaX_repr_unique (n : ℕ) {a b : Ω} (ha : a ∈ thetaTowerField combI2_q0 n)
    (hb : b ∈ thetaTowerField combI2_q0 n) (h : a + b * combR_thetaX_w n = 0) : a = 0 ∧ b = 0 :=
  thetaTower_as_unique _ _ _ (combR_thetaX_w_sq n) (combR_thetaX_A_not_wp n) ha hb h

end Ising3D
