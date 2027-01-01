import Ising.Shared.Theta.Series.Field

/-!
# Stage C1 (`q`-series): the theta product identity in characteristic two

The `q`-series input of the exact degree and of the last involution of the theta tower
(Proposition 4.1 and Lemma B.1 of the article on the cubic Ising model, see
`ArtTowerDegree.lean`).

* `artTower_T M a = Σ_{k ∈ ℤ} q^{(a + M k)²}` over `F₂` (coefficient: the number of solutions
  modulo two). For odd `a` and `M = 2^{n+2}` it is `q θ_{n,a}⁸` (`artTower_T_odd`); for an even
  index it is a lower-level theta series in `q^{4^w}` (`artTower_T_scale`).
* `artTower_T_mul`: the product identity
  `T_{2m, a+b} T_{2m, a-b} = (T_{2m,a} T_{2m,b} + T_{2m,a+m} T_{2m,b+m})²`, from the change of
  variables `(x, y) ↦ ((x + y)/2, (x - y)/2)` in the double sum (`artTower_T_mul_coeff`,
  `artTower_pair_equiv`).
* `artTower_theta_adj`: the adjacent-index identity (B.3) of the article, for odd `r` with
  `r + 1 = 2^{v+1} b`, `b` odd, at level `l + v + 1`:
  `θ_r θ_{r+2} = q^{4^v} (θ_{l,b}^{8·4^v} θ_1² + θ_{l,b+2^{l+1}}^{8·4^v} θ_{2^{l+v+2}-1}²)`.
* `artTower_U_adj`: the same identity for the theta ratios `u = θ/Θ` at a point `g`.
-/

open PowerSeries

namespace Ising3D

/-! ## The full theta series -/

/-- `T_{M,a} = Σ_{k ∈ ℤ} q^{(a + M k)²}` over `F₂`: the coefficient of `q^e` is the number,
modulo two, of integers `k` with `|a + M k|² = e`. -/
noncomputable def artTower_T (M : ℕ) (a : ℤ) : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun e ↦ (Nat.card {k : ℤ // (a + M * k).natAbs ^ 2 = e} : ZMod 2)

/-- The coefficients of `T_{M,a}`. -/
theorem artTower_T_coeff (M : ℕ) (a : ℤ) (e : ℕ) :
    coeff e (artTower_T M a) = (Nat.card {k : ℤ // (a + M * k).natAbs ^ 2 = e} : ZMod 2) := by
  rw [artTower_T, coeff_mk]

/-- `|x|² + |y|² = e` in `ℕ` iff `x² + y² = e` in `ℤ`. -/
theorem artTower_natAbs_sq_add (x y : ℤ) (e : ℕ) :
    x.natAbs ^ 2 + y.natAbs ^ 2 = e ↔ x ^ 2 + y ^ 2 = (e : ℤ) := by
  rw [← Int.natAbs_sq x, ← Int.natAbs_sq y]
  exact_mod_cast Iff.rfl

/-- For `M ≠ 0` there are finitely many (at most two) `k` with `|a + M k|² = e`. -/
theorem artTower_sol_finite {M : ℕ} (hM : M ≠ 0) (a : ℤ) (e : ℕ) :
    Finite {k : ℤ // (a + M * k).natAbs ^ 2 = e} := by
  refine Finite.of_injective (fun k ↦ decide (0 ≤ a + M * k.1)) ?_
  rintro ⟨k, hk⟩ ⟨l, hl⟩ h
  simp only [decide_eq_decide] at h
  have h1 : (a + M * k).natAbs = (a + M * l).natAbs :=
    Nat.pow_left_injective two_ne_zero (hk.trans hl.symm)
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM
  have h2 : a + M * k = a + M * l := by
    generalize a + M * k = x at h1 h
    generalize a + M * l = y at h1 h
    rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3
    · exact h3
    · by_cases h0 : 0 ≤ x
      · have h0' := h.mp h0
        omega
      · have h0' : ¬ 0 ≤ y := fun h' ↦ h0 (h.mpr h')
        omega
  exact Subtype.ext (mul_left_cancel₀ hM' (add_left_cancel h2))

/-- Decomposition of the pairs with `|a + M k|² + |b + M l|² = e` according to the values
`(|a + M k|², |b + M l|²)` on the antidiagonal of `e`. -/
def artTower_pairSigmaEquiv (M : ℕ) (a b : ℤ) (e : ℕ) :
    {p : ℤ × ℤ // (a + M * p.1).natAbs ^ 2 + (b + M * p.2).natAbs ^ 2 = e} ≃
      Σ q : Finset.HasAntidiagonal.antidiagonal e,
        {k : ℤ // (a + M * k).natAbs ^ 2 = q.1.1} × {k : ℤ // (b + M * k).natAbs ^ 2 = q.1.2} where
  toFun p := ⟨⟨((a + M * p.1.1).natAbs ^ 2, (b + M * p.1.2).natAbs ^ 2),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr p.2⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  invFun q := ⟨(q.2.1.1, q.2.2.1), by
      rw [q.2.1.2, q.2.2.2]
      exact Finset.HasAntidiagonal.mem_antidiagonal.mp q.1.2⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
    dsimp only at hk hl
    subst hk
    subst hl
    rfl

/-- For `M ≠ 0` there are finitely many pairs `(k, l)` with `|a + M k|² + |b + M l|² = e`. -/
theorem artTower_pair_finite {M : ℕ} (hM : M ≠ 0) (a b : ℤ) (e : ℕ) :
    Finite {p : ℤ × ℤ // (a + M * p.1).natAbs ^ 2 + (b + M * p.2).natAbs ^ 2 = e} := by
  have := artTower_sol_finite hM a
  have := artTower_sol_finite hM b
  exact Finite.of_equiv _ (artTower_pairSigmaEquiv M a b e).symm

/-- The coefficients of a product of two full theta series count pairs:
`[q^e] T_{M,a} T_{M,b} = #{(k, l) : |a + M k|² + |b + M l|² = e}` modulo two. -/
theorem artTower_T_mul_coeff {M : ℕ} (hM : M ≠ 0) (a b : ℤ) (e : ℕ) :
    coeff e (artTower_T M a * artTower_T M b) =
      (Nat.card {p : ℤ × ℤ // (a + M * p.1).natAbs ^ 2 + (b + M * p.2).natAbs ^ 2 = e} :
        ZMod 2) := by
  have := artTower_sol_finite hM a
  have := artTower_sol_finite hM b
  rw [Nat.card_congr (artTower_pairSigmaEquiv M a b e), Nat.card_sigma, coeff_mul, Nat.cast_sum,
    ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal e)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.card_prod, Nat.cast_mul, artTower_T_coeff, artTower_T_coeff]

/-- **The change of variables in the double theta sum.** With `x = a + b + 2mk`,
`y = a - b + 2ml`, the solutions of `x² + y² = 2f` correspond to the solutions of
`X² + Y² = f` with `X = a + 2mi`, `Y = b + 2mj` (`k + l` even: `k = i + j`, `l = i - j`) and to
those with `X = a + m + 2mi`, `Y = b + m + 2mj` (`k + l` odd: `k = i + j + 1`, `l = i - j`);
indeed `x = X + Y`, `y = X - Y`. -/
theorem artTower_pair_card {m : ℕ} (hm : m ≠ 0) (a b : ℤ) (f : ℕ) :
    Nat.card {p : ℤ × ℤ // (a + b + ((2 * m : ℕ) : ℤ) * p.1).natAbs ^ 2 +
        (a - b + ((2 * m : ℕ) : ℤ) * p.2).natAbs ^ 2 = 2 * f} =
      Nat.card {q : ℤ × ℤ // (a + ((2 * m : ℕ) : ℤ) * q.1).natAbs ^ 2 +
        (b + ((2 * m : ℕ) : ℤ) * q.2).natAbs ^ 2 = f} +
      Nat.card {q : ℤ × ℤ // (a + m + ((2 * m : ℕ) : ℤ) * q.1).natAbs ^ 2 +
        (b + m + ((2 * m : ℕ) : ℤ) * q.2).natAbs ^ 2 = f} := by
  have hM : 2 * m ≠ 0 := by omega
  have := artTower_pair_finite hM a b f
  have := artTower_pair_finite hM (a + m) (b + m) f
  rw [← Nat.card_sum]
  let F : {q : ℤ × ℤ // (a + ((2 * m : ℕ) : ℤ) * q.1).natAbs ^ 2 +
        (b + ((2 * m : ℕ) : ℤ) * q.2).natAbs ^ 2 = f} ⊕
      {q : ℤ × ℤ // (a + m + ((2 * m : ℕ) : ℤ) * q.1).natAbs ^ 2 +
        (b + m + ((2 * m : ℕ) : ℤ) * q.2).natAbs ^ 2 = f} →
      {p : ℤ × ℤ // (a + b + ((2 * m : ℕ) : ℤ) * p.1).natAbs ^ 2 +
        (a - b + ((2 * m : ℕ) : ℤ) * p.2).natAbs ^ 2 = 2 * f} :=
    Sum.elim
      (fun q ↦ ⟨(q.1.1 + q.1.2, q.1.1 - q.1.2), by
        have h := q.2
        rw [artTower_natAbs_sq_add] at h ⊢
        push_cast at h ⊢
        linear_combination 2 * h⟩)
      (fun q ↦ ⟨(q.1.1 + q.1.2 + 1, q.1.1 - q.1.2), by
        have h := q.2
        rw [artTower_natAbs_sq_add] at h ⊢
        push_cast at h ⊢
        linear_combination 2 * h⟩)
  have hinj : Function.Injective F := by
    rintro (⟨⟨i, j⟩, hq⟩ | ⟨⟨i, j⟩, hq⟩) (⟨⟨i', j'⟩, hq'⟩ | ⟨⟨i', j'⟩, hq'⟩) h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at h
    · have h1 : i = i' := by omega
      have h2 : j = j' := by omega
      subst h1 h2
      rfl
    · omega
    · omega
    · have h1 : i = i' := by omega
      have h2 : j = j' := by omega
      subst h1 h2
      rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨k, l⟩, hp⟩
    have hp' := hp
    rw [artTower_natAbs_sq_add] at hp'
    push_cast at hp'
    rcases Int.emod_two_eq_zero_or_one (k + l) with h | h
    · refine ⟨Sum.inl ⟨((k + l) / 2, (k - l) / 2), ?_⟩, ?_⟩
      · obtain ⟨i, hi⟩ : ∃ i, i = (k + l) / 2 := ⟨_, rfl⟩
        obtain ⟨j, hj⟩ : ∃ j, j = (k - l) / 2 := ⟨_, rfl⟩
        have hk : k = i + j := by omega
        have hl : l = i - j := by omega
        rw [artTower_natAbs_sq_add, ← hi, ← hj]
        push_cast
        rw [hk, hl] at hp'
        have e1 : (2 : ℤ) * ((a + 2 * m * i) ^ 2 + (b + 2 * m * j) ^ 2) = 2 * f := by
          linear_combination hp'
        linarith
      · simp only [F, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq]
        omega
    · refine ⟨Sum.inr ⟨((k + l - 1) / 2, (k - l - 1) / 2), ?_⟩, ?_⟩
      · obtain ⟨i, hi⟩ : ∃ i, i = (k + l - 1) / 2 := ⟨_, rfl⟩
        obtain ⟨j, hj⟩ : ∃ j, j = (k - l - 1) / 2 := ⟨_, rfl⟩
        have hk : k = i + j + 1 := by omega
        have hl : l = i - j := by omega
        rw [artTower_natAbs_sq_add, ← hi, ← hj]
        push_cast
        rw [hk, hl] at hp'
        have e1 : (2 : ℤ) * ((a + m + 2 * m * i) ^ 2 + (b + m + 2 * m * j) ^ 2) = 2 * f := by
          linear_combination hp'
        linarith
      · simp only [F, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq]
        omega
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)).symm

/-- **Product identity for full theta series** over `F₂` (`m ≠ 0`):
`T_{2m, a+b} T_{2m, a-b} = (T_{2m,a} T_{2m,b} + T_{2m,a+m} T_{2m,b+m})²`. -/
theorem artTower_T_mul {m : ℕ} (hm : m ≠ 0) (a b : ℤ) :
    artTower_T (2 * m) (a + b) * artTower_T (2 * m) (a - b) =
      (artTower_T (2 * m) a * artTower_T (2 * m) b +
        artTower_T (2 * m) (a + m) * artTower_T (2 * m) (b + m)) ^ 2 := by
  have hM : 2 * m ≠ 0 := by omega
  ext e
  rw [artTower_T_mul_coeff hM, modTwo_coeff_sq]
  split_ifs with he
  · obtain ⟨f, rfl⟩ := he
    rw [show 2 * f / 2 = f by omega, map_add, artTower_T_mul_coeff hM, artTower_T_mul_coeff hM,
      artTower_pair_card hm, Nat.cast_add, ZMod.pow_card]
  · rw [Nat.card_eq_zero.mpr (Or.inl ?_), Nat.cast_zero]
    refine ⟨fun ⟨⟨k, l⟩, hp⟩ ↦ he ?_⟩
    rw [artTower_natAbs_sq_add] at hp
    push_cast at hp
    have h2 : (2 : ℤ) ∣ (e : ℤ) := ⟨(a - b + 2 * m * l) ^ 2 +
      2 * (b + m * (k - l)) * (a - b + 2 * m * l) + 2 * (b + m * (k - l)) ^ 2, by
        rw [← hp]
        ring⟩
    exact_mod_cast h2

/-! ## Index symmetries, even indices and odd indices -/

/-- `T_{M,a}` only depends on `a` modulo `M`. -/
theorem artTower_T_congr_sub {M : ℕ} {a a' : ℤ} (h : (M : ℤ) ∣ a - a') :
    artTower_T M a = artTower_T M a' := by
  obtain ⟨c, hc⟩ := h
  ext e
  rw [artTower_T_coeff, artTower_T_coeff]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight c) fun k ↦ ?_)
  have : a' + M * (k + c) = a + M * k := by linear_combination -hc
  simp only [Equiv.coe_addRight, this]

/-- `T_{M,a}` only depends on `a` up to sign modulo `M`. -/
theorem artTower_T_congr_add {M : ℕ} {a a' : ℤ} (h : (M : ℤ) ∣ a + a') :
    artTower_T M a = artTower_T M a' := by
  obtain ⟨c, hc⟩ := h
  ext e
  rw [artTower_T_coeff, artTower_T_coeff]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv
    ((Equiv.neg ℤ).trans (Equiv.addRight (-c))) fun k ↦ ?_)
  have : a' + M * (-k + -c) = -(a + M * k) := by linear_combination hc
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, this, Int.natAbs_neg]

/-- Over `F₂`, `f(q^m) = f(q)^m` for `m = 2^k`. -/
theorem artTower_expand_two_pow' (k : ℕ) (f : (ZMod 2)⟦X⟧) :
    ∀ m (hm : m ≠ 0), m = 2 ^ k → expand m hm f = f ^ m := by
  induction k with
  | zero =>
    intro m hm h
    rw [pow_zero] at h
    subst h
    rw [expand_one_apply, pow_one]
  | succ k ih =>
    intro m hm h
    have h' : m = 2 * 2 ^ k := by rw [h, pow_succ']
    subst h'
    rw [expand_mul 2 two_ne_zero (2 ^ k) (pow_ne_zero k two_ne_zero) f,
      ih (2 ^ k) (pow_ne_zero k two_ne_zero) rfl, bulkModTwo_expand_two, ← pow_mul, mul_comm]

/-- Over `F₂`, `f(q^{2^k}) = f(q)^{2^k}`. -/
theorem artTower_expand_two_pow (k : ℕ) (f : (ZMod 2)⟦X⟧) :
    expand (2 ^ k) (pow_ne_zero k two_ne_zero) f = f ^ 2 ^ k :=
  artTower_expand_two_pow' k f _ _ rfl

/-- **Even indices**: `T_{cM, ca}(q) = T_{M,a}(q^{c²})` for `c ≠ 0`. -/
theorem artTower_T_scale {c : ℕ} (hc : c ≠ 0) (M : ℕ) (a : ℤ) :
    artTower_T (c * M) ((c : ℤ) * a) = expand (c ^ 2) (pow_ne_zero 2 hc) (artTower_T M a) := by
  ext e
  rw [artTower_T_coeff, coeff_expand]
  have key : ∀ k : ℤ, ((c : ℤ) * a + ((c * M : ℕ) : ℤ) * k).natAbs ^ 2 =
      c ^ 2 * (a + M * k).natAbs ^ 2 := fun k ↦ by
    rw [show (c : ℤ) * a + ((c * M : ℕ) : ℤ) * k = (c : ℤ) * (a + M * k) by push_cast; ring,
      Int.natAbs_mul, Int.natAbs_natCast, mul_pow]
  have hc2 : 0 < c ^ 2 := by positivity
  split_ifs with hd
  · obtain ⟨f, rfl⟩ := hd
    rw [artTower_T_coeff, Nat.mul_div_cancel_left f hc2]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)
    rw [key]
    exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hc2 h, fun h ↦ by rw [h]⟩
  · rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨k, hk⟩ ↦ hd ⟨_, hk.symm.trans (key k)⟩⟩), Nat.cast_zero]

/-- **Odd indices**: for odd `a` and `M = 2^{n+2}`, `T_{M,a} = q θ_{n,a}(q)⁸`, where
`θ_{n,a} = Σ_{m > 0, m ≡ ± a (M)} q^{(m²-1)/8}` is the library's level-`n` theta series. -/
theorem artTower_T_odd (n : ℕ) {a : ℤ} (ha : Odd a) :
    artTower_T (2 ^ (n + 2)) a = X * thetaTowerLevelTheta n a ^ 8 := by
  have hM4 : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ n := by ring
  have hcast : ((2 ^ (n + 2) : ℕ) : ℤ) = 4 * 2 ^ n := by push_cast; ring
  classical
  obtain ⟨t, rfl⟩ := ha
  -- the number of solutions is the indicator of a solution `m ≥ 0`
  have hcard : ∀ e : ℕ, (Nat.card {k : ℤ // (2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * k).natAbs ^ 2
      = e} : ZMod 2) = if ∃ m : ℕ, m ^ 2 = e ∧ (((2 ^ (n + 2) : ℕ) : ℤ) ∣ m - (2 * t + 1) ∨
        ((2 ^ (n + 2) : ℕ) : ℤ) ∣ m + (2 * t + 1)) then 1 else 0 := by
    intro e
    have hsub : Subsingleton {k : ℤ // (2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * k).natAbs ^ 2
        = e} := by
      refine ⟨fun ⟨k, hk⟩ ⟨l, hl⟩ ↦ Subtype.ext ?_⟩
      have h1 := Nat.pow_left_injective two_ne_zero (hk.trans hl.symm)
      rw [hcast] at h1
      show k = l
      rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3
      · have h4 : (4 * 2 ^ n : ℤ) * (k - l) = 0 := by linear_combination h3
        have h5 : (4 * 2 ^ n : ℤ) ≠ 0 := by positivity
        have := (mul_eq_zero.mp h4).resolve_left h5
        omega
      · exfalso
        have h4 : 2 * (2 * t + 1 + 2 * (2 ^ n * (k + l))) = 0 := by linear_combination h3
        generalize 2 ^ n * (k + l) = u at h4
        omega
    split_ifs with hex
    · obtain ⟨m, hm, hdiv⟩ := hex
      have hne : Nonempty {k : ℤ // (2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * k).natAbs ^ 2 = e} := by
        rcases hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
        · refine ⟨⟨c, ?_⟩⟩
          rw [show 2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * c = m by linear_combination -hc,
            Int.natAbs_natCast, hm]
        · refine ⟨⟨-c, ?_⟩⟩
          rw [show 2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * -c = -m by linear_combination hc,
            Int.natAbs_neg, Int.natAbs_natCast, hm]
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩, Nat.cast_one]
    · have hempty : IsEmpty
          {k : ℤ // (2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * k).natAbs ^ 2 = e} := by
        refine ⟨fun ⟨k, hk⟩ ↦ hex ⟨_, hk, ?_⟩⟩
        rcases le_or_gt 0 (2 * t + 1 + ((2 ^ (n + 2) : ℕ) : ℤ) * k) with h0 | h0
        · left
          exact ⟨k, by rw [Int.natCast_natAbs, abs_of_nonneg h0]; ring⟩
        · right
          exact ⟨-k, by rw [Int.natCast_natAbs, abs_of_neg h0]; ring⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
  -- a solution `m` is odd
  have hodd : ∀ m : ℕ, (((2 ^ (n + 2) : ℕ) : ℤ) ∣ m - (2 * t + 1) ∨
      ((2 ^ (n + 2) : ℕ) : ℤ) ∣ m + (2 * t + 1)) → Odd m := by
    intro m hdiv
    rw [hcast] at hdiv
    rcases Nat.even_or_odd m with ⟨s, hs⟩ | h
    · exfalso
      subst hs
      rcases hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc' : (s : ℤ) + s - (2 * t + 1) = 4 * (2 ^ n * c) := by
          push_cast at hc
          linear_combination hc
        generalize 2 ^ n * c = u at hc'
        omega
      · have hc' : (s : ℤ) + s + (2 * t + 1) = 4 * (2 ^ n * c) := by
          push_cast at hc
          linear_combination hc
        generalize 2 ^ n * c = u at hc'
        omega
    · exact h
  have h8 : thetaTowerLevelTheta n (2 * t + 1) ^ 8 =
      expand 8 (by norm_num) (thetaTowerLevelTheta n (2 * t + 1)) :=
    (artTower_expand_two_pow 3 _).symm
  ext e
  rw [artTower_T_coeff, hcard, h8]
  rcases e with _ | e
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
    split_ifs with h
    · exfalso
      obtain ⟨m, hm, hdiv⟩ := h
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      exact absurd (hodd 0 hdiv) (by decide)
    · rfl
  · rw [coeff_succ_X_mul, coeff_expand, thetaTowerLevelTheta, thetaTowerLattice_theta_coeff]
    by_cases h1 : ∃ m : ℕ, m ^ 2 = e + 1 ∧ (((2 ^ (n + 2) : ℕ) : ℤ) ∣ m - (2 * t + 1) ∨
        ((2 ^ (n + 2) : ℕ) : ℤ) ∣ m + (2 * t + 1))
    · have h1' := h1
      obtain ⟨m, hm, hdiv⟩ := h1
      obtain ⟨j, hj⟩ := thetaTowerLattice_odd_sq (hodd m hdiv)
      have h2 : 8 ∣ e := ⟨j, by omega⟩
      have h3 : ∃ m : ℕ, m ^ 2 = 8 * (e / 8) + 1 ∧ (((2 ^ (n + 2) : ℕ) : ℤ) ∣ m - (2 * t + 1) ∨
          ((2 ^ (n + 2) : ℕ) : ℤ) ∣ m + (2 * t + 1)) := ⟨m, by omega, hdiv⟩
      simp only [h1', h2, h3, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · obtain ⟨m, hm, hdiv⟩ := h3
        exact absurd ⟨m, by omega, hdiv⟩ h1
      · rfl
      · rfl

/-! ## The adjacent-index identity -/

/-- In characteristic two, `(x + y)^8 = x^8 + y^8` in `F₂⟦q⟧`. -/
theorem artTower_add_pow_eight (x y : (ZMod 2)⟦X⟧) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
  have : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  exact add_pow_char_pow x y 2 3

/-- In characteristic two, `(x + y)^2 = x^2 + y^2` in `F₂⟦q⟧`. -/
theorem artTower_add_sq (x y : (ZMod 2)⟦X⟧) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  exact add_pow_char x y 2

/-- **Adjacent-index identity** (equation (B.3) of the article) at level `L = l + v + 1`
(modulus `2^{L+2}`): for odd `r` with `r + 1 = 2^{v+1} b`, `b` odd,
`θ_r θ_{r+2} = q^{4^v} (θ_{l,b}^{8·4^v} θ_1² + θ_{l,b+2^{l+1}}^{8·4^v} θ_{2^{L+1}-1}²)`. It is
`artTower_T_mul` with `(a, b) = (r + 1, -1)`, where the even-index factors are lower-level theta
series in `q^{4^{v+1}}`. -/
theorem artTower_theta_adj (l v : ℕ) {r b : ℤ} (hb : Odd b) (hr : r + 1 = 2 ^ (v + 1) * b) :
    thetaTowerLevelTheta (l + v + 1) r * thetaTowerLevelTheta (l + v + 1) (r + 2) =
      X ^ (4 ^ v) * (thetaTowerLevelTheta l b ^ (8 * 4 ^ v) *
          thetaTowerLevelTheta (l + v + 1) 1 ^ 2 +
        thetaTowerLevelTheta l (b + 2 ^ (l + 1)) ^ (8 * 4 ^ v) *
          thetaTowerLevelTheta (l + v + 1) (2 ^ (l + v + 2) - 1) ^ 2) := by
  have hm : (2 ^ (l + v + 2) : ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hG := artTower_T_mul hm (r + 1) (-1)
  have hM : 2 * 2 ^ (l + v + 2) = 2 ^ (l + v + 1 + 2) := by ring
  have hM' : 2 ^ (l + v + 1 + 2) = 2 ^ (v + 1) * 2 ^ (l + 2) := by ring
  rw [show r + 1 + -1 = r by ring, show r + 1 - -1 = r + 2 by ring, hM] at hG
  have hro : Odd r := by
    have : r = 2 * (2 ^ v * b - 1) + 1 := by rw [← add_sub_cancel_right r 1, hr]; ring
    exact ⟨_, this⟩
  have hr2 : Odd (r + 2) := hro.add_even even_two
  have hb2 : Odd (b + 2 ^ (l + 1)) := hb.add_even (Even.pow_of_ne_zero even_two (by omega))
  have hm1 : Odd (-1 + ((2 ^ (l + v + 2) : ℕ) : ℤ)) := by
    push_cast
    exact (odd_neg.mpr odd_one).add_even (Even.pow_of_ne_zero even_two (by omega))
  have hc : (2 ^ (v + 1) : ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hE : (2 ^ (v + 1)) ^ 2 = 2 ^ (2 * v + 2) := by ring
  have h1 : artTower_T (2 ^ (l + v + 1 + 2)) (r + 1) =
      (X * thetaTowerLevelTheta l b ^ 8) ^ (4 * 4 ^ v) := by
    rw [hM', show r + 1 = ((2 ^ (v + 1) : ℕ) : ℤ) * b by rw [hr]; push_cast; ring,
      artTower_T_scale hc, artTower_T_odd l hb,
      artTower_expand_two_pow' (2 * v + 2) _ _ _ hE]
    congr 1
    rw [hE, pow_add, pow_mul, mul_comm]
    norm_num
  have h2 : artTower_T (2 ^ (l + v + 1 + 2)) (r + 1 + ((2 ^ (l + v + 2) : ℕ) : ℤ)) =
      (X * thetaTowerLevelTheta l (b + 2 ^ (l + 1)) ^ 8) ^ (4 * 4 ^ v) := by
    rw [hM', show r + 1 + ((2 ^ (l + v + 2) : ℕ) : ℤ) = ((2 ^ (v + 1) : ℕ) : ℤ) *
        (b + 2 ^ (l + 1)) by rw [hr]; push_cast; ring,
      artTower_T_scale hc, artTower_T_odd l hb2,
      artTower_expand_two_pow' (2 * v + 2) _ _ _ hE]
    congr 1
    rw [hE, pow_add, pow_mul, mul_comm]
    norm_num
  have h3 : artTower_T (2 ^ (l + v + 1 + 2)) (-1) =
      X * thetaTowerLevelTheta (l + v + 1) 1 ^ 8 := by
    rw [artTower_T_congr_add (a' := 1) (by simp), artTower_T_odd _ odd_one]
  have h4 : artTower_T (2 ^ (l + v + 1 + 2)) (-1 + ((2 ^ (l + v + 2) : ℕ) : ℤ)) =
      X * thetaTowerLevelTheta (l + v + 1) (2 ^ (l + v + 2) - 1) ^ 8 := by
    rw [artTower_T_odd _ hm1]
    push_cast
    ring_nf
  rw [artTower_T_odd _ hro, artTower_T_odd _ hr2, h1, h2, h3, h4] at hG
  -- take eighth roots
  have h8 : ∀ x y : (ZMod 2)⟦X⟧, x ^ 8 = y ^ 8 → x = y := fun x y h ↦ by
    have e : ∀ z : (ZMod 2)⟦X⟧, z ^ 8 = ((z ^ 2) ^ 2) ^ 2 := fun z ↦ by ring
    rw [e, e] at h
    exact bulkModTwo_sq_injective _ _ (bulkModTwo_sq_injective _ _
      (bulkModTwo_sq_injective _ _ h))
  refine h8 _ _ ((mul_right_injective₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod 2)))) ?_)
  simp only
  rw [artTower_add_sq] at hG
  calc X ^ 2 * (thetaTowerLevelTheta (l + v + 1) r * thetaTowerLevelTheta (l + v + 1) (r + 2)) ^ 8
      = X * thetaTowerLevelTheta (l + v + 1) r ^ 8 *
          (X * thetaTowerLevelTheta (l + v + 1) (r + 2) ^ 8) := by ring
    _ = _ := hG
    _ = _ := by rw [mul_pow (X ^ 4 ^ v), artTower_add_pow_eight]; ring

/-! ## Theta ratios at a point -/

/-- `θ_{l,r}` depends only on `± r` modulo `2^{l+2}` (integer indices). -/
theorem artTower_theta_congr (l : ℕ) {r r' : ℤ}
    (h : (2 : ℤ) ^ (l + 2) ∣ r - r' ∨ (2 : ℤ) ^ (l + 2) ∣ r + r') :
    thetaTowerLevelTheta l r = thetaTowerLevelTheta l r' := by
  refine thetaTowerField_theta_congr _ ?_
  have hc : (((2 ^ (l + 2) : ℕ) : ℤ)) = (2 : ℤ) ^ (l + 2) := by push_cast; ring
  rcases h with h | h
  · left
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hc]
    rw [← dvd_neg, neg_sub]
    exact h
  · right
    rw [← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub, hc]
    rw [show -r' - r = -(r + r') by ring, dvd_neg]
    exact h

/-- Theta ratios inherit the index congruences of the theta series. -/
theorem artTower_U_congr (g : (ZMod 2)⟦X⟧) (l : ℕ) {r r' : ℤ}
    (h : (2 : ℤ) ^ (l + 2) ∣ r - r' ∨ (2 : ℤ) ^ (l + 2) ∣ r + r') :
    thetaTowerU g l r = thetaTowerU g l r' := by
  rw [thetaTowerU, thetaTowerU, artTower_theta_congr l h]

/-- Every odd index can be reduced to an odd representative `0 < ρ < 2^{l+1}`. -/
theorem artTower_U_rep (g : (ZMod 2)⟦X⟧) (l : ℕ) {r : ℤ} (hr : Odd r) :
    ∃ ρ ∈ thetaTowerOdd l, thetaTowerU g l r = thetaTowerU g l (ρ : ℤ) := by
  obtain ⟨ρ, hρ, hρlt, hdvd⟩ := thetaTowerSibling_rep ((2 : ℤ) ^ (l + 1)) r (by positivity)
    ⟨2 ^ l, by ring⟩ hr
  refine ⟨ρ, (thetaTowerField_mem_odd l ρ).mpr ⟨by exact_mod_cast hρlt, hρ⟩, ?_⟩
  refine artTower_U_congr g l ?_
  rw [show (2 : ℤ) ^ (l + 2) = 2 * 2 ^ (l + 1) by ring]
  exact hdvd

/-- Theta ratios of odd index do not vanish at a point `g ≠ 0` without constant term. -/
theorem artTower_U_ne_zero (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0) (l : ℕ)
    {r : ℤ} (hr : Odd r) : thetaTowerU g l r ≠ 0 := by
  obtain ⟨ρ, hρ, e⟩ := artTower_U_rep g l hr
  rw [e]
  exact thetaTowerField_U_ne_zero g hg hg0 l ρ hρ

/-- **Adjacent-index identity for theta ratios** at a point `g` without constant term, with
`Δ(g) = g Θ(g)⁸`: for odd `r` with `r + 1 = 2^{v+1} b`, `b` odd, at level `L = l + v + 1`,
`u_r u_{r+2} = Δ^{4^v} (u_{l,b}^{8·4^v} u_1² + u_{l,b+2^{l+1}}^{8·4^v} u_{2^{L+1}-1}²)`. -/
theorem artTower_U_adj (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l v : ℕ) {r b : ℤ}
    (hb : Odd b) (hr : r + 1 = 2 ^ (v + 1) * b) :
    thetaTowerU g (l + v + 1) r * thetaTowerU g (l + v + 1) (r + 2) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ v) *
        (thetaTowerU g l b ^ (8 * 4 ^ v) * thetaTowerU g (l + v + 1) 1 ^ 2 +
          thetaTowerU g l (b + 2 ^ (l + 1)) ^ (8 * 4 ^ v) *
            thetaTowerU g (l + v + 1) (2 ^ (l + v + 2) - 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hY : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero g hg _ (by
      rw [thetaTowerField_jacobi_constantCoeff]
      exact one_ne_zero)
  have h := congrArg φ (artTower_theta_adj l v hb hr)
  simp only [map_mul, map_add, map_pow] at h
  simp only [thetaTowerU, ← hφ, map_mul, map_pow]
  have hYk : φ thetaTowerJacobi ^ (8 * 4 ^ v) * (φ thetaTowerJacobi)⁻¹ ^ (8 * 4 ^ v) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hY, one_pow]
  field_simp
  linear_combination h - (φ X ^ 4 ^ v * (φ (thetaTowerLevelTheta l b) ^ (8 * 4 ^ v) *
    φ (thetaTowerLevelTheta (l + v + 1) 1) ^ 2 + φ (thetaTowerLevelTheta l (b + 2 ^ (l + 1))) ^
      (8 * 4 ^ v) * φ (thetaTowerLevelTheta (l + v + 1) (2 ^ (l + v + 2) - 1)) ^ 2)) * hYk

end Ising3D
