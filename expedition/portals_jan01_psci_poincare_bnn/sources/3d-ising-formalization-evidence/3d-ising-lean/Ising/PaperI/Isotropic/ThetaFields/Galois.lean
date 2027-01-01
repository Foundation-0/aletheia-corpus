import Ising.PaperI.Isotropic.ThetaFields.Deg

/-!
# The theta tower over `𝔽₂(x)`: Galois group

Automorphisms of `K_d = thetaTowerField combI2_q0 n` over `F₂(x)` (`d = 2ⁿ`) are obtained from the
library's automorphisms of `L_n = thetaTowerField modTwoS n` over `F₂(z)` through the injective
substitution `Ψ : f(x) ↦ f(β(z))` (`CombRThetaXSubst.lean`): if `σ` acts on `L_n` by
`u_{l,r}(s) ↦ u_{l,cr}(s)`, then `σ(Ψ(K_d)) ⊆ Ψ(K_d)` (`combR_thetaX_image`), and
`Ψ⁻¹ ∘ σ ∘ Ψ` is an automorphism of `K_d/F₂(x)` acting by `u_{l,r}(q₀) ↦ u_{l,cr}(q₀)`
(`combR_thetaX_exists_aut`). Consequences:

* `|Aut(K_d/F₂(x))| = d = [K_d : F₂(x)]`, so `K_d/F₂(x)` is Galois (`combR_thetaX_card`,
  `combR_thetaX_isGalois`), and every automorphism is one of the transferred ones
  (`combR_thetaX_galMap_bijective`);
* the automorphism acting by `5` has order `d`, so the Galois group is cyclic
  (`combR_thetaX_isCyclic`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## Transfer of automorphisms along `Ψ` -/

section Transfer

variable (n : ℕ) (σ : thetaTowerField modTwoS n ≃ₐ[𝔽] thetaTowerField modTwoS n)

/-- **`σ(Ψ(K_d)) ⊆ Ψ(K_d)`** for an automorphism `σ` of `L_n` acting on the theta elements by an
index multiplication `r ↦ c r`. -/
theorem combR_thetaX_image (c : ℤ) (hσ : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext σ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r))
    {k : Ω} (hk : k ∈ thetaTowerField combI2_q0 n) :
    ∃ k' ∈ thetaTowerField combI2_q0 n,
      artTower_ext σ (combR_thetaX_Psi k) = combR_thetaX_Psi k' := by
  have hP : ∀ {y : Ω}, y ∈ thetaTowerField combI2_q0 n →
      combR_thetaX_Psi y ∈ thetaTowerField modTwoS n := fun hy ↦ combR_thetaX_Psi_mem n hy
  rw [thetaTowerField] at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, hl, r, -, rfl⟩ := hx
    exact ⟨_, thetaTower_mono combI2_q0 hl (combR_thetaX_U_mem l (c * r)),
      by rw [combR_thetaX_Psi_U, hσ l hl, combR_thetaX_Psi_U]⟩
  | algebraMap r =>
    obtain ⟨r', hr'⟩ := combR_thetaX_Psi_alg r
    exact ⟨_, IntermediateField.algebraMap_mem _ r, by rw [hr', artTower_ext_algebraMap]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨x', hx', ex⟩ := ihx
    obtain ⟨y', hy', ey⟩ := ihy
    exact ⟨x' + y', add_mem hx' hy', by
      rw [map_add, artTower_ext_add σ (hP hx) (hP hy), ex, ey, map_add]⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨x', hx', ex⟩ := ihx
    obtain ⟨y', hy', ey⟩ := ihy
    exact ⟨x' * y', mul_mem hx' hy', by
      rw [map_mul, artTower_ext_mul σ (hP hx) (hP hy), ex, ey, map_mul]⟩
  | inv x hx ih =>
    obtain ⟨x', hx', ex⟩ := ih
    refine ⟨x'⁻¹, inv_mem hx', ?_⟩
    rw [map_inv₀, ← one_div, artTower_ext_div σ (one_mem _) (hP hx), combG_ext_one, ex,
      map_inv₀, one_div]

/-- The transferred map `Ψ⁻¹ ∘ σ ∘ Ψ` (a function on `F₂((x))`). -/
noncomputable def combR_thetaX_tr (k : Ω) : Ω :=
  Function.invFun combR_thetaX_Psi (artTower_ext σ (combR_thetaX_Psi k))

/-- The transferred map maps `K_d` to `K_d`, and `Ψ ∘ tr = σ ∘ Ψ` on `K_d`. -/
theorem combR_thetaX_tr_spec (c : ℤ) (hσ : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext σ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r)) {k : Ω}
    (hk : k ∈ thetaTowerField combI2_q0 n) :
    combR_thetaX_tr n σ k ∈ thetaTowerField combI2_q0 n ∧
      combR_thetaX_Psi (combR_thetaX_tr n σ k) = artTower_ext σ (combR_thetaX_Psi k) := by
  obtain ⟨k', hk', e⟩ := combR_thetaX_image n σ c hσ hk
  have h : combR_thetaX_tr n σ k = k' := by
    rw [combR_thetaX_tr, e]
    exact Function.leftInverse_invFun combR_thetaX_Psi_injective k'
  rw [h, e]
  exact ⟨hk', rfl⟩

/-- The transferred map as an `F₂(x)`-algebra endomorphism of `K_d`. -/
noncomputable def combR_thetaX_trHom (c : ℤ) (hσ : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext σ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r)) :
    thetaTowerField combI2_q0 n →ₐ[𝔽] thetaTowerField combI2_q0 n where
  toFun k := ⟨combR_thetaX_tr n σ k, (combR_thetaX_tr_spec n σ c hσ k.2).1⟩
  map_one' := by
    refine Subtype.ext (combR_thetaX_Psi_injective ?_)
    show combR_thetaX_Psi (combR_thetaX_tr n σ 1) = combR_thetaX_Psi 1
    rw [(combR_thetaX_tr_spec n σ c hσ (one_mem _)).2, map_one, combG_ext_one]
  map_mul' x y := by
    refine Subtype.ext (combR_thetaX_Psi_injective ?_)
    show combR_thetaX_Psi (combR_thetaX_tr n σ (x * y)) =
      combR_thetaX_Psi (combR_thetaX_tr n σ x * combR_thetaX_tr n σ y)
    rw [(combR_thetaX_tr_spec n σ c hσ (mul_mem x.2 y.2)).2, map_mul, map_mul,
      (combR_thetaX_tr_spec n σ c hσ x.2).2, (combR_thetaX_tr_spec n σ c hσ y.2).2,
      artTower_ext_mul σ (combR_thetaX_Psi_mem n x.2) (combR_thetaX_Psi_mem n y.2)]
  map_zero' := by
    refine Subtype.ext (combR_thetaX_Psi_injective ?_)
    show combR_thetaX_Psi (combR_thetaX_tr n σ 0) = combR_thetaX_Psi 0
    rw [(combR_thetaX_tr_spec n σ c hσ (zero_mem _)).2, map_zero, artTower_ext_zero]
  map_add' x y := by
    refine Subtype.ext (combR_thetaX_Psi_injective ?_)
    show combR_thetaX_Psi (combR_thetaX_tr n σ (x + y)) =
      combR_thetaX_Psi (combR_thetaX_tr n σ x + combR_thetaX_tr n σ y)
    rw [(combR_thetaX_tr_spec n σ c hσ (add_mem x.2 y.2)).2, map_add, map_add,
      (combR_thetaX_tr_spec n σ c hσ x.2).2, (combR_thetaX_tr_spec n σ c hσ y.2).2,
      artTower_ext_add σ (combR_thetaX_Psi_mem n x.2) (combR_thetaX_Psi_mem n y.2)]
  commutes' r := by
    refine Subtype.ext (combR_thetaX_Psi_injective ?_)
    show combR_thetaX_Psi (combR_thetaX_tr n σ (algebraMap 𝔽 Ω r)) =
      combR_thetaX_Psi (algebraMap 𝔽 Ω r)
    rw [(combR_thetaX_tr_spec n σ c hσ (IntermediateField.algebraMap_mem _ r)).2]
    obtain ⟨r', hr'⟩ := combR_thetaX_Psi_alg r
    rw [hr', artTower_ext_algebraMap]

/-- The transferred automorphism `Ψ⁻¹ ∘ σ ∘ Ψ` of `K_d/F₂(x)`. -/
noncomputable def combR_thetaX_trEquiv (c : ℤ) (hσ : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext σ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r)) :
    thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n :=
  AlgEquiv.ofBijective (combR_thetaX_trHom n σ c hσ) (Algebra.IsAlgebraic.algHom_bijective _)

/-- `Ψ ∘ τ = σ ∘ Ψ` on `K_d` for the transferred automorphism `τ`. -/
theorem combR_thetaX_trEquiv_Psi (c : ℤ) (hσ : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext σ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r)) {k : Ω}
    (hk : k ∈ thetaTowerField combI2_q0 n) :
    combR_thetaX_Psi (artTower_ext (combR_thetaX_trEquiv n σ c hσ) k) =
      artTower_ext σ (combR_thetaX_Psi k) := by
  rw [artTower_ext_apply _ hk]
  exact (combR_thetaX_tr_spec n σ c hσ hk).2

/-- The transferred automorphism acts by `u_{l,r}(q₀) ↦ u_{l,cr}(q₀)`. -/
theorem combR_thetaX_trEquiv_U (c : ℤ) (hσ : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext σ (thetaTowerU modTwoS l r) = thetaTowerU modTwoS l (c * r)) {l : ℕ}
    (hl : l ≤ n) (r : ℤ) :
    artTower_ext (combR_thetaX_trEquiv n σ c hσ) (thetaTowerU combI2_q0 l r) =
      thetaTowerU combI2_q0 l (c * r) := by
  have hm : thetaTowerU combI2_q0 l r ∈ thetaTowerField combI2_q0 n :=
    thetaTower_mono combI2_q0 hl (combR_thetaX_U_mem l r)
  apply combR_thetaX_Psi_injective
  rw [combR_thetaX_trEquiv_Psi n σ c hσ hm, combR_thetaX_Psi_U, hσ l hl, combR_thetaX_Psi_U]

end Transfer

/-! ## The automorphisms `σ_c` of `K_d` -/

/-- **The automorphisms of `K_d/F₂(x)`**: for every odd `c` there is an automorphism acting by
`u_{l,r}(q₀) ↦ u_{l,cr}(q₀)` (`l ≤ n`), compatible through `Ψ` with an automorphism of `L_n`. -/
theorem combR_thetaX_exists_aut {c : ℤ} (hc : Odd c) (n : ℕ) :
    ∃ τ : thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n,
      (∀ l ≤ n, ∀ r : ℤ,
        artTower_ext τ (thetaTowerU combI2_q0 l r) = thetaTowerU combI2_q0 l (c * r)) ∧
      ∃ σ : thetaTowerField modTwoS n ≃ₐ[𝔽] thetaTowerField modTwoS n,
        ∀ k ∈ thetaTowerField combI2_q0 n,
          combR_thetaX_Psi (artTower_ext τ k) = artTower_ext σ (combR_thetaX_Psi k) := by
  obtain ⟨σ, hσ⟩ := combG_exists_aut hc n
  exact ⟨combR_thetaX_trEquiv n σ c hσ, fun l hl r ↦ combR_thetaX_trEquiv_U n σ c hσ hl r, σ,
    fun k hk ↦ combR_thetaX_trEquiv_Psi n σ c hσ hk⟩

/-- Two automorphisms of `K_d` agreeing on the theta elements of all levels `l ≤ n` are equal. -/
theorem combR_thetaX_aut_ext {n : ℕ}
    {σ τ : thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n}
    (h : ∀ l ≤ n, ∀ r ∈ thetaTowerOdd l,
      artTower_ext σ (thetaTowerU combI2_q0 l r) = artTower_ext τ (thetaTowerU combI2_q0 l r)) :
    σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.adjoin_algHom_ext (F := 𝔽) (s := thetaTowerGens combI2_q0 n) ?_
  rintro _ ⟨l, hl, r, hr, rfl⟩
  have hx : thetaTowerU combI2_q0 l r ∈ thetaTowerField combI2_q0 n :=
    IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩
  have e := h l hl r hr
  rw [artTower_ext_apply _ hx, artTower_ext_apply _ hx] at e
  exact Subtype.ext e

/-- Odd representatives are odd integers. -/
theorem combR_thetaX_odd_of_mem {n r : ℕ} (h : r ∈ thetaTowerOdd n) : Odd (r : ℤ) :=
  (Int.odd_natCast r).mpr ((thetaTowerField_mem_odd n r).mp h).2

/-- The automorphism `σ_c` of `K_d` for an odd representative `c` of level `n`. -/
noncomputable def combR_thetaX_galMap (n : ℕ) (c : thetaTowerOdd n) :
    thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n :=
  Classical.choose (combR_thetaX_exists_aut (combR_thetaX_odd_of_mem c.2) n)

/-- The defining properties of `σ_c`. -/
theorem combR_thetaX_galMap_spec (n : ℕ) (c : thetaTowerOdd n) :
    (∀ l ≤ n, ∀ r : ℤ, artTower_ext (combR_thetaX_galMap n c) (thetaTowerU combI2_q0 l r) =
        thetaTowerU combI2_q0 l ((c : ℕ) * r)) ∧
      ∃ σ : thetaTowerField modTwoS n ≃ₐ[𝔽] thetaTowerField modTwoS n,
        ∀ k ∈ thetaTowerField combI2_q0 n, combR_thetaX_Psi
          (artTower_ext (combR_thetaX_galMap n c) k) = artTower_ext σ (combR_thetaX_Psi k) :=
  Classical.choose_spec (combR_thetaX_exists_aut (combR_thetaX_odd_of_mem c.2) n)

/-- The automorphisms `σ_c` are pairwise distinct (`σ_c(u_{n,1}) = u_{n,c}`). -/
theorem combR_thetaX_galMap_injective (n : ℕ) : Function.Injective (combR_thetaX_galMap n) := by
  intro c c' h
  have e1 := (combR_thetaX_galMap_spec n c).1 n le_rfl 1
  have e2 := (combR_thetaX_galMap_spec n c').1 n le_rfl 1
  rw [h, e2, mul_one, mul_one] at e1
  exact Subtype.ext (combR_thetaX_U_inj n c'.2 c.2 e1).symm

/-- **`|Aut(K_d/F₂(x))| = d`.** -/
theorem combR_thetaX_card (n : ℕ) :
    Nat.card (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) = 2 ^ n := by
  have hle : Nat.card (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, ← combR_thetaX_finrank n]
    exact AlgEquiv.card_le
  have hge : 2 ^ n ≤ Nat.card (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) := by
    have := Nat.card_le_card_of_injective _ (combR_thetaX_galMap_injective n)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe, artTowerC4_odd_card] at this
  omega

/-- **`K_d/F₂(x)` is Galois.** -/
theorem combR_thetaX_isGalois (n : ℕ) : IsGalois 𝔽 (thetaTowerField combI2_q0 n) :=
  IsGalois.of_card_aut_eq_finrank _ _ (by rw [combR_thetaX_card, combR_thetaX_finrank])

/-- Every automorphism of `K_d/F₂(x)` is one of the `σ_c`. -/
theorem combR_thetaX_galMap_bijective (n : ℕ) : Function.Bijective (combR_thetaX_galMap n) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨combR_thetaX_galMap_injective n, ?_⟩
  rw [combR_thetaX_card, Nat.card_eq_fintype_card, Fintype.card_coe, artTowerC4_odd_card]

/-! ## Cyclicity -/

/-- The automorphism `σ_5`. -/
noncomputable def combR_thetaX_tau (n : ℕ) :
    thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n :=
  Classical.choose (combR_thetaX_exists_aut (c := 5) ⟨2, by norm_num⟩ n)

/-- `σ_5^k` acts by `u_{l,r} ↦ u_{l,5^k r}`. -/
theorem combR_thetaX_tau_pow (n k : ℕ) {l : ℕ} (hl : l ≤ n) (r : ℤ) :
    artTower_ext (combR_thetaX_tau n ^ k) (thetaTowerU combI2_q0 l r) =
      thetaTowerU combI2_q0 l (5 ^ k * r) := by
  have hspec := (Classical.choose_spec (combR_thetaX_exists_aut (c := 5) ⟨2, by norm_num⟩ n)).1
  induction k generalizing r with
  | zero => rw [pow_zero, pow_zero, one_mul, combG_ext_one_aut]
  | succ k ih =>
    rw [pow_succ, combG_ext_mul _ _ (thetaTower_mono combI2_q0 hl (combR_thetaX_U_mem l r))]
    have h5 : artTower_ext (combR_thetaX_tau n) (thetaTowerU combI2_q0 l r) =
        thetaTowerU combI2_q0 l (5 * r) := hspec l hl r
    rw [h5, ih, pow_succ, mul_assoc]

/-- `σ_5` has order `2ⁿ`. -/
theorem combR_thetaX_tau_orderOf (n : ℕ) : orderOf (combR_thetaX_tau n) = 2 ^ n := by
  have hq0 := combI2_q0_spec.1
  have hfix : combR_thetaX_tau n ^ 2 ^ n = 1 := by
    refine combR_thetaX_aut_ext fun l hl r _ ↦ ?_
    rw [combR_thetaX_tau_pow n _ hl, combG_ext_one_aut]
    obtain ⟨m, hm⟩ := combG_five_pow n
    refine artTower_U_congr combI2_q0 l (Or.inl ?_)
    have h1 : (2 : ℤ) ^ (l + 2) ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (by omega)
    refine h1.trans ⟨(2 * m + 1) * r, ?_⟩
    rw [hm]
    ring
  rcases n with _ | k
  · rw [pow_zero, orderOf_eq_one_iff]
    rwa [pow_zero, pow_one] at hfix
  · refine orderOf_eq_prime_pow (p := 2) ?_ hfix
    intro h
    have e := combR_thetaX_tau_pow (k + 1) (2 ^ k) (le_refl (k + 1)) 1
    rw [h, combG_ext_one_aut, mul_one] at e
    obtain ⟨m, hm⟩ := combG_five_pow k
    have e2 : thetaTowerU combI2_q0 (k + 1) ((5 : ℤ) ^ 2 ^ k) =
        thetaTowerU combI2_q0 (k + 1) (1 + 2 ^ (k + 2)) :=
      artTower_U_congr combI2_q0 (k + 1) (Or.inl ⟨m, by rw [hm]; ring⟩)
    rw [e2, artTower_U_twist combI2_q0 hq0 k 1] at e
    exact (combI2_U_int k odd_one).2.1 (by linear_combination -e)

/-- **The Galois group of `K_d/F₂(x)` is cyclic.** -/
theorem combR_thetaX_isCyclic (n : ℕ) :
    IsCyclic (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) :=
  isCyclic_of_orderOf_eq_card _ ((combR_thetaX_tau_orderOf n).trans (combR_thetaX_card n).symm)

end Ising3D
