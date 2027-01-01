import Ising.PaperI.Isotropic.ThetaFields.Galois

/-!
# The theta tower over `𝔽₂(x)`: the theta basis

Appendix D.1 of the combined manuscript (proof of `prop:theta`): the `d = 2ⁿ` theta elements
`u_{n,r}`, `r = 1, 3, …, 2d - 1`, of the top level form a basis of the theta field over the base
field, at any point `g` for which the automorphisms `u_{l,r} ↦ u_{l,cr}` exist and the degree is `d`
(`combR_thetaX_basis_gen`). The induction uses the last involution `ι = σ_{1 + 2d}` of level
`n + 1`, which acts by `u_{n+1,r} ↦ u_{n+1,r} + u_{n,r}`: applying `ι - 1` to a relation among the
`u_{n+1,r}` gives a relation among the `u_{n,r}`, and the sibling sums
`u_{n+1,r} + u_{n+1,2^{n+2}-r} = u_{n,r}` finish the step. Applied to `g = q₀` (coordinate `x`)
and `g = s` (coordinate `z`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- The odd representatives of level `n + 1` are those of level `n` and their mirror images
`2^{n+2} - t`. -/
theorem combR_thetaX_odd_succ (n r : ℕ) : r ∈ thetaTowerOdd (n + 1) ↔
    r ∈ thetaTowerOdd n ∨ ∃ t ∈ thetaTowerOdd n, r = 2 ^ (n + 2) - t := by
  simp only [thetaTowerField_mem_odd]
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
  rw [show n + 2 = n + 1 + 1 by ring, h2]
  constructor
  · rintro ⟨hlt, k, rfl⟩
    rcases Nat.lt_or_ge (2 * k + 1) (2 ^ (n + 1)) with h | h
    · exact Or.inl ⟨h, k, rfl⟩
    · have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      refine Or.inr ⟨2 * 2 ^ (n + 1) - (2 * k + 1), ⟨by omega, 2 * 2 ^ n - k - 1, by omega⟩,
        by omega⟩
  · rintro (⟨hlt, ho⟩ | ⟨t, ⟨hlt, k, rfl⟩, rfl⟩)
    · exact ⟨by omega, ho⟩
    · have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      exact ⟨by omega, 2 * 2 ^ n - k - 1, by omega⟩

/-- Sums over the odd representatives of level `n + 1`, grouped into sibling pairs. -/
theorem combR_thetaX_odd_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ r ∈ thetaTowerOdd (n + 1), f r =
      ∑ t ∈ thetaTowerOdd n, (f t + f (2 ^ (n + 2) - t)) := by
  have hP : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hunion : thetaTowerOdd (n + 1) =
      thetaTowerOdd n ∪ (thetaTowerOdd n).image (fun t ↦ 2 ^ (n + 2) - t) := by
    ext r
    rw [combR_thetaX_odd_succ, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, rfl⟩
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, rfl⟩
  have hdisj : Disjoint (thetaTowerOdd n) ((thetaTowerOdd n).image (fun t ↦ 2 ^ (n + 2) - t)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr'
    have h1 := ((thetaTowerField_mem_odd n _).mp hr).1
    have h2 := ((thetaTowerField_mem_odd n t).mp ht).1
    omega
  have hinj : Set.InjOn (fun t ↦ 2 ^ (n + 2) - t) (thetaTowerOdd n : Set ℕ) := by
    intro t ht t' ht' h
    have h1 := ((thetaTowerField_mem_odd n t).mp ht).1
    have h2 := ((thetaTowerField_mem_odd n t').mp ht').1
    simp only at h
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_add_distrib]

/-- Theta elements of level `l` and any index lie in the theta field of level `l`. -/
theorem combR_thetaX_U_mem_gen (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l : ℕ) (r : ℤ) :
    thetaTowerU g l r ∈ thetaTowerField g l := by
  rcases Int.even_or_odd r with he | ho
  · rw [combG_U_even g hg l he]
    exact zero_mem _
  · obtain ⟨ρ, hρ, e⟩ := artTower_U_rep g l ho
    rw [e]
    exact IntermediateField.subset_adjoin _ _ ⟨l, le_rfl, ρ, hρ, rfl⟩

/-- The involution `σ_{1 + 2^{n+2}}` acts on level `n + 1` by `u_{n+1,r} ↦ u_{n+1,r} + u_{n,r}`. -/
theorem combR_thetaX_twist (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) {r : ℤ}
    (hr : Odd r) :
    thetaTowerU g (n + 1) ((1 + 2 ^ (n + 2)) * r) =
      thetaTowerU g (n + 1) r + thetaTowerU g n r := by
  rw [← artTower_U_twist g hg n r]
  refine artTower_U_congr g (n + 1) (Or.inl ?_)
  obtain ⟨k, rfl⟩ := hr
  exact ⟨k, by ring⟩

/-- **Linear independence of the theta elements** (Appendix D.1, induction with the last
involution): a relation `Σ_r a_r u_{n,r} = 0` over the odd representatives is trivial. -/
theorem combR_thetaX_indep_aux (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (haut : ∀ n : ℕ, ∃ σ : thetaTowerField g (n + 1) ≃ₐ[𝔽] thetaTowerField g (n + 1),
      ∀ l ≤ n + 1, ∀ r : ℤ,
        artTower_ext σ (thetaTowerU g l r) = thetaTowerU g l ((1 + 2 ^ (n + 2)) * r))
    (n : ℕ) : ∀ a : ℕ → 𝔽, ∑ r ∈ thetaTowerOdd n, a r • thetaTowerU g n (r : ℤ) = 0 →
      ∀ r ∈ thetaTowerOdd n, a r = 0 := by
  have hchar : CharP 𝔽 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) 𝔽).injective 2
  induction n with
  | zero =>
    intro a h r hr
    have hodd : thetaTowerOdd 0 = {1} := by decide
    rw [hodd, Finset.sum_singleton, thetaTowerField_U_zero g hg, Algebra.smul_def, mul_one,
      map_eq_zero_iff _ (algebraMap 𝔽 Ω).injective] at h
    rw [hodd, Finset.mem_singleton] at hr
    rw [hr]
    exact h
  | succ n ih =>
    intro a h
    obtain ⟨σ, hσ⟩ := haut n
    have hmem : ∀ l ≤ n + 1, ∀ r : ℤ, thetaTowerU g l r ∈ thetaTowerField g (n + 1) :=
      fun l hl r ↦ thetaTower_mono g hl (combR_thetaX_U_mem_gen g hg l r)
    have hodd : ∀ r ∈ thetaTowerOdd (n + 1), Odd (r : ℤ) := fun r hr ↦
      (Int.odd_natCast r).mpr ((thetaTowerField_mem_odd _ r).mp hr).2
    -- apply `ι - 1`
    have h1 : ∑ r ∈ thetaTowerOdd (n + 1), a r • thetaTowerU g n (r : ℤ) = 0 := by
      have e := congrArg (artTower_ext σ) h
      rw [artTower_ext_sum σ _ _ fun r _ ↦ by
          rw [Algebra.smul_def]
          exact mul_mem (IntermediateField.algebraMap_mem _ _) (hmem _ le_rfl _),
        artTower_ext_zero] at e
      have e' : ∑ r ∈ thetaTowerOdd (n + 1),
          artTower_ext σ (a r • thetaTowerU g (n + 1) (r : ℤ)) =
            ∑ r ∈ thetaTowerOdd (n + 1), a r • thetaTowerU g (n + 1) (r : ℤ) +
              ∑ r ∈ thetaTowerOdd (n + 1), a r • thetaTowerU g n (r : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [artTower_ext_smul σ _ (hmem _ le_rfl _), hσ _ le_rfl,
          combR_thetaX_twist g hg n (hodd r hr), smul_add]
      rw [e', h, zero_add] at e
      exact e
    -- the mirror images at level `n`
    have hmir : ∀ t ∈ thetaTowerOdd n,
        thetaTowerU g n (((2 ^ (n + 2) - t : ℕ)) : ℤ) = thetaTowerU g n (t : ℤ) := by
      intro t ht
      have hle : t ≤ 2 ^ (n + 2) := by
        have := ((thetaTowerField_mem_odd n t).mp ht).1
        have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
        omega
      refine artTower_U_congr g n (Or.inr ⟨1, ?_⟩)
      push_cast [hle]
      ring
    rw [combR_thetaX_odd_sum] at h1
    have h2 : ∑ t ∈ thetaTowerOdd n, (a t + a (2 ^ (n + 2) - t)) • thetaTowerU g n (t : ℤ) = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hmir t ht, add_smul]
    have hpair := ih _ h2
    have hsym : ∀ t ∈ thetaTowerOdd n, a (2 ^ (n + 2) - t) = a t := fun t ht ↦ by
      have := hpair t ht
      rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at this
      exact this.symm
    -- the sibling sums
    have hsib : ∀ t ∈ thetaTowerOdd n, thetaTowerU g (n + 1) (t : ℤ) +
        thetaTowerU g (n + 1) (((2 ^ (n + 2) - t : ℕ)) : ℤ) = thetaTowerU g n (t : ℤ) := by
      intro t ht
      have hle : t ≤ 2 ^ (n + 2) := by
        have := ((thetaTowerField_mem_odd n t).mp ht).1
        have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
        omega
      rw [← artTower_U_sibling g hg n t]
      push_cast [hle]
      rfl
    rw [combR_thetaX_odd_sum] at h
    have h3 : ∑ t ∈ thetaTowerOdd n, a t • thetaTowerU g n (t : ℤ) = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hsym t ht, ← smul_add, hsib t ht]
    have hzero := ih a h3
    intro r hr
    rcases (combR_thetaX_odd_succ n r).mp hr with hr' | ⟨t, ht, rfl⟩
    · exact hzero r hr'
    · rw [hsym t ht]
      exact hzero t ht

/-- **The theta basis** at a point `g`: given the automorphisms `σ_{1 + 2^{n+2}}` and
`[L_n : F] = 2ⁿ`, the elements `u_{n,r}`, `r` odd, `0 < r < 2^{n+1}`, are linearly independent
and span `L_n`. -/
theorem combR_thetaX_basis_gen (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0)
    (haut : ∀ n : ℕ, ∃ σ : thetaTowerField g (n + 1) ≃ₐ[𝔽] thetaTowerField g (n + 1),
      ∀ l ≤ n + 1, ∀ r : ℤ,
        artTower_ext σ (thetaTowerU g l r) = thetaTowerU g l ((1 + 2 ^ (n + 2)) * r))
    (n : ℕ) (hfin : Module.finrank 𝔽 (thetaTowerField g n) = 2 ^ n) :
    LinearIndependent 𝔽 (fun r : thetaTowerOdd n ↦ thetaTowerU g n ((r : ℕ) : ℤ)) ∧
      ∀ t ∈ thetaTowerField g n, t ∈ Submodule.span 𝔽
        (Set.range fun r : thetaTowerOdd n ↦ thetaTowerU g n ((r : ℕ) : ℤ)) := by
  classical
  have hli : LinearIndependent 𝔽 (fun r : thetaTowerOdd n ↦ thetaTowerU g n ((r : ℕ) : ℤ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    set a : ℕ → 𝔽 := fun r ↦ if h : r ∈ thetaTowerOdd n then c ⟨r, h⟩ else 0 with ha
    have hsum : ∑ r ∈ thetaTowerOdd n, a r • thetaTowerU g n (r : ℤ) = 0 := by
      rw [← hc, ← Finset.sum_coe_sort (thetaTowerOdd n)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ha, j.2, ↓reduceDIte]
    have := combR_thetaX_indep_aux g hg haut n a hsum i i.2
    simpa only [ha, i.2, ↓reduceDIte] using this
  refine ⟨hli, fun t ht ↦ ?_⟩
  set W := Submodule.span 𝔽 (Set.range fun r : thetaTowerOdd n ↦ thetaTowerU g n ((r : ℕ) : ℤ))
  have h1 : W ≤ Subalgebra.toSubmodule (thetaTowerField g n).toSubalgebra := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact combR_thetaX_U_mem_gen g hg n _
  have h2 := finrank_span_eq_card hli
  rw [Fintype.card_coe, artTowerC4_odd_card] at h2
  have h3 : Module.finrank 𝔽
      (Subalgebra.toSubmodule (thetaTowerField g n).toSubalgebra) = 2 ^ n := by
    rw [Subalgebra.finrank_toSubmodule, IntermediateField.finrank_eq_finrank_subalgebra, hfin]
  have : FiniteDimensional 𝔽 (Subalgebra.toSubmodule (thetaTowerField g n).toSubalgebra) :=
    Module.finite_of_finrank_pos (by rw [h3]; positivity)
  have heq := Submodule.eq_of_le_of_finrank_eq h1 (h2.trans h3.symm)
  rw [heq]
  exact ht

/-- The involutions in the coordinate `x`. -/
theorem combR_thetaX_haut_x (n : ℕ) :
    ∃ σ : thetaTowerField combI2_q0 (n + 1) ≃ₐ[𝔽] thetaTowerField combI2_q0 (n + 1),
      ∀ l ≤ n + 1, ∀ r : ℤ, artTower_ext σ (thetaTowerU combI2_q0 l r) =
        thetaTowerU combI2_q0 l ((1 + 2 ^ (n + 2)) * r) := by
  have hc : Odd ((1 : ℤ) + 2 ^ (n + 2)) :=
    odd_one.add_even (Even.pow_of_ne_zero even_two (by omega))
  obtain ⟨τ, hτ, -⟩ := combR_thetaX_exists_aut hc (n + 1)
  exact ⟨τ, hτ⟩

/-- The involutions in the coordinate `z`. -/
theorem combR_thetaX_haut_z (n : ℕ) :
    ∃ σ : thetaTowerField modTwoS (n + 1) ≃ₐ[𝔽] thetaTowerField modTwoS (n + 1),
      ∀ l ≤ n + 1, ∀ r : ℤ, artTower_ext σ (thetaTowerU modTwoS l r) =
        thetaTowerU modTwoS l ((1 + 2 ^ (n + 2)) * r) :=
  combG_exists_aut (odd_one.add_even (Even.pow_of_ne_zero even_two (by omega))) (n + 1)

end Ising3D
