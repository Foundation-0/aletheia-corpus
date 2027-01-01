import Ising.Shared.Pressure.Convergence.AnisoGasDefs

/-!
# The total weight of closed coded walks
-/

namespace Ising3D

/-- Two-sided geometric sums: `∑_{n ∈ S} b ^ |n| ≤ (1 + b) / (1 - b)` for `0 ≤ b < 1`. -/
theorem sum_pow_natAbs_le (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (S : Finset ℤ) :
    ∑ n ∈ S, b ^ n.natAbs ≤ (1 + b) / (1 - b) := by
  have h1 : HasSum (fun n : ℕ ↦ b ^ ((n : ℤ).natAbs)) (1 - b)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one hb0 hb1
  have h2 : HasSum (fun n : ℕ ↦ b ^ ((-((n : ℤ) + 1)).natAbs)) (b * (1 - b)⁻¹) := by
    convert (hasSum_geometric_of_lt_one hb0 hb1).mul_left b using 1
    funext n
    rw [Int.natAbs_neg, show ((n : ℤ) + 1).natAbs = n + 1 by omega, pow_succ']
  have h := sum_le_hasSum S (fun n _ ↦ pow_nonneg hb0 _) (HasSum.of_nat_of_neg_add_one h1 h2)
  have hb : (1 - b) ≠ 0 := by linarith
  calc ∑ n ∈ S, b ^ n.natAbs ≤ (1 - b)⁻¹ + b * (1 - b)⁻¹ := h
    _ = (1 + b) / (1 - b) := by field_simp

/-- A convolution of two-sided geometric weights:
`∑_{n ∈ S} b ^ |n| * b ^ |s - n| ≤ (1 + b²) / (1 - b²)` for `0 ≤ b < 1`. -/
theorem sum_pow_natAbs_mul_pow_natAbs_sub_le (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (s : ℤ)
    (S : Finset ℤ) :
    ∑ n ∈ S, b ^ n.natAbs * b ^ (s - n).natAbs ≤ (1 + b ^ 2) / (1 - b ^ 2) := by
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hA := sum_pow_natAbs_le (b ^ 2) (sq_nonneg b) hb2 S
  have hB : ∑ n ∈ S, (b ^ 2) ^ (s - n).natAbs ≤ (1 + b ^ 2) / (1 - b ^ 2) := by
    rw [← Finset.sum_image (f := fun m : ℤ ↦ (b ^ 2) ^ m.natAbs) (g := fun n ↦ s - n)
      (fun x _ y _ h ↦ sub_right_injective h)]
    exact sum_pow_natAbs_le _ (sq_nonneg b) hb2 _
  have e : ∀ k : ℕ, (b ^ 2) ^ k = (b ^ k) ^ 2 := fun k ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm]
  calc ∑ n ∈ S, b ^ n.natAbs * b ^ (s - n).natAbs
      ≤ ∑ n ∈ S, ((b ^ 2) ^ n.natAbs + (b ^ 2) ^ (s - n).natAbs) / 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [e, e]
        nlinarith [sq_nonneg (b ^ n.natAbs - b ^ (s - n).natAbs)]
    _ = (∑ n ∈ S, (b ^ 2) ^ n.natAbs + ∑ n ∈ S, (b ^ 2) ^ (s - n).natAbs) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ _ := by linarith

/-- An axis other than `σ 0` is `σ 1` or `σ 2`. -/
theorem eq_or_eq_of_ne_perm_zero (σ : Equiv.Perm (Fin 3)) (d : Fin 3) (hd : d ≠ σ 0) :
    d = σ 1 ∨ d = σ 2 := by
  obtain ⟨i, rfl⟩ := σ.surjective d
  fin_cases i
  · exact absurd rfl hd
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The displacement of a step determines the step. -/
theorem stepVec_injective : Function.Injective stepVec := by
  decide

/-- The block weight `walkRho σ β` is nonnegative. -/
theorem walkRho_nonneg (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) (hβ : ∀ d, 0 ≤ β d)
    (h0 : β (σ 0) < 1) : 0 ≤ walkRho σ β := by
  unfold walkRho
  have := hβ (σ 0)
  have := hβ (σ 1)
  have := hβ (σ 2)
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)

/-- The total weight of a finite set of blocks (a step off the strong axis `σ 0`, then a run
along it) is at most `walkRho σ β`. -/
theorem sum_blockWeight_le (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) (hβ : ∀ d, 0 ≤ β d)
    (h0 : β (σ 0) < 1) (B : Finset ((Fin 3 × Bool) × ℤ)) (hB : ∀ p ∈ B, p.1.1 ≠ σ 0) :
    ∑ p ∈ B, β p.1.1 * β (σ 0) ^ p.2.natAbs ≤ walkRho σ β := by
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hsub : B ⊆ (({σ 1, σ 2} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset Bool)) ×ˢ
      B.image Prod.snd := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true, Finset.mem_image]
    exact ⟨eq_or_eq_of_ne_perm_zero σ _ (hB p hp), p, hp, rfl⟩
  have hS := sum_pow_natAbs_le (β (σ 0)) (hβ _) h0 (B.image Prod.snd)
  calc ∑ p ∈ B, β p.1.1 * β (σ 0) ^ p.2.natAbs
      ≤ ∑ p ∈ (({σ 1, σ 2} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset Bool)) ×ˢ
          B.image Prod.snd, β p.1.1 * β (σ 0) ^ p.2.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (hβ _) (pow_nonneg (hβ _) _)
    _ = (∑ t ∈ ({σ 1, σ 2} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset Bool), β t.1) *
          ∑ n ∈ B.image Prod.snd, β (σ 0) ^ n.natAbs := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
    _ = (2 * β (σ 1) + 2 * β (σ 2)) * ∑ n ∈ B.image Prod.snd, β (σ 0) ^ n.natAbs := by
        rw [Finset.sum_product, Finset.sum_pair h12]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        ring
    _ ≤ (2 * β (σ 1) + 2 * β (σ 2)) * ((1 + β (σ 0)) / (1 - β (σ 0))) :=
        mul_le_mul_of_nonneg_left hS (by linarith [hβ (σ 1), hβ (σ 2)])
    _ = walkRho σ β := by unfold walkRho; ring

/-- The weight of a list of blocks is nonnegative. -/
theorem prod_blockWeight_nonneg (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) (hβ : ∀ d, 0 ≤ β d)
    (τ : List ((Fin 3 × Bool) × ℤ)) :
    0 ≤ (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (hβ _) (pow_nonneg (hβ _) _)

/-- The total weight of a finite set of lists of `i` blocks (all steps off the strong axis) is
at most `walkRho σ β ^ i`. -/
theorem sum_prod_blockWeight_le_pow (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ)
    (hβ : ∀ d, 0 ≤ β d) (h0 : β (σ 0) < 1) (i : ℕ) (L : Finset (List ((Fin 3 × Bool) × ℤ)))
    (hL : ∀ τ ∈ L, ∀ p ∈ τ, p.1.1 ≠ σ 0) (hlen : ∀ τ ∈ L, τ.length = i) :
    ∑ τ ∈ L, (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod ≤ walkRho σ β ^ i := by
  induction i generalizing L with
  | zero =>
    have hsub : L ⊆ {[]} := fun τ hτ ↦ by
      simpa using List.length_eq_zero_iff.1 (hlen τ hτ)
    calc _ ≤ ∑ τ ∈ ({[]} : Finset (List ((Fin 3 × Bool) × ℤ))),
          (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦
            prod_blockWeight_nonneg σ β hβ τ
      _ = _ := by simp
  | succ i ih =>
    set H := L.biUnion fun τ ↦ τ.toFinset with hH
    set T := L.image List.tail with hT
    have hsub : L ⊆ (H ×ˢ T).image fun x ↦ x.1 :: x.2 := by
      intro τ hτ
      cases τ with
      | nil => simpa using hlen _ hτ
      | cons a τ' =>
        simp only [Finset.mem_image, Finset.mem_product]
        exact ⟨(a, τ'), ⟨Finset.mem_biUnion.2 ⟨_, hτ, by simp⟩,
          Finset.mem_image.2 ⟨_, hτ, rfl⟩⟩, rfl⟩
    have hHle : ∑ p ∈ H, β p.1.1 * β (σ 0) ^ p.2.natAbs ≤ walkRho σ β := by
      refine sum_blockWeight_le σ β hβ h0 H fun p hp ↦ ?_
      obtain ⟨τ, hτ, hp⟩ := Finset.mem_biUnion.1 hp
      exact hL τ hτ p (List.mem_toFinset.1 hp)
    have hTle := ih T
      (by
        intro τ hτ p hp
        obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hτ
        exact hL τ₀ hτ₀ p (List.mem_of_mem_tail hp))
      (by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hτ
        rw [List.length_tail, hlen τ₀ hτ₀]
        rfl)
    calc _ ≤ ∑ τ ∈ (H ×ˢ T).image (fun x ↦ x.1 :: x.2),
          (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦
            prod_blockWeight_nonneg σ β hβ τ
      _ = ∑ x ∈ H ×ˢ T, ((x.1 :: x.2).map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod := by
          refine Finset.sum_image fun x _ y _ h ↦ ?_
          simp only [List.cons.injEq] at h
          exact Prod.ext h.1 h.2
      _ = (∑ p ∈ H, β p.1.1 * β (σ 0) ^ p.2.natAbs) *
          ∑ τ ∈ T, (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          simp
      _ ≤ walkRho σ β * walkRho σ β ^ i :=
          mul_le_mul hHle hTle (Finset.sum_nonneg fun τ _ ↦ prod_blockWeight_nonneg σ β hβ τ)
            (walkRho_nonneg σ β hβ h0)
      _ = walkRho σ β ^ (i + 1) := by ring

/-- A closed list of steps off the strong axis `σ 0` has even length. -/
theorem even_length_of_sum_stepVec_eq_zero (σ : Equiv.Perm (Fin 3)) (l : List (Fin 3 × Bool))
    (hl : ∀ t ∈ l, t.1 ≠ σ 0) (h : (l.map stepVec).sum = 0) : Even l.length := by
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have key : ∀ l : List (Fin 3 × Bool), (∀ t ∈ l, t.1 ≠ σ 0) →
      (((l.map stepVec).sum (σ 1) + (l.map stepVec).sum (σ 2) : ℤ) : ZMod 2) = l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons t l ih =>
      have h1 : ((stepVec t (σ 1) + stepVec t (σ 2) : ℤ) : ZMod 2) = 1 := by
        obtain ⟨d, s⟩ := t
        rcases eq_or_eq_of_ne_perm_zero σ d (hl _ List.mem_cons_self) with rfl | rfl <;>
          cases s <;> simp [stepVec, unitVec, h12, h12.symm]
      have h2 := ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, List.length_cons] at h2 ⊢
      push_cast at h1 h2 ⊢
      rw [← h2]
      linear_combination h1
  have := key l hl
  rw [h] at this
  simp only [Pi.zero_apply, add_zero, Int.cast_zero] at this
  exact ZMod.natCast_eq_zero_iff_even.1 this.symm

/-- The total weight of a finite set of lists of blocks of odd lengths is at most
`ρ / (1 - ρ ^ 2)`, `ρ = walkRho σ β`. -/
theorem sum_prod_blockWeight_odd_le (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ)
    (hβ : ∀ d, 0 ≤ β d) (h0 : β (σ 0) < 1) (hρ : walkRho σ β < 1)
    (L : Finset (List ((Fin 3 × Bool) × ℤ))) (hL : ∀ τ ∈ L, ∀ p ∈ τ, p.1.1 ≠ σ 0)
    (hodd : ∀ τ ∈ L, Odd τ.length) :
    ∑ τ ∈ L, (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod ≤
      walkRho σ β / (1 - walkRho σ β ^ 2) := by
  have hρ0 := walkRho_nonneg σ β hβ h0
  have hρ2 : walkRho σ β ^ 2 < 1 := by nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ ↦ τ.length / 2)
    (t := Finset.range (L.sup List.length + 1)) (by
      intro τ hτ
      have := Finset.le_sup (f := List.length) hτ
      simp only [Finset.mem_range]
      omega)]
  calc _ ≤ ∑ k ∈ Finset.range (L.sup List.length + 1), walkRho σ β ^ (2 * k + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine sum_prod_blockWeight_le_pow σ β hβ h0 (2 * k + 1) _
          (fun τ hτ ↦ hL τ (Finset.mem_filter.1 hτ).1) fun τ hτ ↦ ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hτ
        obtain ⟨m, hm⟩ := hodd τ h1
        omega
    _ = walkRho σ β * ∑ k ∈ Finset.range (L.sup List.length + 1), (walkRho σ β ^ 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ walkRho σ β * (1 / (1 - walkRho σ β ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hρ0
        rw [Finset.range_eq_Ico]
        simpa using geom_sum_Ico_le_of_lt_one (m := 0) (sq_nonneg (walkRho σ β)) hρ2
    _ = _ := by ring

/-- The total weight of any finite family of closed coded walks (at least one block, all block
steps off the strong axis `σ 0`, runs summing to zero, block steps summing to zero) is at most
`walkBound σ β`. -/
theorem sum_codeWeight_le (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) (hβ : ∀ d, 0 ≤ β d)
    (h0 : β (σ 0) < 1) (h21 : β (σ 2) ≤ β (σ 1)) (hρ : walkRho σ β < 1)
    (C : Finset (ℤ × List ((Fin 3 × Bool) × ℤ)))
    (htr : ∀ c ∈ C, ∀ p ∈ c.2, p.1.1 ≠ σ 0) (hne : ∀ c ∈ C, c.2 ≠ [])
    (hsum : ∀ c ∈ C, c.1 + (c.2.map fun p ↦ p.2).sum = 0)
    (htsum : ∀ c ∈ C, (c.2.map fun p ↦ stepVec p.1).sum = 0) :
    ∑ c ∈ C, codeWeight σ β c ≤ walkBound σ β := by
  have hb0 : 0 ≤ β (σ 0) := hβ _
  have hc0 : 0 ≤ (1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2) := by
    have : β (σ 0) ^ 2 < 1 := by nlinarith
    exact div_nonneg (by positivity) (by linarith)
  obtain ⟨F, hF⟩ : ∃ F : ℤ × List ((Fin 3 × Bool) × ℤ) → ℝ, F = fun c ↦ β (σ 1) *
      (c.2.tail.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod *
      (β (σ 0) ^ c.1.natAbs * β (σ 0) ^ (-(c.2.tail.map fun p ↦ p.2).sum - c.1).natAbs) :=
    ⟨_, rfl⟩
  have step1 : ∀ c ∈ C, codeWeight σ β c ≤ F c := by
    rintro ⟨n₀, l⟩ hc
    cases l with
    | nil => exact absurd rfl (hne _ hc)
    | cons p τ =>
      have hs := hsum _ hc
      simp only [List.map_cons, List.sum_cons] at hs
      have hp2 : p.2 = -(τ.map fun p ↦ p.2).sum - n₀ := by linarith
      have hβp : β p.1.1 ≤ β (σ 1) := by
        rcases eq_or_eq_of_ne_perm_zero σ _ (htr _ hc p List.mem_cons_self) with h | h <;>
          rw [h]
        exact h21
      have hw := prod_blockWeight_nonneg σ β hβ τ
      have key := mul_le_mul_of_nonneg_right hβp
        (mul_nonneg (mul_nonneg (pow_nonneg hb0 n₀.natAbs) (pow_nonneg hb0 p.2.natAbs)) hw)
      simp only [hF, codeWeight, List.map_cons, List.prod_cons, List.tail_cons]
      rw [← hp2]
      linarith
  have hinj : ∀ τ : List ((Fin 3 × Bool) × ℤ),
      Set.InjOn (Prod.fst : ℤ × List ((Fin 3 × Bool) × ℤ) → ℤ)
        ↑(C.filter fun c ↦ c.2.tail = τ) := by
    rintro τ ⟨n, l⟩ hc ⟨n', l'⟩ hc' (h1 : n = n')
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc hc'
    obtain ⟨hc, ht⟩ := hc
    obtain ⟨hc', ht'⟩ := hc'
    subst h1
    cases l with
    | nil => exact absurd rfl (hne _ hc)
    | cons p τ₁ =>
      cases l' with
      | nil => exact absurd rfl (hne _ hc')
      | cons p' τ₂ =>
        simp only [List.tail_cons] at ht ht'
        subst ht ht'
        have e1 := hsum _ hc
        have e2 := hsum _ hc'
        have f1 := htsum _ hc
        have f2 := htsum _ hc'
        simp only [List.map_cons, List.sum_cons] at e1 e2 f1 f2
        have hp2 : p.2 = p'.2 := by linarith
        have hp1 : p.1 = p'.1 := stepVec_injective (add_right_cancel (f1.trans f2.symm))
        rw [Prod.ext hp1 hp2]
  set T := C.image fun c ↦ c.2.tail with hT
  have step2 : ∀ τ ∈ T, ∑ c ∈ C with c.2.tail = τ, F c ≤
      β (σ 1) * ((1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2)) *
        (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod := by
    intro τ _
    subst hF
    calc _ = ∑ c ∈ C with c.2.tail = τ, β (σ 1) *
          (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod *
          (β (σ 0) ^ c.1.natAbs * β (σ 0) ^ (-(τ.map fun p ↦ p.2).sum - c.1).natAbs) :=
          Finset.sum_congr rfl fun c hc ↦ by dsimp only; rw [(Finset.mem_filter.1 hc).2]
      _ = β (σ 1) * (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod *
          ∑ n ∈ (C.filter fun c ↦ c.2.tail = τ).image Prod.fst,
            β (σ 0) ^ n.natAbs * β (σ 0) ^ (-(τ.map fun p ↦ p.2).sum - n).natAbs := by
          rw [Finset.sum_image (hinj τ), Finset.mul_sum]
      _ ≤ β (σ 1) * (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod *
          ((1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_pow_natAbs_mul_pow_natAbs_sub_le _ hb0 h0 _ _)
            (mul_nonneg (hβ _) (prod_blockWeight_nonneg σ β hβ τ))
      _ = _ := by ring
  have hTodd : ∀ τ ∈ T, Odd τ.length := by
    intro τ hτ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hτ
    have hev := even_length_of_sum_stepVec_eq_zero σ (c.2.map Prod.fst)
      (by
        intro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        exact htr c hc p hp)
      (by rw [List.map_map]; exact htsum c hc)
    rw [List.length_map] at hev
    have hpos : 0 < c.2.length := List.length_pos_iff.2 (hne c hc)
    rw [List.length_tail]
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  have hTtr : ∀ τ ∈ T, ∀ p ∈ τ, p.1.1 ≠ σ 0 := by
    intro τ hτ p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hτ
    exact htr c hc p (List.mem_of_mem_tail hp)
  calc ∑ c ∈ C, codeWeight σ β c ≤ ∑ c ∈ C, F c := Finset.sum_le_sum step1
    _ = ∑ τ ∈ T, ∑ c ∈ C with c.2.tail = τ, F c :=
        (Finset.sum_fiberwise_of_maps_to (fun c hc ↦ Finset.mem_image_of_mem _ hc) _).symm
    _ ≤ ∑ τ ∈ T, β (σ 1) * ((1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2)) *
          (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod := Finset.sum_le_sum step2
    _ = β (σ 1) * ((1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2)) *
          ∑ τ ∈ T, (τ.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ β (σ 1) * ((1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2)) *
          (walkRho σ β / (1 - walkRho σ β ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_prod_blockWeight_odd_le σ β hβ h0 hρ T hTtr hTodd)
          (mul_nonneg (hβ _) hc0)
    _ = walkBound σ β := by unfold walkBound; ring

end Ising3D
