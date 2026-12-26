import Conjectures.LocalTransversalAsymptotics.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp large-sample bounds for local transversals

Let `f(k, p, r)` be the largest transversal number of a family of `k`-element sets in which every
subfamily of at most `p` members can be met by at most `r` points.  For every fixed `r ≥ 1`,

`f(k, p, r) = (1 + o(1)) k / p ^ (1 / r)`

as `p → ∞` and `k / p ^ (1 / r) → ∞`.  `theorem_one_upper` and `theorem_one_lower` are the two
halves; `theorem_two` is the underlying statement about small witnesses of a large transversal
number.  Ground sets are arbitrary and families may be infinite.
-/

namespace LocalTransversalAsymptotics

open Finset

/-- `S` meets every member of the family `H`. -/
def IsTransversal {V : Type} [DecidableEq V] (H : Set (Finset V)) (S : Finset V) : Prop :=
  ∀ E ∈ H, ¬ Disjoint E S

/-- Every subfamily of at most `p` members of `H` has a transversal of at most `r` points. -/
def LocallyCovered {V : Type} [DecidableEq V] (H : Set (Finset V)) (p r : ℕ) : Prop :=
  ∀ F : Finset (Finset V), ↑F ⊆ H → F.card ≤ p →
    ∃ S : Finset V, S.card ≤ r ∧ IsTransversal ↑F S

/-- **Theorem 2.**  Fix `r ≥ 1` and `α > 0`.  If `T` and `k / T` are large, and a family of sets
of size at most `k` has no transversal of at most `T` points, then some subfamily of at most
`(1 + α) (k / T) ^ r` members has no transversal of at most `r` points. -/
theorem theorem_two (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hα : 0 < α) :
    ∃ T0 q0 : ℕ, ∀ T k : ℕ, T0 ≤ T → q0 * T ≤ k →
      ∀ (V : Type) [DecidableEq V] (H : Set (Finset V)), (∀ E ∈ H, E.card ≤ k) →
        (∀ S : Finset V, S.card ≤ T → ¬ IsTransversal H S) →
        ∃ G : Finset (Finset V), ↑G ⊆ H ∧ (G.card : ℝ) ≤ (1 + α) * ((k : ℝ) / T) ^ r ∧
          ∀ S : Finset V, S.card ≤ r → ¬ IsTransversal ↑G S := by
  obtain ⟨T0, q0, h⟩ := witness r hr (min α 1) (lt_min hα one_pos) (min_le_right _ _)
  refine ⟨T0, q0, fun T k hT hk V _ H hrank hN => ?_⟩
  have hN' : NoCover H T := by
    intro S hS
    have h1 := hN S (by exact_mod_cast hS)
    unfold IsTransversal at h1
    push Not at h1
    exact h1
  obtain ⟨G, hGH, hGc, hkill⟩ := h T k hT hk V H hrank hN'
  refine ⟨G, fun E hE => hGH E hE, hGc.trans ?_, fun S hS htr => ?_⟩
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_left _ _))
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  · obtain ⟨E, hE, hd⟩ := hkill S hS
    exact htr E hE hd

/-- **Theorem 1, upper bound.**  `f(k, p, r) ≤ (1 + α) k / p ^ (1 / r)` when `p` and
`k / p ^ (1 / r)` are large. -/
theorem theorem_one_upper (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hα : 0 < α) :
    ∃ P0 : ℕ, ∃ X0 : ℝ, ∀ k p : ℕ, P0 ≤ p → X0 ≤ (k : ℝ) / (p : ℝ) ^ (r : ℝ)⁻¹ →
      ∀ (V : Type) [DecidableEq V] (H : Set (Finset V)), (∀ E ∈ H, E.card ≤ k) →
        LocallyCovered H p r →
        ∃ S : Finset V, (S.card : ℝ) ≤ (1 + α) * ((k : ℝ) / (p : ℝ) ^ (r : ℝ)⁻¹) ∧
          IsTransversal H S := by
  obtain ⟨β, hβ0, hβ1, hβα⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ β ≤ α :=
    ⟨min α 1, lt_min hα one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨T0, q0, h⟩ := theorem_two r hr (β / 2) (by positivity)
  refine ⟨(2 * q0) ^ r + 1, max (T0 : ℝ) (2 / β), fun k p hp hX V _ H hrank hloc => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (p : ℝ) ^ (r : ℝ)⁻¹ := ⟨_, rfl⟩
  rw [← hy] at hX ⊢
  have hp0 : 0 < p := by omega
  have hy0 : 0 < y := hy ▸ Real.rpow_pos_of_pos (by exact_mod_cast hp0) _
  have hyr : y ^ r = p := by
    rw [hy]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (k : ℝ) / y := ⟨_, rfl⟩
  rw [← hx] at hX ⊢
  have hxy : x * y = k := by rw [hx, div_mul_cancel₀ _ hy0.ne']
  have hx2 : 2 / β ≤ x := le_trans (le_max_right _ _) hX
  have hxT0 : (T0 : ℝ) ≤ x := le_trans (le_max_left _ _) hX
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx2
  have hβx : 2 ≤ β * x := by
    have := (div_le_iff₀ hβ0).1 hx2
    linarith
  have hβx1 : β * x ≤ x := mul_le_of_le_one_left hx0.le hβ1
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌊(1 + β) * x⌋₊ := ⟨_, rfl⟩
  have hTle : (T : ℝ) ≤ (1 + β) * x := hT ▸ Nat.floor_le (by positivity)
  have hTge : (1 + β / 2) * x ≤ T := by
    have h1 : (1 + β) * x < T + 1 := hT ▸ Nat.lt_floor_add_one _
    linarith
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hTge
  have hT0 : T0 ≤ T := by
    have : (T0 : ℝ) ≤ T := by
      have : 0 ≤ β / 2 * x := by positivity
      linarith
    exact_mod_cast this
  have hq0 : q0 * T ≤ k := by
    have h1 : (2 * q0 : ℝ) ≤ y := by
      have h2 : ((2 * q0 : ℕ) : ℝ) ^ r ≤ y ^ r := by
        rw [hyr]
        exact_mod_cast (show (2 * q0) ^ r ≤ p by omega)
      have h3 := le_of_pow_le_pow_left₀ (by omega) hy0.le h2
      exact_mod_cast h3
    have h2 : (T : ℝ) ≤ 2 * x := by linarith
    have h3 : (q0 : ℝ) * T ≤ k := by
      have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q0)
      have h5 := mul_le_mul_of_nonneg_left h1 hx0.le
      linarith
    exact_mod_cast h3
  by_contra hno
  obtain ⟨G, hGH, hGc, hkill⟩ := h T k hT0 hq0 V H hrank fun S hS htr =>
    hno ⟨S, by
      have h1 : (S.card : ℝ) ≤ T := by exact_mod_cast hS
      have h2 : (1 + β) * x ≤ (1 + α) * x :=
        mul_le_mul_of_nonneg_right (by linarith) hx0.le
      linarith, htr⟩
  have hGp : G.card ≤ p := by
    have h1 : (k : ℝ) / T ≤ y / (1 + β / 2) := by
      rw [div_le_div_iff₀ hTpos (by positivity), ← hxy]
      have := mul_le_mul_of_nonneg_left hTge hy0.le
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 r
    rw [div_pow y, hyr] at h2
    have h3 : 1 + β / 2 ≤ (1 + β / 2) ^ r := le_self_pow₀ (by linarith) (by omega)
    have h4 : (1 + β / 2) * ((p : ℝ) / (1 + β / 2) ^ r) ≤ p := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (p : ℝ)]
      exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg p)
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + β / 2 by positivity)
    exact_mod_cast hGc.trans (h5.trans h4)
  obtain ⟨S, hS, htr⟩ := hloc G hGH hGp
  exact hkill S hS htr

/-- The binomial ratio `C(n, r) / C(m, r)` is at least `(n / m) ^ r`. -/
theorem descFactorial_ratio {m n : ℕ} (hmn : m ≤ n) (r : ℕ) (hr : r ≤ m) :
    m.descFactorial r * n ^ r ≤ n.descFactorial r * m ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 : (m - r) * n ≤ (n - r) * m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n m]
      have := Nat.mul_le_mul_left r hmn
      omega
    have := Nat.mul_le_mul h2 h1
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (m - r) * m.descFactorial r * (n ^ r * n)
        = (m - r) * n * (m.descFactorial r * n ^ r) := by ring
      _ ≤ (n - r) * m * (n.descFactorial r * m ^ r) := this
      _ = (n - r) * n.descFactorial r * (m ^ r * m) := by ring

/-- **Theorem 1, lower bound.**  When `k / p ^ (1 / r)` is at least `r`, the complete family of
`k`-subsets of `k + ⌊k / p ^ (1 / r)⌋` points is locally covered, and every transversal of it has
more than `k / p ^ (1 / r)` points. -/
theorem theorem_one_lower (r : ℕ) (hr : 1 ≤ r) (k p : ℕ) (hp : 1 ≤ p)
    (hX : (r : ℝ) ≤ (k : ℝ) / (p : ℝ) ^ (r : ℝ)⁻¹) :
    ∃ H : Finset (Finset ℕ), (∀ E ∈ H, E.card = k) ∧ LocallyCovered (H : Set (Finset ℕ)) p r ∧
      ∀ S : Finset ℕ, IsTransversal (H : Set (Finset ℕ)) S → (k : ℝ) / (p : ℝ) ^ (r : ℝ)⁻¹ < S.card := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (p : ℝ) ^ (r : ℝ)⁻¹ := ⟨_, rfl⟩
  rw [← hy] at hX ⊢
  have hy0 : 0 < y := hy ▸ Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  have hyr : y ^ r = p := by
    rw [hy]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (k : ℝ) / y := ⟨_, rfl⟩
  rw [← hx] at hX ⊢
  have hxy : x * y = k := by rw [hx, div_mul_cancel₀ _ hy0.ne']
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hx0 : 0 < x := lt_of_lt_of_le hr0 hX
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌊x⌋₊ := ⟨_, rfl⟩
  have hTle : (T : ℝ) ≤ x := hT ▸ Nat.floor_le hx0.le
  have hTlt : x < T + 1 := hT ▸ Nat.lt_floor_add_one _
  have hrT : r ≤ T := hT ▸ Nat.le_floor hX
  have hT0 : 0 < T := by omega
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := hxy ▸ mul_pos hx0 hy0
    exact_mod_cast this
  refine ⟨(range (k + T)).powersetCard k, fun E hE => (mem_powersetCard.1 hE).2, ?_, ?_⟩
  · intro F hF hFp
    have hlt : p * T.choose r < (k + T).choose r := by
      have h1 := descFactorial_ratio (show T ≤ k + T by omega) r hrT
      have h2 : p * T ^ r < (k + T) ^ r := by
        have h3 : y * T < (k + T : ℕ) := by
          have h4 := mul_le_mul_of_nonneg_left hTle hy0.le
          have h5 : (0 : ℝ) < T := by exact_mod_cast hT0
          push_cast
          linarith
        have h6 := pow_lt_pow_left₀ h3 (by positivity) (show r ≠ 0 by omega)
        rw [mul_pow, hyr] at h6
        exact_mod_cast h6
      have h3 : p * T.descFactorial r < (k + T).descFactorial r := by
        have hTr : 0 < T ^ r := pow_pos hT0 r
        refine lt_of_mul_lt_mul_right (a := T ^ r) ?_ (Nat.zero_le _)
        have hd : 0 < T.descFactorial r := Nat.descFactorial_pos.2 hrT
        calc p * T.descFactorial r * T ^ r = T.descFactorial r * (p * T ^ r) := by ring
          _ < T.descFactorial r * (k + T) ^ r := Nat.mul_lt_mul_of_pos_left h2 hd
          _ ≤ (k + T).descFactorial r * T ^ r := h1
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose] at h3
      refine lt_of_mul_lt_mul_left (a := r.factorial) ?_ (Nat.zero_le _)
      calc r.factorial * (p * T.choose r) = p * (r.factorial * T.choose r) := by ring
        _ < r.factorial * (k + T).choose r := h3
    have hbad : (F.biUnion fun E => (range (k + T) \ E).powersetCard r).card
        < ((range (k + T)).powersetCard r).card := by
      rw [card_powersetCard, card_range]
      refine lt_of_le_of_lt (card_biUnion_le_card_mul _ _ (T.choose r) fun E hE => ?_)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hFp) hlt)
      have h1 := mem_powersetCard.1 (hF hE)
      rw [card_powersetCard, card_sdiff_of_subset h1.1, card_range, h1.2, Nat.add_sub_cancel_left]
    obtain ⟨S, hS, hSbad⟩ := exists_mem_notMem_of_card_lt_card hbad
    rw [mem_powersetCard] at hS
    refine ⟨S, hS.2.le, fun E hE hd => hSbad (mem_biUnion.2 ⟨E, hE, mem_powersetCard.2
      ⟨fun a ha => mem_sdiff.2 ⟨hS.1 ha, fun haE => disjoint_left.1 hd haE ha⟩, hS.2⟩⟩)⟩
  · intro S hS
    by_contra h
    rw [not_lt] at h
    have hST : S.card ≤ T := hT ▸ Nat.le_floor h
    have h1 : k ≤ (range (k + T) \ S).card := by
      have := le_card_sdiff S (range (k + T))
      rw [card_range] at this
      omega
    obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq h1
    exact hS E (mem_powersetCard.2 ⟨hE.trans sdiff_subset, hEc⟩)
      (disjoint_left.2 fun a ha => (mem_sdiff.1 (hE ha)).2)

end LocalTransversalAsymptotics
