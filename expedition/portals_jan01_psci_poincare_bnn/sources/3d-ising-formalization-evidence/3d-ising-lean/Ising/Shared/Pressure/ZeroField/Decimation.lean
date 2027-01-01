import Ising.Shared.Pressure.ZeroField.Torus
import Ising.Shared.Criticality.InfraredBounds.Chain
import Ising.Shared.HighField.LatticeGas.GasClusterDisjoint

/-!
# Zero-field reductions, stage Z3: odd-sublattice decimation on even tori (ZF-DECIMATE-v1)

* `zeroField_walsh` (D2): the complete local Walsh expansion
  `log(2 cosh(K Σ s)) = c₀ + c₂ E₂ + c₄ E₄ + c₆ E₆` on six spins.
* `zeroField_coeff_signs` (D5): `c₂ > 0`, `c₄ < 0`, `c₆ > 0` for `K > 0`.
* `zeroField_decimation` (D1), `zeroField_decimation_oct` (D6): exact elimination of the odd
  sublattice of an even torus.
* `zeroField_oct_pressure` (D7): `ψ = (c₀ + p_oct)/2`.
* `zeroField_decimation_deriv` (D8): the thermal derivative through the decimated local
  probabilities.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### The local Walsh expansion (D2) -/

/-- For `n` signs `s i = ±1` with `k` minus signs, `Σ s = n - 2k` and `∏ s = (-1)^k`. -/
theorem zeroField_dec_signs_count (n : ℕ) (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ k : ℕ, k ≤ n ∧ ∑ i, s i = (n : ℝ) - 2 * k ∧ ∏ i, s i = (-1) ^ k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih (fun i ↦ s i.succ) (fun i ↦ hs i.succ)
    rcases hs 0 with h0 | h0
    · refine ⟨k, by omega, ?_, ?_⟩
      · rw [Fin.sum_univ_succ, h0, h1]
        push_cast
        ring
      · rw [Fin.prod_univ_succ, h0, h2, one_mul]
    · refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [Fin.sum_univ_succ, h0, h1]
        push_cast
        ring
      · rw [Fin.prod_univ_succ, h0, h2, pow_succ]
        ring

/-- The fifteen two-element subsets of `Fin 6`. -/
theorem zeroField_dec_powersetCard_two :
    (Finset.univ : Finset (Fin 6)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4},
        {2, 5}, {3, 4}, {3, 5}, {4, 5}} := by
  decide

/-- `E₂` of six variables, written out. -/
theorem zeroField_dec_E2_expand (s : Fin 6 → ℝ) :
    zeroField_E 2 s = s 0 * s 1 + s 0 * s 2 + s 0 * s 3 + s 0 * s 4 + s 0 * s 5 + s 1 * s 2 +
      s 1 * s 3 + s 1 * s 4 + s 1 * s 5 + s 2 * s 3 + s 2 * s 4 + s 2 * s 5 + s 3 * s 4 +
      s 3 * s 5 + s 4 * s 5 := by
  rw [zeroField_E, zeroField_dec_powersetCard_two]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

/-- For six signs, `E₂ = ((Σ s)² - 6)/2`. -/
theorem zeroField_dec_E2 (s : Fin 6 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    zeroField_E 2 s = ((∑ i, s i) ^ 2 - 6) / 2 := by
  have hsq : ∀ i, s i * s i = 1 := fun i ↦ by rcases hs i with h | h <;> rw [h] <;> norm_num
  rw [zeroField_dec_E2_expand, Fin.sum_univ_six]
  linear_combination (-1 / 2 : ℝ) * (hsq 0 + hsq 1 + hsq 2 + hsq 3 + hsq 4 + hsq 5)

/-- `E₆` of six variables is their product. -/
theorem zeroField_dec_E6 (s : Fin 6 → ℝ) : zeroField_E 6 s = ∏ i, s i := by
  have h : (Finset.univ : Finset (Fin 6)).powersetCard 6 = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin 6))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rw [zeroField_E, h, Finset.sum_singleton]

/-- For six signs, `E₄ = E₆ E₂` (pass to the complementary subset). -/
theorem zeroField_dec_E4 (s : Fin 6 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    zeroField_E 4 s = zeroField_E 6 s * zeroField_E 2 s := by
  have hsq : ∀ i, s i * s i = 1 := fun i ↦ by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hprod : ∀ A : Finset (Fin 6), ∏ i ∈ Aᶜ, s i = (∏ i, s i) * ∏ i ∈ A, s i := by
    intro A
    have h1 : (∏ i ∈ A, s i) * (∏ i ∈ A, s i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ hsq i
    rw [← Finset.prod_mul_prod_compl A s]
    linear_combination (-(∏ i ∈ Aᶜ, s i)) * h1
  rw [zeroField_dec_E6, zeroField_E, zeroField_E, Finset.mul_sum]
  refine Finset.sum_nbij' (fun A ↦ Aᶜ) (fun A ↦ Aᶜ) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hA.2, Fintype.card_fin]⟩
  · intro A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hA.2, Fintype.card_fin]⟩
  · intro A _
    exact compl_compl A
  · intro A _
    exact compl_compl A
  · intro A _
    rw [← hprod Aᶜ, compl_compl]

/-- `log(2 cosh(K p)) = L_j(K)` when `p = ±j`. -/
theorem zeroField_dec_Lj_of_abs (K : ℝ) (j : ℕ) (p : ℝ) (hp : p = j ∨ p = -j) :
    Real.log (2 * Real.cosh (K * p)) = zeroField_Lj j K := by
  rcases hp with rfl | rfl
  · rw [zeroField_Lj, mul_comm K]
  · rw [zeroField_Lj, mul_neg, Real.cosh_neg, mul_comm K]

/-- **(D2)** the complete local Walsh expansion. -/
theorem zeroField_walsh (K : ℝ) (s : Fin 6 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Real.log (2 * Real.cosh (K * ∑ i, s i)) =
      zeroField_c0 K + zeroField_c2 K * zeroField_E 2 s + zeroField_c4 K * zeroField_E 4 s +
        zeroField_c6 K * zeroField_E 6 s := by
  obtain ⟨k, hk, hsum, hprod⟩ := zeroField_dec_signs_count 6 s hs
  have h6 : zeroField_E 6 s = (-1) ^ k := by rw [zeroField_dec_E6, hprod]
  have h2 : zeroField_E 2 s = ((6 - 2 * (k : ℝ)) ^ 2 - 6) / 2 := by
    rw [zeroField_dec_E2 s hs, hsum]
    norm_num
  have h4 : zeroField_E 4 s = (-1) ^ k * (((6 - 2 * (k : ℝ)) ^ 2 - 6) / 2) := by
    rw [zeroField_dec_E4 s hs, h6, h2]
  have hsum' : ∑ i, s i = 6 - 2 * (k : ℝ) := by
    rw [hsum]
    norm_num
  rw [h2, h4, h6, hsum']
  simp only [zeroField_c0, zeroField_c2, zeroField_c4, zeroField_c6]
  interval_cases k
  · rw [zeroField_dec_Lj_of_abs K 6 (6 - 2 * ((0 : ℕ) : ℝ)) (Or.inl (by norm_num))]
    push_cast
    ring
  · rw [zeroField_dec_Lj_of_abs K 4 (6 - 2 * ((1 : ℕ) : ℝ)) (Or.inl (by norm_num))]
    push_cast
    ring
  · rw [zeroField_dec_Lj_of_abs K 2 (6 - 2 * ((2 : ℕ) : ℝ)) (Or.inl (by norm_num))]
    push_cast
    ring
  · rw [zeroField_dec_Lj_of_abs K 0 (6 - 2 * ((3 : ℕ) : ℝ)) (Or.inl (by norm_num))]
    push_cast
    ring
  · rw [zeroField_dec_Lj_of_abs K 2 (6 - 2 * ((4 : ℕ) : ℝ)) (Or.inr (by norm_num))]
    push_cast
    ring
  · rw [zeroField_dec_Lj_of_abs K 4 (6 - 2 * ((5 : ℕ) : ℝ)) (Or.inr (by norm_num))]
    push_cast
    ring
  · rw [zeroField_dec_Lj_of_abs K 6 (6 - 2 * ((6 : ℕ) : ℝ)) (Or.inr (by norm_num))]
    push_cast
    ring

/-! ### Signs of the coefficients (D5) -/

/-- `L_j(K) = log 2 + log cosh(jK)`. -/
theorem zeroField_dec_Lj_eq (j : ℕ) (K : ℝ) :
    zeroField_Lj j K = Real.log 2 + Real.log (Real.cosh (j * K)) := by
  rw [zeroField_Lj, Real.log_mul two_ne_zero (Real.cosh_pos _).ne']

/-- **(D5)** four- and six-spin interactions survive at every `K > 0`. -/
theorem zeroField_coeff_signs {K : ℝ} (hK : 0 < K) :
    0 < zeroField_c2 K ∧ zeroField_c4 K < 0 ∧ 0 < zeroField_c6 K := by
  set c : ℝ := Real.cosh (2 * K) with hc
  have hc1 : 1 < c := Real.one_lt_cosh.mpr (by positivity)
  have hc0 : 0 < c := by linarith
  have hw : 0 < c ^ 2 - 1 := by nlinarith
  have h0 : Real.cosh (((0 : ℕ) : ℝ) * K) = 1 := by simp
  have h2 : Real.cosh (((2 : ℕ) : ℝ) * K) = c := by
    rw [hc]
    norm_num
  have h4 : Real.cosh (((4 : ℕ) : ℝ) * K) = 2 * c ^ 2 - 1 := by
    have : ((4 : ℕ) : ℝ) * K = 2 * (2 * K) := by
      push_cast
      ring
    rw [this, Real.cosh_two_mul, ← hc]
    have := Real.cosh_sq (2 * K)
    rw [← hc] at this
    linarith
  have h6 : Real.cosh (((6 : ℕ) : ℝ) * K) = c * (4 * c ^ 2 - 3) := by
    have : ((6 : ℕ) : ℝ) * K = 3 * (2 * K) := by
      push_cast
      ring
    rw [this, Real.cosh_three_mul, ← hc]
    ring
  have hq : 0 < 4 * c ^ 2 - 3 := by nlinarith
  have hd : 0 < 2 * c ^ 2 - 1 := by nlinarith
  have e0 : zeroField_Lj 0 K = Real.log 2 := by
    rw [zeroField_dec_Lj_eq, h0, Real.log_one, add_zero]
  have e2 : zeroField_Lj 2 K = Real.log 2 + Real.log c := by rw [zeroField_dec_Lj_eq, h2]
  have e4 : zeroField_Lj 4 K = Real.log 2 + Real.log (2 * c ^ 2 - 1) := by
    rw [zeroField_dec_Lj_eq, h4]
  have e6 : zeroField_Lj 6 K = Real.log 2 + (Real.log c + Real.log (4 * c ^ 2 - 3)) := by
    rw [zeroField_dec_Lj_eq, h6, Real.log_mul hc0.ne' hq.ne']
  have hlc : 0 < Real.log c := Real.log_pos hc1
  have hlq : 0 < Real.log (4 * c ^ 2 - 3) := Real.log_pos (by nlinarith)
  have hld : 0 < Real.log (2 * c ^ 2 - 1) := Real.log_pos (by nlinarith)
  -- `c₄`: `4c² - 3 < (2c² - 1)²`
  have hA : Real.log (4 * c ^ 2 - 3) < 2 * Real.log (2 * c ^ 2 - 1) := by
    have h := Real.log_lt_log hq (show 4 * c ^ 2 - 3 < (2 * c ^ 2 - 1) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  -- `c₆`: `(2c² - 1)⁶ < (c²)⁸ (4c² - 3)`
  have hB : 6 * Real.log (2 * c ^ 2 - 1) < 16 * Real.log c + Real.log (4 * c ^ 2 - 3) := by
    obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = c ^ 2 - 1 := ⟨_, rfl⟩
    have hcw : c ^ 2 = 1 + w := by linarith
    have hw0 : 0 < w := by linarith
    have hpoly : (2 * c ^ 2 - 1) ^ 6 < c ^ 16 * (4 * c ^ 2 - 3) := by
      have e : c ^ 16 = (c ^ 2) ^ 8 := by rw [← pow_mul]
      rw [e, hcw]
      have : (1 + w) ^ 8 * (4 * (1 + w) - 3) - (2 * (1 + w) - 1) ^ 6 =
          w ^ 3 * (8 + 54 * w + 144 * w ^ 2 + 188 * w ^ 3 + 120 * w ^ 4 + 33 * w ^ 5 +
            4 * w ^ 6) := by ring
      have hp : 0 < w ^ 3 * (8 + 54 * w + 144 * w ^ 2 + 188 * w ^ 3 + 120 * w ^ 4 + 33 * w ^ 5 +
            4 * w ^ 6) := by positivity
      linarith
    have h := Real.log_lt_log (by positivity) hpoly
    rw [Real.log_pow, Real.log_mul (by positivity) hq.ne', Real.log_pow] at h
    norm_num at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [zeroField_c2, e0, e2, e4, e6]
    linarith
  · rw [zeroField_c4, e0, e2, e4, e6]
    linarith
  · rw [zeroField_c6, e0, e2, e4, e6]
    linarith

/-! ### Elimination of the odd sublattice (D1), (D6), (D7) -/

/-- Parity flips along a bond of an even torus: `x + e_i` is even iff `x` is odd. -/
theorem zeroField_dec_add_mem (L : ℕ) [NeZero L] (hev : Even L) (x : InfraSite L) (i : Fin 3) :
    x + infraUnit L i ∈ zeroField_evenSites L ↔ x ∉ zeroField_evenSites L := by
  have key : ∀ a : ZMod L, (a + 1).val % 2 = (a.val + 1) % 2 := by
    intro a
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_mod_of_dvd _ hev.two_dvd]
  have hrest : ∑ j ∈ Finset.univ.erase i, ((x + infraUnit L i) j).val =
      ∑ j ∈ Finset.univ.erase i, (x j).val :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Pi.add_apply, infraUnit_apply_ne L (Finset.ne_of_mem_erase hj), add_zero]
  have e1 := Finset.add_sum_erase Finset.univ (fun j ↦ ((x + infraUnit L i) j).val)
    (Finset.mem_univ i)
  have e2 := Finset.add_sum_erase Finset.univ (fun j ↦ (x j).val) (Finset.mem_univ i)
  simp only [Pi.add_apply, infraUnit_apply_self] at e1 e2 hrest
  simp only [zeroField_evenSites, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff,
    Pi.add_apply]
  have := key (x i)
  omega

/-- `x - e_i` is even iff `x` is odd. -/
theorem zeroField_dec_sub_mem (L : ℕ) [NeZero L] (hev : Even L) (x : InfraSite L) (i : Fin 3) :
    x - infraUnit L i ∈ zeroField_evenSites L ↔ x ∉ zeroField_evenSites L := by
  have h := zeroField_dec_add_mem L hev (x - infraUnit L i) i
  rw [sub_add_cancel] at h
  tauto

/-- The neighbour spins of an odd site only depend on the even part of the configuration. -/
theorem zeroField_dec_nbSpins_congr (L : ℕ) [NeZero L] (hev : Even L)
    {S S' : Finset (InfraSite L)} (h : ∀ x ∈ zeroField_evenSites L, x ∈ S ↔ x ∈ S')
    {y : InfraSite L} (hy : y ∉ zeroField_evenSites L) (k : Fin 6) :
    zeroField_nbSpins L S y k = zeroField_nbSpins L S' y k := by
  by_cases hk : k.val % 2 = 0
  · have h' := h _ ((zeroField_dec_add_mem L hev y ⟨k.val / 2, by omega⟩).2 hy)
    simp only [zeroField_nbSpins, hk, ↓reduceIte, spin, h']
  · have h' := h _ ((zeroField_dec_sub_mem L hev y ⟨k.val / 2, by omega⟩).2 hy)
    simp only [zeroField_nbSpins, hk, ↓reduceIte, spin, h']

/-- The sum of the six neighbour spins, by direction. -/
theorem zeroField_dec_nbSum (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) (y : InfraSite L) :
    ∑ k, zeroField_nbSpins L S y k =
      ∑ d : Fin 3, (spin S (y + infraUnit L d) + spin S (y - infraUnit L d)) := by
  simp [zeroField_nbSpins, Fin.sum_univ_six, Fin.sum_univ_three]
  ring

/-- On an even torus every bond has exactly one odd endpoint: the bond sum is
`Σ_{y odd} σ_y Σ_k (k-th neighbour spin of y)`. -/
theorem zeroField_dec_energy (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hev : Even L)
    (S : Finset (InfraSite L)) :
    ∑ e ∈ infraEdges L, pairSpin S e =
      ∑ y ∈ (zeroField_evenSites L)ᶜ, spin S y * ∑ k, zeroField_nbSpins L S y k := by
  have hpair : ∀ x y : InfraSite L, pairSpin S s(x, y) = spin S x * spin S y := fun _ _ ↦ rfl
  rw [infraEdges_sum L hL, ← Finset.sum_compl_add_sum (zeroField_evenSites L)]
  have hA : ∑ x ∈ zeroField_evenSites L, ∑ i, pairSpin S s(x, x + infraUnit L i) =
      ∑ y ∈ (zeroField_evenSites L)ᶜ, ∑ i, spin S y * spin S (y - infraUnit L i) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := (zeroField_evenSites L)ᶜ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_nbij' (fun x ↦ x + infraUnit L i) (fun y ↦ y - infraUnit L i)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_compl, zeroField_dec_add_mem L hev]
      exact not_not.2 hx
    · intro y hy
      rw [zeroField_dec_sub_mem L hev]
      exact Finset.mem_compl.1 hy
    · intro x _
      exact add_sub_cancel_right x _
    · intro y _
      exact sub_add_cancel y _
    · intro x _
      rw [hpair, add_sub_cancel_right, mul_comm]
  rw [hA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [zeroField_dec_nbSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpair]
  ring

/-- Summing out free spins: `Σ_ω exp(Σ_{y ∈ B} σ_y a_y) = ∏_{y ∈ B} 2 cosh(a_y)`. -/
theorem zeroField_dec_sum_exp {V : Type*} [DecidableEq V] (B : Finset V) (a : V → ℝ) :
    ∑ ω ∈ B.powerset, Real.exp (∑ y ∈ B, spin ω y * a y) = ∏ y ∈ B, 2 * Real.cosh (a y) := by
  have h : ∀ y, 2 * Real.cosh (a y) = Real.exp (-a y) + Real.exp (a y) := by
    intro y
    rw [Real.cosh_eq]
    ring
  simp_rw [h]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [Real.exp_sum, ← Finset.prod_sdiff (Finset.mem_powerset.1 hω), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp [spin, hy]
  · refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp [spin, (Finset.mem_sdiff.1 hy).2]

/-- **(D1)** exact elimination of the odd sublattice, even `L ≥ 4`. -/
theorem zeroField_decimation (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hev : Even L) (K : ℝ) :
    zeroField_torusZ L K =
      ∑ τ ∈ (zeroField_evenSites L).powerset,
        ∏ y ∈ (zeroField_evenSites L)ᶜ, 2 * Real.cosh (K * ∑ k, zeroField_nbSpins L τ y k) := by
  have hL3 : 3 ≤ L := by omega
  rw [zeroField_torusZ, ← Finset.union_compl (zeroField_evenSites L),
    sum_powerset_union_eq_sum_product _ _ disjoint_compl_right, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [← zeroField_dec_sum_exp _ fun y ↦ K * ∑ k, zeroField_nbSpins L τ y k]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [Finset.mem_powerset] at hτ hω
  congr 1
  dsimp only
  rw [← Finset.mul_sum, zeroField_dec_energy L hL3 hev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyA : y ∉ zeroField_evenSites L := Finset.mem_compl.1 hy
  have h1 : spin (τ ∪ ω) y = spin ω y := by
    have : y ∉ τ := fun h ↦ hyA (hτ h)
    simp [spin, this]
  have h2 : ∀ k, zeroField_nbSpins L (τ ∪ ω) y k = zeroField_nbSpins L τ y k := fun k ↦
    zeroField_dec_nbSpins_congr L hev (fun x hx ↦ by
      have : x ∉ ω := fun h ↦ Finset.mem_compl.1 (hω h) hx
      simp [this]) hyA k
  rw [h1, Finset.sum_congr rfl fun k _ ↦ h2 k]
  ring

/-- The number of odd sites of an even torus is `L³/2`. -/
theorem zeroField_dec_card_odd (L : ℕ) [NeZero L] (hev : Even L) :
    (((zeroField_evenSites L)ᶜ.card : ℕ) : ℝ) = (L : ℝ) ^ 3 / 2 := by
  have h1 : (zeroField_evenSites L).card = (zeroField_evenSites L)ᶜ.card := by
    refine Finset.card_bij' (fun x _ ↦ x + infraUnit L 0) (fun y _ ↦ y - infraUnit L 0)
      ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_compl, zeroField_dec_add_mem L hev]
      exact not_not.2 hx
    · intro y hy
      rw [zeroField_dec_sub_mem L hev]
      exact Finset.mem_compl.1 hy
    · intro x _
      exact add_sub_cancel_right x _
    · intro y _
      exact sub_add_cancel y _
  have h2 := Finset.card_add_card_compl (zeroField_evenSites L)
  have h3 : Fintype.card (InfraSite L) = L ^ 3 := by simp [InfraSite, ZMod.card]
  have h4 : 2 * (zeroField_evenSites L)ᶜ.card = L ^ 3 := by omega
  have h5 : (2 : ℝ) * (((zeroField_evenSites L)ᶜ.card : ℕ) : ℝ) = (L : ℝ) ^ 3 := by
    exact_mod_cast h4
  linarith

/-- The octahedral partition function is positive. -/
theorem zeroField_dec_octZ_pos (L : ℕ) [NeZero L] (K : ℝ) : 0 < zeroField_octZ L K :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

/-- **(D6)** `Z_L = e^{(N/2) c₀} Z^{oct}_L`. -/
theorem zeroField_decimation_oct (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hev : Even L) (K : ℝ) :
    zeroField_torusZ L K = Real.exp ((L : ℝ) ^ 3 / 2 * zeroField_c0 K) * zeroField_octZ L K := by
  rw [zeroField_decimation L hL hev K, zeroField_octZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h : ∀ y ∈ (zeroField_evenSites L)ᶜ,
      2 * Real.cosh (K * ∑ k, zeroField_nbSpins L τ y k) =
        Real.exp (zeroField_c0 K + (zeroField_c2 K * zeroField_E 2 (zeroField_nbSpins L τ y) +
          zeroField_c4 K * zeroField_E 4 (zeroField_nbSpins L τ y) +
          zeroField_c6 K * zeroField_E 6 (zeroField_nbSpins L τ y))) := by
    intro y _
    have hw := zeroField_walsh K (zeroField_nbSpins L τ y)
      (fun k ↦ spin_eq_one_or_neg_one _ _)
    rw [← Real.exp_log (mul_pos two_pos (Real.cosh_pos (K * ∑ k, zeroField_nbSpins L τ y k))),
      hw]
    congr 1
    ring
  rw [Finset.prod_congr rfl h, ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Real.exp_add, zeroField_dec_card_odd L hev]

/-- **(D7)** the octahedral pressure per retained site exists along even tori and
`ψ = (c₀ + p_oct)/2`. -/
theorem zeroField_oct_pressure {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun m : ℕ ↦ 2 * Real.log (zeroField_octZ (2 * m + 4) K) / ((2 * m + 4 : ℕ) : ℝ) ^ 3)
      atTop (𝓝 (2 * isoPressure K - zeroField_c0 K)) := by
  have h := ((zeroField_torus_pressure_tendsto hK).const_mul 2).sub_const (zeroField_c0 K)
  refine Tendsto.congr (fun m ↦ ?_) h
  have hL : 4 ≤ 2 * m + 4 := by omega
  have hev : Even (2 * m + 4) := ⟨m + 2, by ring⟩
  have hne : (((2 * m + 4 : ℕ) : ℝ)) ^ 3 ≠ 0 := by positivity
  rw [zeroField_decimation_oct (2 * m + 4) hL hev K,
    Real.log_mul (Real.exp_pos _).ne' (zeroField_dec_octZ_pos _ K).ne', Real.log_exp]
  field_simp
  ring

/-! ### The thermal derivative (D8) -/

/-- A sum over all configurations is invariant under flipping the spin at `y`. -/
theorem zeroField_dec_sum_flip {V : Type*} [Fintype V] [DecidableEq V] (y : V)
    (f : Finset V → ℝ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset, f (symmDiff S {y}) =
      ∑ S ∈ (Finset.univ : Finset V).powerset, f S := by
  refine Finset.sum_nbij' (fun S ↦ symmDiff S {y}) (fun S ↦ symmDiff S {y}) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powerset.2 (Finset.subset_univ _)
  · intro S _
    exact Finset.mem_powerset.2 (Finset.subset_univ _)
  · intro S _
    exact symmDiff_symmDiff_cancel_right _ _
  · intro S _
    exact symmDiff_symmDiff_cancel_right _ _
  · intro S _
    rfl

/-- The pointwise identity behind `⟨σ T⟩ = ⟨T tanh(K T)⟩`: for `σ = ±1`,
`σ T e^{KH} - σ T e^{K(H - 2σT)} = T tanh(KT) (e^{KH} + e^{K(H - 2σT)})`. -/
theorem zeroField_dec_flip_alg (H K T σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    σ * T * Real.exp (K * H) + -σ * T * Real.exp (K * (H - 2 * σ * T)) =
      T * Real.tanh (K * T) * Real.exp (K * H) +
        T * Real.tanh (K * T) * Real.exp (K * (H - 2 * σ * T)) := by
  have ht : Real.tanh (K * T) * Real.cosh (K * T) = Real.sinh (K * T) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos (K * T)).ne']
  have h1 : Real.exp (K * H) = Real.exp (K * (H - σ * T)) * Real.exp (K * (σ * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (K * (H - 2 * σ * T)) =
      Real.exp (K * (H - σ * T)) * Real.exp (-(K * (σ * T))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : σ * Real.sinh (K * (σ * T)) = Real.sinh (K * T) := by
    rcases hσ with rfl | rfl
    · simp
    · simp [Real.sinh_neg]
  have hc : Real.cosh (K * (σ * T)) = Real.cosh (K * T) := by
    rcases hσ with rfl | rfl <;> simp
  have e1 : Real.exp (K * (σ * T)) = Real.cosh (K * T) + Real.sinh (K * (σ * T)) := by
    rw [← hc, Real.cosh_add_sinh]
  have e2 : Real.exp (-(K * (σ * T))) = Real.cosh (K * T) - Real.sinh (K * (σ * T)) := by
    rw [← hc, Real.cosh_sub_sinh]
  rw [h1, h2, e1, e2]
  linear_combination (2 * T * Real.exp (K * (H - σ * T))) * hs -
    (2 * T * Real.exp (K * (H - σ * T))) * ht

/-- The flip argument: if `σ` changes sign, `T` is invariant and `H` changes by `-2σT` under
the flip at `y`, then `Σ_S σ T e^{KH} = Σ_S T tanh(KT) e^{KH}`. -/
theorem zeroField_dec_flip_sum {V : Type*} [Fintype V] [DecidableEq V] (y : V) (K : ℝ)
    (σ T H : Finset V → ℝ) (hσ : ∀ S, σ S = 1 ∨ σ S = -1)
    (hσf : ∀ S, σ (symmDiff S {y}) = -σ S) (hT : ∀ S, T (symmDiff S {y}) = T S)
    (hH : ∀ S, H (symmDiff S {y}) = H S - 2 * σ S * T S) :
    ∑ S ∈ (Finset.univ : Finset V).powerset, σ S * T S * Real.exp (K * H S) =
      ∑ S ∈ (Finset.univ : Finset V).powerset,
        T S * Real.tanh (K * T S) * Real.exp (K * H S) := by
  have key : ∀ g : Finset V → ℝ, 2 * ∑ S ∈ (Finset.univ : Finset V).powerset, g S =
      ∑ S ∈ (Finset.univ : Finset V).powerset, (g S + g (symmDiff S {y})) := by
    intro g
    rw [Finset.sum_add_distrib, zeroField_dec_sum_flip y g]
    ring
  have h2 := key fun S ↦ σ S * T S * Real.exp (K * H S)
  have h3 := key fun S ↦ T S * Real.tanh (K * T S) * Real.exp (K * H S)
  have heq : ∑ S ∈ (Finset.univ : Finset V).powerset, (σ S * T S * Real.exp (K * H S) +
      σ (symmDiff S {y}) * T (symmDiff S {y}) * Real.exp (K * H (symmDiff S {y}))) =
      ∑ S ∈ (Finset.univ : Finset V).powerset, (T S * Real.tanh (K * T S) * Real.exp (K * H S) +
        T (symmDiff S {y}) * Real.tanh (K * T (symmDiff S {y})) *
          Real.exp (K * H (symmDiff S {y}))) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hσf, hT, hH]
    exact zeroField_dec_flip_alg (H S) K (T S) (σ S) (hσ S)
  linarith

/-- Flipping the spin at an odd site `y₀` of an even torus changes the bond sum by
`-2 σ_{y₀} T_{y₀}`, `T_{y₀}` the sum of the six neighbour spins. -/
theorem zeroField_dec_energy_flip (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hev : Even L)
    (S : Finset (InfraSite L)) {y₀ : InfraSite L} (hy₀ : y₀ ∉ zeroField_evenSites L) :
    ∑ e ∈ infraEdges L, pairSpin (symmDiff S {y₀}) e = ∑ e ∈ infraEdges L, pairSpin S e -
      2 * spin S y₀ * ∑ k, zeroField_nbSpins L S y₀ k := by
  have hmem : y₀ ∈ (zeroField_evenSites L)ᶜ := Finset.mem_compl.2 hy₀
  have hnb : ∀ y ∈ (zeroField_evenSites L)ᶜ, ∀ k,
      zeroField_nbSpins L (symmDiff S {y₀}) y k = zeroField_nbSpins L S y k := by
    intro y hy k
    refine zeroField_dec_nbSpins_congr L hev (fun x hx ↦ ?_) (Finset.mem_compl.1 hy) k
    have : x ≠ y₀ := fun h ↦ hy₀ (h ▸ hx)
    simp [Finset.mem_symmDiff, this]
  have e1 := Finset.add_sum_erase (zeroField_evenSites L)ᶜ (fun y ↦
    spin (symmDiff S {y₀}) y * ∑ k, zeroField_nbSpins L (symmDiff S {y₀}) y k) hmem
  have e2 := Finset.add_sum_erase (zeroField_evenSites L)ᶜ (fun y ↦
    spin S y * ∑ k, zeroField_nbSpins L S y k) hmem
  have hrest : ∑ y ∈ (zeroField_evenSites L)ᶜ.erase y₀,
      spin (symmDiff S {y₀}) y * ∑ k, zeroField_nbSpins L (symmDiff S {y₀}) y k =
      ∑ y ∈ (zeroField_evenSites L)ᶜ.erase y₀, spin S y * ∑ k, zeroField_nbSpins L S y k := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne := Finset.ne_of_mem_erase hy
    rw [Finset.sum_congr rfl fun k _ ↦ hnb y (Finset.mem_of_mem_erase hy) k, spin_symmDiff]
    simp [spin, hne]
  have h0 : spin (symmDiff S {y₀}) y₀ * ∑ k, zeroField_nbSpins L (symmDiff S {y₀}) y₀ k =
      -(spin S y₀ * ∑ k, zeroField_nbSpins L S y₀ k) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hnb y₀ hmem k, spin_symmDiff]
    simp [spin]
  rw [zeroField_dec_energy L hL hev, zeroField_dec_energy L hL hev]
  linarith

/-- `⟨σ_y T_y⟩ = ⟨T_y tanh(K T_y)⟩` at an odd site `y` of an even torus, `T_y` the sum of
the six neighbour spins. -/
theorem zeroField_dec_gibbs_flip (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hev : Even L) (K : ℝ)
    {y₀ : InfraSite L} (hy₀ : y₀ ∉ zeroField_evenSites L) :
    infraGibbs L K (fun S ↦ spin S y₀ * ∑ k, zeroField_nbSpins L S y₀ k) =
      infraGibbs L K (fun S ↦ (∑ k, zeroField_nbSpins L S y₀ k) *
        Real.tanh (K * ∑ k, zeroField_nbSpins L S y₀ k)) := by
  have hflip := zeroField_dec_flip_sum y₀ K (fun S ↦ spin S y₀)
    (fun S ↦ ∑ k, zeroField_nbSpins L S y₀ k) (fun S ↦ ∑ e ∈ infraEdges L, pairSpin S e)
    (fun S ↦ spin_eq_one_or_neg_one S y₀)
    (fun S ↦ by
      rw [spin_symmDiff]
      simp [spin])
    (fun S ↦ Finset.sum_congr rfl fun k _ ↦
      zeroField_dec_nbSpins_congr L hev (fun x hx ↦ by
        have : x ≠ y₀ := fun h ↦ hy₀ (h ▸ hx)
        simp [Finset.mem_symmDiff, this]) hy₀ k)
    (fun S ↦ zeroField_dec_energy_flip L hL hev S hy₀)
  have hnum : ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
      (spin S y₀ * ∑ k, zeroField_nbSpins L S y₀ k) *
        Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e) =
      ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
        ((∑ k, zeroField_nbSpins L S y₀ k) * Real.tanh (K * ∑ k, zeroField_nbSpins L S y₀ k)) *
          Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e) := by
    simp only [← Finset.mul_sum]
    exact hflip
  show (∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
      (spin S y₀ * ∑ k, zeroField_nbSpins L S y₀ k) *
        Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e)) /
      (∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
        Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e)) = _
  rw [hnum]
  rfl

/-- The torus Gibbs state is additive in the observable. -/
theorem zeroField_dec_gibbs_add (L : ℕ) [NeZero L] (K : ℝ) (A B : Finset (InfraSite L) → ℝ) :
    infraGibbs L K (fun S ↦ A S + B S) = infraGibbs L K A + infraGibbs L K B :=
  infra_graphGibbs_add _ _ _ A B

/-- The torus Gibbs state is homogeneous in the observable. -/
theorem zeroField_dec_gibbs_const_mul (L : ℕ) [NeZero L] (K c : ℝ)
    (A : Finset (InfraSite L) → ℝ) :
    infraGibbs L K (fun S ↦ c * A S) = c * infraGibbs L K A :=
  infra_graphGibbs_const_mul _ _ _ c A

/-- The torus Gibbs state commutes with finite sums of observables. -/
theorem zeroField_dec_gibbs_sum {ι : Type*} (L : ℕ) [NeZero L] (K : ℝ) (s : Finset ι)
    (A : ι → Finset (InfraSite L) → ℝ) :
    infraGibbs L K (fun S ↦ ∑ i ∈ s, A i S) = ∑ i ∈ s, infraGibbs L K (A i) :=
  infra_graphGibbs_sum s _ _ _ A

/-- `⟨σ_y T_y⟩ = 6 ⟨σ₀ σ_{e₀}⟩` on the torus, `T_y` the sum of the six neighbour spins. -/
theorem zeroField_dec_gibbs_six (L : ℕ) [NeZero L] (K : ℝ) (y : InfraSite L) :
    infraGibbs L K (fun S ↦ spin S y * ∑ k, zeroField_nbSpins L S y k) =
      6 * infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) := by
  have h : (fun S : Finset (InfraSite L) ↦ spin S y * ∑ k, zeroField_nbSpins L S y k) =
      fun S ↦ ∑ d : Fin 3, (pairSpin S s(y, y + infraUnit L d) +
        pairSpin S s(y - infraUnit L d, y - infraUnit L d + infraUnit L d)) := by
    funext S
    rw [zeroField_dec_nbSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [sub_add_cancel]
    show spin S y * (spin S (y + infraUnit L d) + spin S (y - infraUnit L d)) =
      spin S y * spin S (y + infraUnit L d) + spin S (y - infraUnit L d) * spin S y
    ring
  rw [h, zeroField_dec_gibbs_sum]
  simp only [zeroField_dec_gibbs_add, zeroField_torus_pair_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For a sum `T = 6 - 2k` of six signs, `T tanh(K T) = Σ_{m ∈ {2,4,6}} m tanh(mK) 1[|T| = m]`
(`x tanh(Kx)` is even). -/
theorem zeroField_dec_tanh_expand (K T : ℝ) (k : ℕ) (hk : k ≤ 6) (hT : T = 6 - 2 * (k : ℝ)) :
    T * Real.tanh (K * T) = ∑ m ∈ ({2, 4, 6} : Finset ℕ), (m : ℝ) * Real.tanh (m * K) *
      (if |T| = (m : ℝ) then 1 else 0) := by
  have habs : T * Real.tanh (K * T) = |T| * Real.tanh (|T| * K) := by
    rcases abs_choice T with h | h
    · rw [h, mul_comm K]
    · rw [h, show -T * K = -(K * T) by ring, Real.tanh_neg]
      ring
  have hval : |T| = 0 ∨ |T| = 2 ∨ |T| = 4 ∨ |T| = 6 := by
    subst hT
    interval_cases k <;> norm_num
  rw [habs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases hval with h | h | h | h <;> rw [h] <;> norm_num

/-- **(D8)** the finite thermal derivative through the decimated local probabilities
`p_m = P(|S_y| = m)`, `y = e₀` (an odd site). -/
theorem zeroField_decimation_deriv (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hev : Even L) (K : ℝ) :
    HasDerivAt (fun K ↦ Real.log (zeroField_torusZ L K) / ((L : ℝ) ^ 3))
      (∑ m ∈ ({2, 4, 6} : Finset ℕ), (m : ℝ) / 2 * Real.tanh (m * K) *
        infraGibbs L K (fun S ↦ if |∑ d : Fin 3, (spin S (infraUnit L 0 + infraUnit L d) +
          spin S (infraUnit L 0 - infraUnit L d))| = (m : ℝ) then 1 else 0)) K := by
  have hL3 : 3 ≤ L := by omega
  have hy : infraUnit L 0 ∉ zeroField_evenSites L := by
    have h0 : (0 : InfraSite L) ∈ zeroField_evenSites L := by
      simp [zeroField_evenSites]
    have h1 := (zeroField_dec_add_mem L hev (0 : InfraSite L) 0).not.2 (not_not.2 h0)
    rwa [zero_add] at h1
  have hpt : (fun S : Finset (InfraSite L) ↦ (∑ k, zeroField_nbSpins L S (infraUnit L 0) k) *
      Real.tanh (K * ∑ k, zeroField_nbSpins L S (infraUnit L 0) k)) =
      fun S ↦ ∑ m ∈ ({2, 4, 6} : Finset ℕ), (m : ℝ) * Real.tanh (m * K) *
        (if |∑ d : Fin 3, (spin S (infraUnit L 0 + infraUnit L d) +
          spin S (infraUnit L 0 - infraUnit L d))| = (m : ℝ) then 1 else 0) := by
    funext S
    obtain ⟨k, hk, hsum, -⟩ := zeroField_dec_signs_count 6
      (zeroField_nbSpins L S (infraUnit L 0)) (fun k ↦ spin_eq_one_or_neg_one _ _)
    rw [← zeroField_dec_nbSum]
    exact zeroField_dec_tanh_expand K _ k hk (by rw [hsum]; norm_num)
  have hval : 6 * infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) =
      ∑ m ∈ ({2, 4, 6} : Finset ℕ), (m : ℝ) * Real.tanh (m * K) *
        infraGibbs L K (fun S ↦ if |∑ d : Fin 3, (spin S (infraUnit L 0 + infraUnit L d) +
          spin S (infraUnit L 0 - infraUnit L d))| = (m : ℝ) then 1 else 0) := by
    rw [← zeroField_dec_gibbs_six L K (infraUnit L 0), zeroField_dec_gibbs_flip L hL3 hev K hy,
      hpt, zeroField_dec_gibbs_sum]
    exact Finset.sum_congr rfl fun m _ ↦ zeroField_dec_gibbs_const_mul L K _ _
  have h := zeroField_torus_hasDerivAt L hL3 K
  have hfin : 3 * infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) =
      ∑ m ∈ ({2, 4, 6} : Finset ℕ), (m : ℝ) / 2 * Real.tanh (m * K) *
        infraGibbs L K (fun S ↦ if |∑ d : Fin 3, (spin S (infraUnit L 0 + infraUnit L d) +
          spin S (infraUnit L 0 - infraUnit L d))| = (m : ℝ) then 1 else 0) := by
    have : ∀ m : ℕ, (m : ℝ) / 2 * Real.tanh (m * K) *
        infraGibbs L K (fun S ↦ if |∑ d : Fin 3, (spin S (infraUnit L 0 + infraUnit L d) +
          spin S (infraUnit L 0 - infraUnit L d))| = (m : ℝ) then 1 else 0) =
        1 / 2 * ((m : ℝ) * Real.tanh (m * K) *
        infraGibbs L K (fun S ↦ if |∑ d : Fin 3, (spin S (infraUnit L 0 + infraUnit L d) +
          spin S (infraUnit L 0 - infraUnit L d))| = (m : ℝ) then 1 else 0)) := fun m ↦ by ring
    simp only [this]
    rw [← Finset.mul_sum, ← hval]
    ring
  rw [← hfin]
  exact h

end

end Ising3D
