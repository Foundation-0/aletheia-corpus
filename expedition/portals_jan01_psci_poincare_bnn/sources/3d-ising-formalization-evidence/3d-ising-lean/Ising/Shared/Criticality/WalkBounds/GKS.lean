import Ising.Shared.Criticality.WalkBounds.Definitions

/-!
# EVAL-HT part A: first Griffiths inequality and the one-bond removal bound

For the finite model `quickEvalHt_gibbs Λ E K` (free spins on `Λ`, plus spins outside, bonds `E`
with couplings `K ≥ 0`):

* `quickEvalHt_sum_prod_spin_nonneg` (first Griffiths inequality): `Σ_S σ_A(S) w(S) ≥ 0` for every
  finite set `A` of sites, by induction on the bonds and
  `exp(K s) = cosh K + s sinh K` (`s = ±1`);
* `quickEvalHt_gibbs_le_erase` (**one-bond removal**): for the bond `b` of the step from `u` to
  `w = u ± e_i`, `⟨σ_u⟩_E ≤ ⟨σ_u⟩_{E - b} + tanh K_i ⟨σ_w⟩_{E - b}`. Exactly,
  `⟨σ_u⟩_E = (⟨σ_u⟩' + t ⟨σ_w⟩') / (1 + t ⟨σ_u σ_w⟩')`, and the denominator is at least `1`;
* `quickEvalHt_gibbs_spin_isolated`: `⟨σ_u⟩_E = 0` if no bond of `E` meets `u ∈ Λ` (spin flip
  at `u`); `quickEvalHt_gibbs_spin_outside`: `⟨σ_u⟩_E = 1` for `u ∉ Λ`.
-/

open Finset

namespace Ising3D

/-! ### Spins, steps and bonds -/

/-- Spins square to one. -/
theorem quickEvalHt_spin_mul_self (S : Finset Site) (z : Site) : spin S z * spin S z = 1 := by
  unfold spin
  split_ifs <;> norm_num

/-- A spin outside the region is `+1`. -/
theorem quickEvalHt_spin_of_notMem {Λ S : Finset Site} (hS : S ∈ Λ.powerset) {z : Site}
    (hz : z ∉ Λ) : spin S z = 1 := by
  have h : z ∉ S := fun h ↦ hz (Finset.mem_powerset.1 hS h)
  simp [spin, h]

/-- `x ≠ x + e_d`. -/
theorem quickEvalHt_ne_add_unitVec (x : Site) (d : Fin 3) : x ≠ x + unitVec d := by
  intro h
  have h' := congrFun h d
  simp [unitVec] at h'

/-- The coupling direction of the bond of a step is the axis of the step. -/
theorem quickEvalHt_bond_snd (u : Site) (e : Fin 3 × Bool) : (quickEvalHt_bond u e).2 = e.1 := by
  unfold quickEvalHt_bond
  split_ifs <;> rfl

/-- The ends of the bond of the step from `u` in the direction `e` are `u` and `step u e`. -/
theorem quickEvalHt_bond_spin (S : Finset Site) (u : Site) (e : Fin 3 × Bool) :
    spin S (quickEvalHt_bond u e).1 * spin S ((quickEvalHt_bond u e).1 +
      unitVec (quickEvalHt_bond u e).2) = spin S u * spin S (quickEvalHt_step u e) := by
  rcases e with ⟨i, s⟩
  cases s
  · simp only [quickEvalHt_bond, quickEvalHt_step, quickEvalHt_vec, Bool.false_eq_true,
      ↓reduceIte, sub_add_cancel, ← sub_eq_add_neg]
    ring
  · simp only [quickEvalHt_bond, quickEvalHt_step, quickEvalHt_vec, ↓reduceIte]

/-- Stepping back: the bond of the reversed step from `step u e` is the bond of the step. -/
theorem quickEvalHt_bond_step_rev (u : Site) (e : Fin 3 × Bool) :
    quickEvalHt_bond (quickEvalHt_step u e) (quickEvalHt_rev e) = quickEvalHt_bond u e := by
  rcases e with ⟨i, s⟩
  cases s
  · simp only [quickEvalHt_bond, quickEvalHt_step, quickEvalHt_vec, quickEvalHt_rev,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
  · simp only [quickEvalHt_bond, quickEvalHt_step, quickEvalHt_vec, quickEvalHt_rev,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]

/-- Distinct directions from `u` cross distinct bonds. -/
theorem quickEvalHt_bond_injective (u : Site) : Function.Injective (quickEvalHt_bond u) := by
  have key : ∀ i j : Fin 3, (u, i) ≠ (u - unitVec j, j) := by
    intro i j h
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    subst h2
    have h3 := congrFun h1 i
    simp [unitVec] at h3
    omega
  rintro ⟨i, s⟩ ⟨j, s'⟩ h
  cases s <;> cases s' <;>
    simp only [quickEvalHt_bond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · rw [h.2]
  · exact absurd (Prod.ext h.1 h.2).symm (key _ _)
  · exact absurd (Prod.ext h.1 h.2) (key _ _)
  · rw [h.2]

/-- Every bond with an end at `u` is the bond of a step from `u`. -/
theorem quickEvalHt_exists_bond_eq {u : Site} {b : Site × Fin 3}
    (h : b.1 = u ∨ b.1 + unitVec b.2 = u) : ∃ e, quickEvalHt_bond u e = b := by
  rcases b with ⟨y, i⟩
  rcases h with h | h
  · exact ⟨(i, true), by simp only [quickEvalHt_bond, ↓reduceIte, ← h]⟩
  · refine ⟨(i, false), ?_⟩
    simp only [quickEvalHt_bond, Bool.false_eq_true, ↓reduceIte, ← h, add_sub_cancel_right]

/-- The weights `t_e = tanh K_i` are nonnegative for `K ≥ 0`. -/
theorem quickEvalHt_t_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (e : Fin 3 × Bool) :
    0 ≤ quickEvalHt_t K e := by
  rw [quickEvalHt_t, Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK _)) (Real.cosh_pos _).le

/-! ### Products of spins -/

/-- `σ_A σ_B = σ_{A Δ B}`, since spins square to one. -/
theorem quickEvalHt_prod_spin_mul (S A B : Finset Site) :
    (∏ x ∈ A, spin S x) * ∏ x ∈ B, spin S x = ∏ x ∈ symmDiff A B, spin S x := by
  have hsq : ∏ x ∈ A ∩ B, spin S x * spin S x = 1 :=
    Finset.prod_eq_one fun x _ ↦ quickEvalHt_spin_mul_self S x
  rw [← Finset.prod_inter_mul_prod_sdiff A B, ← Finset.prod_inter_mul_prod_sdiff B A,
    symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff, Finset.inter_comm B A]
  calc _ = (∏ x ∈ A ∩ B, spin S x * spin S x) *
        ((∏ x ∈ A \ B, spin S x) * ∏ x ∈ B \ A, spin S x) := by
          rw [Finset.prod_mul_distrib]
          ring
    _ = _ := by rw [hsq, one_mul]

/-- Adding a site `a ∉ S` to the minus spins multiplies `σ_A` by `-1` if `a ∈ A`. -/
theorem quickEvalHt_prod_spin_insert {S : Finset Site} {a : Site} (ha : a ∉ S)
    (A : Finset Site) :
    ∏ z ∈ A, spin (insert a S) z = (if a ∈ A then -1 else 1) * ∏ z ∈ A, spin S z := by
  have hne : ∀ z, z ≠ a → spin (insert a S) z = spin S z := fun z hz ↦ by
    simp [spin, hz]
  split_ifs with h
  · rw [← Finset.mul_prod_erase A _ h, ← Finset.mul_prod_erase A _ h,
      Finset.prod_congr rfl fun z hz ↦ hne z (Finset.ne_of_mem_erase hz)]
    have h1 : spin (insert a S) a = -1 := by simp [spin]
    have h2 : spin S a = 1 := by simp [spin, ha]
    rw [h1, h2]
    ring
  · rw [one_mul]
    exact Finset.prod_congr rfl fun z hz ↦ hne z fun h' ↦ h (h' ▸ hz)

/-- Without bonds: `Σ_{S ⊆ Λ} σ_A(S) ≥ 0` (it is `2^{|Λ|}` or `0`). -/
theorem quickEvalHt_sum_prod_spin_base_nonneg (Λ A : Finset Site) :
    0 ≤ ∑ S ∈ Λ.powerset, ∏ z ∈ A, spin S z := by
  induction Λ using Finset.induction_on with
  | empty => simp [spin]
  | insert a Λ ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h : ∀ S ∈ Λ.powerset, ∏ z ∈ A, spin (insert a S) z =
        (if a ∈ A then -1 else 1) * ∏ z ∈ A, spin S z :=
      fun S hS ↦ quickEvalHt_prod_spin_insert (fun h ↦ ha (Finset.mem_powerset.1 hS h)) A
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
    split_ifs <;> linarith

/-! ### Removing one bond -/

/-- `exp(k s) = cosh k + s sinh k` for `s = ±1`. -/
theorem quickEvalHt_exp_mul_sign (k : ℝ) {s : ℝ} (hs : s * s = 1) :
    Real.exp (k * s) = Real.cosh k + Real.sinh k * s := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- **Bond decomposition.** For `b ∈ E` with spin product `s_b = σ_x σ_{x + e_d}`,
`Σ_S A w_E = cosh K_d Σ_S A w_{E - b} + sinh K_d Σ_S A s_b w_{E - b}`. -/
theorem quickEvalHt_sum_erase (Λ : Finset Site) {E : Finset (Site × Fin 3)}
    {b : Site × Fin 3} (hb : b ∈ E) (K : Fin 3 → ℝ) (A : Finset Site → ℝ) :
    quickEvalHt_sum Λ E K A =
      Real.cosh (K b.2) * quickEvalHt_sum Λ (E.erase b) K A +
        Real.sinh (K b.2) * quickEvalHt_sum Λ (E.erase b) K
          (fun S ↦ A S * (spin S b.1 * spin S (b.1 + unitVec b.2))) := by
  unfold quickEvalHt_sum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hE : quickEvalHt_energy E K S = K b.2 * (spin S b.1 * spin S (b.1 + unitVec b.2)) +
      quickEvalHt_energy (E.erase b) K S :=
    (Finset.add_sum_erase E _ hb).symm
  have hs : (spin S b.1 * spin S (b.1 + unitVec b.2)) *
      (spin S b.1 * spin S (b.1 + unitVec b.2)) = 1 := by
    have h1 := quickEvalHt_spin_mul_self S b.1
    have h2 := quickEvalHt_spin_mul_self S (b.1 + unitVec b.2)
    calc _ = (spin S b.1 * spin S b.1) *
          (spin S (b.1 + unitVec b.2) * spin S (b.1 + unitVec b.2)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  rw [hE, Real.exp_add, quickEvalHt_exp_mul_sign _ hs]
  ring

/-- The partition function is positive. -/
theorem quickEvalHt_sum_one_pos (Λ : Finset Site) (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ) :
    0 < quickEvalHt_sum Λ E K fun _ ↦ 1 :=
  Finset.sum_pos (fun S _ ↦ by simpa using Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Λ⟩

/-- **First Griffiths inequality.** For `K ≥ 0` and every finite set `A` of sites,
`Σ_{S ⊆ Λ} σ_A(S) exp(energy_E(S)) ≥ 0`. -/
theorem quickEvalHt_sum_prod_spin_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i)
    (Λ : Finset Site) (E : Finset (Site × Fin 3)) (A : Finset Site) :
    0 ≤ quickEvalHt_sum Λ E K fun S ↦ ∏ z ∈ A, spin S z := by
  induction E using Finset.induction_on generalizing A with
  | empty =>
    simp only [quickEvalHt_sum, quickEvalHt_energy, Finset.sum_empty, Real.exp_zero, mul_one]
    exact quickEvalHt_sum_prod_spin_base_nonneg Λ A
  | insert b E hb ih =>
    rw [quickEvalHt_sum_erase Λ (Finset.mem_insert_self b E), Finset.erase_insert hb]
    have h2 : (fun S ↦ (∏ z ∈ A, spin S z) * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
        fun S ↦ ∏ z ∈ symmDiff A {b.1, b.1 + unitVec b.2}, spin S z := by
      funext S
      rw [← Finset.prod_pair (quickEvalHt_ne_add_unitVec b.1 b.2), quickEvalHt_prod_spin_mul]
    rw [h2]
    have hs : 0 ≤ Real.sinh (K b.2) := Real.sinh_nonneg_iff.2 (hK _)
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih A)) (mul_nonneg hs (ih _))

/-- First Griffiths inequality for a single spin. -/
theorem quickEvalHt_sum_spin_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    (E : Finset (Site × Fin 3)) (u : Site) : 0 ≤ quickEvalHt_sum Λ E K fun S ↦ spin S u := by
  have h := quickEvalHt_sum_prod_spin_nonneg hK Λ E {u}
  simpa only [Finset.prod_singleton] using h

/-- First Griffiths inequality for a pair of distinct spins. -/
theorem quickEvalHt_sum_spin_pair_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i)
    (Λ : Finset Site) (E : Finset (Site × Fin 3)) {u w : Site} (huw : u ≠ w) :
    0 ≤ quickEvalHt_sum Λ E K fun S ↦ spin S u * spin S w := by
  have h := quickEvalHt_sum_prod_spin_nonneg hK Λ E {u, w}
  simpa only [Finset.prod_pair huw] using h

/-- **First Griffiths inequality** `⟨σ_A⟩_{Λ,E,K} ≥ 0` for `K ≥ 0`. -/
theorem quickEvalHt_gibbs_prod_spin_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i)
    (Λ : Finset Site) (E : Finset (Site × Fin 3)) (A : Finset Site) :
    0 ≤ quickEvalHt_gibbs Λ E K fun S ↦ ∏ z ∈ A, spin S z :=
  div_nonneg (quickEvalHt_sum_prod_spin_nonneg hK Λ E A) (quickEvalHt_sum_one_pos Λ E K).le

/-- `⟨σ_u⟩_{Λ,E,K} ≥ 0` for `K ≥ 0`. -/
theorem quickEvalHt_gibbs_spin_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    (E : Finset (Site × Fin 3)) (u : Site) : 0 ≤ quickEvalHt_gibbs Λ E K fun S ↦ spin S u :=
  div_nonneg (quickEvalHt_sum_spin_nonneg hK Λ E u) (quickEvalHt_sum_one_pos Λ E K).le

/-- **One-bond removal.** Let `K ≥ 0` and let `b` be the bond of the step from `u` to
`w = step u e`, `b ∈ E`. Then `⟨σ_u⟩_E ≤ ⟨σ_u⟩_{E - b} + t_e ⟨σ_w⟩_{E - b}` with
`t_e = tanh K_{e.1}`. -/
theorem quickEvalHt_gibbs_le_erase {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    {E : Finset (Site × Fin 3)} {u : Site} {e : Fin 3 × Bool} (he : quickEvalHt_bond u e ∈ E) :
    quickEvalHt_gibbs Λ E K (fun S ↦ spin S u) ≤
      quickEvalHt_gibbs Λ (E.erase (quickEvalHt_bond u e)) K (fun S ↦ spin S u) +
        quickEvalHt_t K e * quickEvalHt_gibbs Λ (E.erase (quickEvalHt_bond u e)) K
          (fun S ↦ spin S (quickEvalHt_step u e)) := by
  set b := quickEvalHt_bond u e with hb
  set w := quickEvalHt_step u e with hw
  have hsb : ∀ S : Finset Site, spin S b.1 * spin S (b.1 + unitVec b.2) =
      spin S u * spin S w := fun S ↦ quickEvalHt_bond_spin S u e
  have hb2 : b.2 = e.1 := quickEvalHt_bond_snd u e
  have huw : u ≠ w := by
    have h := quickEvalHt_ne_add_unitVec b.1 b.2
    intro h'
    rcases e with ⟨i, s⟩
    cases s
    · simp only [hw, quickEvalHt_step, quickEvalHt_vec, Bool.false_eq_true, ↓reduceIte] at h'
      have h'' := congrFun (add_eq_left.1 h'.symm) i
      simp [unitVec] at h''
    · simp only [hw, quickEvalHt_step, quickEvalHt_vec, ↓reduceIte] at h'
      have h'' := congrFun (add_eq_left.1 h'.symm) i
      simp [unitVec] at h''
  have hnum : quickEvalHt_sum Λ E K (fun S ↦ spin S u) =
      Real.cosh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S u) +
        Real.sinh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S w) := by
    have h1 : (fun S ↦ spin S u * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
        fun S ↦ spin S w := by
      funext S
      rw [hsb, ← mul_assoc, quickEvalHt_spin_mul_self, one_mul]
    rw [quickEvalHt_sum_erase Λ he K, h1, hb2]
  have hden : quickEvalHt_sum Λ E K (fun _ ↦ 1) =
      Real.cosh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun _ ↦ 1) +
        Real.sinh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S u * spin S w) := by
    have h1 : (fun S ↦ (1 : ℝ) * (spin S b.1 * spin S (b.1 + unitVec b.2))) =
        fun S ↦ spin S u * spin S w := by
      funext S
      rw [hsb, one_mul]
    rw [quickEvalHt_sum_erase Λ he K, h1, hb2]
  have hc := Real.cosh_pos (K e.1)
  have hs : 0 ≤ Real.sinh (K e.1) := Real.sinh_nonneg_iff.2 (hK _)
  have hZ := quickEvalHt_sum_one_pos Λ (E.erase b) K
  have hu0 := quickEvalHt_sum_spin_nonneg hK Λ (E.erase b) u
  have hw0 := quickEvalHt_sum_spin_nonneg hK Λ (E.erase b) w
  have huw0 := quickEvalHt_sum_spin_pair_nonneg hK Λ (E.erase b) huw
  have ht : quickEvalHt_t K e = Real.sinh (K e.1) / Real.cosh (K e.1) := by
    rw [quickEvalHt_t, Real.tanh_eq_sinh_div_cosh]
  unfold quickEvalHt_gibbs
  rw [hnum, hden, ht]
  have hX : 0 ≤ Real.cosh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S u) +
      Real.sinh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S w) := by positivity
  calc _ ≤ (Real.cosh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S u) +
        Real.sinh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun S ↦ spin S w)) /
          (Real.cosh (K e.1) * quickEvalHt_sum Λ (E.erase b) K (fun _ ↦ 1)) :=
        div_le_div_of_nonneg_left hX (by positivity)
          (le_add_of_nonneg_right (mul_nonneg hs huw0))
    _ = _ := by
        field_simp

/-- **Isolated spin.** If `u ∈ Λ` and no bond of `E` meets `u`, then `Σ_S σ_u w(S) = 0` (flip
the spin at `u`). -/
theorem quickEvalHt_sum_spin_isolated (Λ : Finset Site) {E : Finset (Site × Fin 3)}
    (K : Fin 3 → ℝ) {u : Site} (hu : u ∈ Λ) (hE : ∀ e, quickEvalHt_bond u e ∉ E) :
    quickEvalHt_sum Λ E K (fun S ↦ spin S u) = 0 := by
  have hfar : ∀ b ∈ E, b.1 ≠ u ∧ b.1 + unitVec b.2 ≠ u := by
    intro b hbE
    constructor
    · intro h
      obtain ⟨e, he⟩ := quickEvalHt_exists_bond_eq (b := b) (Or.inl h)
      exact hE e (he ▸ hbE)
    · intro h
      obtain ⟨e, he⟩ := quickEvalHt_exists_bond_eq (b := b) (Or.inr h)
      exact hE e (he ▸ hbE)
  have hen : ∀ S : Finset Site, quickEvalHt_energy E K (insert u S) =
      quickEvalHt_energy E K S := by
    intro S
    refine Finset.sum_congr rfl fun b hbE ↦ ?_
    have h1 := hfar b hbE
    simp [spin, h1.1, h1.2]
  unfold quickEvalHt_sum
  rw [← Finset.insert_erase hu, Finset.sum_powerset_insert (Finset.notMem_erase u Λ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have huS : u ∉ S := fun h ↦ Finset.notMem_erase u Λ (Finset.mem_powerset.1 hS h)
  rw [hen]
  simp [spin, huS]

/-- **Isolated spin.** If `u ∈ Λ` and no bond of `E` meets `u`, then `⟨σ_u⟩_E = 0`. -/
theorem quickEvalHt_gibbs_spin_isolated (Λ : Finset Site) {E : Finset (Site × Fin 3)}
    (K : Fin 3 → ℝ) {u : Site} (hu : u ∈ Λ) (hE : ∀ e, quickEvalHt_bond u e ∉ E) :
    quickEvalHt_gibbs Λ E K (fun S ↦ spin S u) = 0 := by
  rw [quickEvalHt_gibbs, quickEvalHt_sum_spin_isolated Λ K hu hE, zero_div]

/-- **Frozen spin.** For `u ∉ Λ`, `⟨σ_u⟩_E = 1`. -/
theorem quickEvalHt_gibbs_spin_outside (Λ : Finset Site) (E : Finset (Site × Fin 3))
    (K : Fin 3 → ℝ) {u : Site} (hu : u ∉ Λ) :
    quickEvalHt_gibbs Λ E K (fun S ↦ spin S u) = 1 := by
  have h : quickEvalHt_sum Λ E K (fun S ↦ spin S u) = quickEvalHt_sum Λ E K (fun _ ↦ 1) :=
    Finset.sum_congr rfl fun S hS ↦ by simp only [quickEvalHt_spin_of_notMem hS hu]
  rw [quickEvalHt_gibbs, h, div_self (quickEvalHt_sum_one_pos Λ E K).ne']

end Ising3D
