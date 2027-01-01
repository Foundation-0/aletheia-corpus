import Ising.Shared.Pressure.Selection.Geometry

/-!
# The finite structural selector, stage F4: the first level

The exact values `L_1 = 0` and `U_1 = 3 tanh 6K` (`fss_level_one`). At `R = 1` the interior is
the origin (`fss_one_mem_cube`) and the collar consists of its six neighbours, with spin sum
`h` (`fss_one_h`).

* Bound (`fss_one_obj_bounds`): by homogeneity twice the energy of a feasible witness is the
  mean of `σ₀ h` (`fss_one_two_obj`). Pairing every configuration with its flip at the origin
  (`fss_one_sum_flip`) and using the balance equation (`fss_one_balance`, `fss_one_pair`), the
  pair of `S` contributes `a (1 - e^{-2Ka}) P(S)` with `a = σ₀ h`, of mass `(1 + e^{-2Ka}) P(S)`,
  and `0 ≤ a (1 - e^{-2Ka}) ≤ 6 tanh(6K) (1 + e^{-2Ka})` for `|a| ≤ 6`
  (`fss_one_scalar_bounds`). Hence `0 ≤ e(P) ≤ 3 tanh 6K`.
* Witnesses (`fss_one_wit`, `fss_one_wit_mem`): a fixed collar configuration `τ` with the centre
  spin distributed according to its Gibbs conditional law. The collar `τ = {e_0, e_1, e_2}` has
  `h = 0` and gives energy `0` (`fss_one_wit_zero`); the all-plus collar gives energy
  `3 tanh 6K` (`fss_one_wit_top`).
-/

open Filter Topology MeasureTheory

namespace Ising3D

noncomputable section

/-! ### The star of the origin -/

/-- The interior at the first level is the origin. -/
theorem fss_one_mem_cube {x : Site} : x ∈ cube (1 - 1) ↔ x = 0 := by
  rw [fss_mem_cube]
  constructor
  · intro h
    funext i
    have := h i
    simp only [Nat.sub_self, Nat.cast_zero, neg_zero] at this
    simp only [Pi.zero_apply]
    omega
  · rintro rfl i
    simp

/-- The origin lies in `Ω_1`. -/
theorem fss_one_zero_mem_omega : (0 : Site) ∈ fss_omega 1 :=
  fss_cube_subset_omega 1 (fss_zero_mem_cube _)

/-- A unit vector is not the origin. -/
theorem fss_one_unitVec_ne_zero (d : Fin 3) : unitVec d ≠ 0 := by
  intro h
  have := congrFun h d
  simp [unitVec] at this

/-- The opposite of a unit vector is not the origin. -/
theorem fss_one_neg_unitVec_ne_zero (d : Fin 3) : -unitVec d ≠ 0 :=
  neg_ne_zero.2 (fss_one_unitVec_ne_zero d)

/-- The sum `h(S) = Σ_d (σ_{e_d} + σ_{-e_d})` of the six neighbour spins of the origin. -/
def fss_one_h (S : Finset Site) : ℝ := ∑ d : Fin 3, (spin S (unitVec d) + spin S (-unitVec d))

/-- The neighbour sum does not see the spin at the origin. -/
theorem fss_one_h_flip (S : Finset Site) : fss_one_h (symmDiff S {0}) = fss_one_h S := by
  unfold fss_one_h
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [fss_spin_flip, fss_one_unitVec_ne_zero, fss_one_neg_unitVec_ne_zero, ↓reduceIte]

/-- The neighbour sum is unchanged when the origin is added to the minus set. -/
theorem fss_one_h_insert (τ : Finset Site) : fss_one_h (insert 0 τ) = fss_one_h τ := by
  unfold fss_one_h
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [spin_insert_of_ne τ (fss_one_unitVec_ne_zero d),
    spin_insert_of_ne τ (fss_one_neg_unitVec_ne_zero d)]

/-- `|h| ≤ 6`. -/
theorem fss_one_abs_h_le (S : Finset Site) : |fss_one_h S| ≤ 6 := by
  unfold fss_one_h
  calc |∑ d : Fin 3, (spin S (unitVec d) + spin S (-unitVec d))|
      ≤ ∑ d : Fin 3, |spin S (unitVec d) + spin S (-unitVec d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
        refine (abs_add_le _ _).trans ?_
        rw [abs_spin, abs_spin]
        norm_num
    _ = 6 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num

/-- Flipping the origin maps the configurations of `Ω_1` to themselves. -/
theorem fss_one_flip_mem {S : Finset Site} (hS : S ∈ (fss_omega 1).powerset) :
    symmDiff S {0} ∈ (fss_omega 1).powerset := by
  rw [Finset.mem_powerset] at hS ⊢
  intro y hy
  rcases Finset.mem_symmDiff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
  · exact hS h
  · rw [Finset.mem_singleton.1 h]
    exact fss_one_zero_mem_omega

/-- The flip of the origin permutes the configurations of `Ω_1`. -/
theorem fss_one_sum_flip (F : Finset Site → ℝ) :
    ∑ S ∈ (fss_omega 1).powerset, F (symmDiff S {0}) = ∑ S ∈ (fss_omega 1).powerset, F S :=
  Finset.sum_nbij' (fun S ↦ symmDiff S {0}) (fun S ↦ symmDiff S {0})
    (fun _ hS ↦ fss_one_flip_mem hS) (fun _ hS ↦ fss_one_flip_mem hS)
    (fun _ _ ↦ symmDiff_symmDiff_cancel_right _ _)
    (fun _ _ ↦ symmDiff_symmDiff_cancel_right _ _) (fun _ _ ↦ rfl)

/-! ### The scalar inequality -/

/-- `1 - e^{-2x} = tanh x · (1 + e^{-2x})`. -/
theorem fss_one_tanh_identity (x : ℝ) :
    1 - Real.exp (-2 * x) = Real.tanh x * (1 + Real.exp (-2 * x)) := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have he : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, eq_div_iff hc, he, Real.sinh_eq,
    Real.cosh_eq]
  linear_combination (-Real.exp (-x)) * h1

/-- For `K ≥ 0` and `|a| ≤ 6`: `0 ≤ a (1 - e^{-2Ka}) ≤ 6 tanh(6K) (1 + e^{-2Ka})`, that is,
`0 ≤ a tanh(Ka) ≤ 6 tanh 6K`. -/
theorem fss_one_scalar_bounds {K a : ℝ} (hK : 0 ≤ K) (ha : |a| ≤ 6) :
    0 ≤ a * (1 - Real.exp (-2 * (K * a))) ∧
      a * (1 - Real.exp (-2 * (K * a))) ≤
        6 * Real.tanh (6 * K) * (1 + Real.exp (-2 * (K * a))) := by
  have hE : 0 < 1 + Real.exp (-2 * (K * a)) := by positivity
  have hmono : ∀ {u v : ℝ}, u ≤ v → Real.tanh u ≤ Real.tanh v := fun {u v} h ↦ by
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (real_tanh_lt_tanh h').le
  have hat : 0 ≤ a * Real.tanh (K * a) ∧ a * Real.tanh (K * a) ≤ 6 * Real.tanh (6 * K) := by
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    rcases le_total 0 a with h0 | h0
    · have ht0 : 0 ≤ Real.tanh (K * a) := adcs_tanh_nonneg (mul_nonneg hK h0)
      have ht1 : Real.tanh (K * a) ≤ Real.tanh (6 * K) := hmono (by
        have := mul_le_mul_of_nonneg_left h2 hK
        linarith)
      exact ⟨mul_nonneg h0 ht0, mul_le_mul h2 ht1 ht0 (by norm_num)⟩
    · have e : a * Real.tanh (K * a) = -a * Real.tanh (K * -a) := by
        rw [mul_neg, Real.tanh_neg]
        ring
      have h0' : 0 ≤ -a := by linarith
      have ht0 : 0 ≤ Real.tanh (K * -a) := adcs_tanh_nonneg (mul_nonneg hK h0')
      have ht1 : Real.tanh (K * -a) ≤ Real.tanh (6 * K) := hmono (by
        have := mul_le_mul_of_nonneg_left (show -a ≤ 6 by linarith) hK
        linarith)
      rw [e]
      exact ⟨mul_nonneg h0' ht0, mul_le_mul (by linarith) ht1 ht0 (by norm_num)⟩
  rw [fss_one_tanh_identity (K * a)]
  constructor
  · calc (0 : ℝ) ≤ a * Real.tanh (K * a) * (1 + Real.exp (-2 * (K * a))) :=
          mul_nonneg hat.1 hE.le
      _ = a * (Real.tanh (K * a) * (1 + Real.exp (-2 * (K * a)))) := by ring
  · calc a * (Real.tanh (K * a) * (1 + Real.exp (-2 * (K * a))))
        = a * Real.tanh (K * a) * (1 + Real.exp (-2 * (K * a))) := by ring
      _ ≤ 6 * Real.tanh (6 * K) * (1 + Real.exp (-2 * (K * a))) :=
          mul_le_mul_of_nonneg_right hat.2 hE.le

/-! ### The bound for every feasible witness -/

/-- The balance equation at the origin, in terms of the neighbour sum `h`. -/
theorem fss_one_balance {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible 1 K)
    {S : Finset Site} (hS : S ∈ (fss_omega 1).powerset) :
    P (symmDiff S {0}) = Real.exp (-2 * (K * (spin S 0 * fss_one_h S))) * P S := by
  obtain ⟨-, -, -, hbal, -⟩ := hP
  have e : -2 * K * spin S 0 *
      ∑ d : Fin 3, (spin S (0 + unitVec d) + spin S (0 - unitVec d)) =
      -2 * (K * (spin S 0 * fss_one_h S)) := by
    simp only [fss_one_h, zero_add, zero_sub]
    ring
  rw [hbal 0 (fss_zero_mem_cube _) S hS, e]

/-- A configuration and its flip at the origin: their joint contribution to the mean of `σ₀ h`
is `a (1 - e^{-2Ka}) P(S)` and their joint mass is `(1 + e^{-2Ka}) P(S)`, `a = σ₀(S) h(S)`. -/
theorem fss_one_pair {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible 1 K)
    {S : Finset Site} (hS : S ∈ (fss_omega 1).powerset) :
    P S * (spin S 0 * fss_one_h S) +
        P (symmDiff S {0}) * (spin (symmDiff S {0}) 0 * fss_one_h (symmDiff S {0})) =
      P S * (spin S 0 * fss_one_h S *
        (1 - Real.exp (-2 * (K * (spin S 0 * fss_one_h S))))) ∧
    P S + P (symmDiff S {0}) =
      P S * (1 + Real.exp (-2 * (K * (spin S 0 * fss_one_h S)))) := by
  have hs0 : spin (symmDiff S {0}) 0 = -spin S 0 := by
    rw [fss_spin_flip]
    simp
  rw [fss_one_balance hP hS, fss_one_h_flip, hs0]
  constructor <;> ring

/-- By homogeneity, twice the energy of a first-level witness is the mean of `σ₀ h`. -/
theorem fss_one_two_obj {K : ℝ} {P : Finset Site → ℝ} (hP : P ∈ fss_feasible 1 K) :
    2 * fss_obj 1 P = ∑ S ∈ (fss_omega 1).powerset, P S * (spin S 0 * fss_one_h S) := by
  obtain ⟨-, -, -, -, hhom⟩ := hP
  have h1 : ∀ d : Fin 3, fss_mean 1 P (0 - unitVec d, d) = fss_mean 1 P (0, d) := fun d ↦
    hhom _ (fss_star_mem_bonds (R := 1) (fss_zero_mem_cube _) d).2
  have h2 : 2 * fss_obj 1 P =
      ∑ d : Fin 3, (fss_mean 1 P (0, d) + fss_mean 1 P (0 - unitVec d, d)) := by
    simp only [h1, fss_obj, ← two_mul, Finset.mul_sum]
  rw [h2]
  simp only [fss_mean, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [fss_one_h, bondSpin, Finset.mul_sum, zero_add, zero_sub, neg_add_cancel]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Every first-level feasible energy lies in `[0, 3 tanh 6K]`. -/
theorem fss_one_obj_bounds {K : ℝ} (hK : 0 ≤ K) {P : Finset Site → ℝ}
    (hP : P ∈ fss_feasible 1 K) :
    0 ≤ fss_obj 1 P ∧ fss_obj 1 P ≤ 3 * Real.tanh (6 * K) := by
  have h2 := fss_one_two_obj hP
  have hflip : ∑ S ∈ (fss_omega 1).powerset,
      P (symmDiff S {0}) * (spin (symmDiff S {0}) 0 * fss_one_h (symmDiff S {0})) =
      ∑ S ∈ (fss_omega 1).powerset, P S * (spin S 0 * fss_one_h S) :=
    fss_one_sum_flip fun S ↦ P S * (spin S 0 * fss_one_h S)
  have hPflip := fss_one_sum_flip P
  obtain ⟨-, hnn, hsum, -, -⟩ := id hP
  have hab : ∀ S : Finset Site, |spin S 0 * fss_one_h S| ≤ 6 := fun S ↦ by
    rw [abs_mul, abs_spin, one_mul]
    exact fss_one_abs_h_le S
  have h4 : 4 * fss_obj 1 P = ∑ S ∈ (fss_omega 1).powerset,
      (P S * (spin S 0 * fss_one_h S) +
        P (symmDiff S {0}) * (spin (symmDiff S {0}) 0 * fss_one_h (symmDiff S {0}))) := by
    rw [Finset.sum_add_distrib, hflip, ← h2]
    ring
  have hmass : ∑ S ∈ (fss_omega 1).powerset, (P S + P (symmDiff S {0})) = 2 := by
    rw [Finset.sum_add_distrib, hPflip, hsum]
    norm_num
  have hlow : ∀ S ∈ (fss_omega 1).powerset,
      0 ≤ P S * (spin S 0 * fss_one_h S) +
        P (symmDiff S {0}) * (spin (symmDiff S {0}) 0 * fss_one_h (symmDiff S {0})) := by
    intro S hS
    rw [(fss_one_pair hP hS).1]
    exact mul_nonneg (hnn S hS) (fss_one_scalar_bounds hK (hab S)).1
  have hupp : ∀ S ∈ (fss_omega 1).powerset,
      P S * (spin S 0 * fss_one_h S) +
        P (symmDiff S {0}) * (spin (symmDiff S {0}) 0 * fss_one_h (symmDiff S {0})) ≤
      6 * Real.tanh (6 * K) * (P S + P (symmDiff S {0})) := by
    intro S hS
    rw [(fss_one_pair hP hS).1, (fss_one_pair hP hS).2]
    calc P S * (spin S 0 * fss_one_h S *
          (1 - Real.exp (-2 * (K * (spin S 0 * fss_one_h S)))))
        ≤ P S * (6 * Real.tanh (6 * K) *
          (1 + Real.exp (-2 * (K * (spin S 0 * fss_one_h S))))) :=
          mul_le_mul_of_nonneg_left (fss_one_scalar_bounds hK (hab S)).2 (hnn S hS)
      _ = 6 * Real.tanh (6 * K) *
          (P S * (1 + Real.exp (-2 * (K * (spin S 0 * fss_one_h S))))) := by ring
  constructor
  · have := Finset.sum_nonneg hlow
    linarith
  · have := Finset.sum_le_sum hupp
    rw [← Finset.mul_sum, hmass, ← h4] at this
    linarith

/-! ### The two-point witnesses -/

/-- The two-point vector with mass `p` on the configuration `τ` and mass `q` on `τ ∪ {0}`
(a fixed collar configuration `τ`, the centre spin plus with probability `p`). -/
def fss_one_wit (τ : Finset Site) (p q : ℝ) (S : Finset Site) : ℝ :=
  if S = τ then p else if S = insert 0 τ then q else 0

/-- The two-point vector at `τ`. -/
theorem fss_one_wit_self (τ : Finset Site) (p q : ℝ) : fss_one_wit τ p q τ = p := by
  simp [fss_one_wit]

/-- The two-point vector at `τ ∪ {0}`. -/
theorem fss_one_wit_insert {τ : Finset Site} (h0 : (0 : Site) ∉ τ) (p q : ℝ) :
    fss_one_wit τ p q (insert 0 τ) = q := by
  simp [fss_one_wit, h0]

/-- The two-point vector vanishes off `τ` and `τ ∪ {0}`. -/
theorem fss_one_wit_of_ne {τ S : Finset Site} (h1 : S ≠ τ) (h2 : S ≠ insert 0 τ) (p q : ℝ) :
    fss_one_wit τ p q S = 0 := by
  simp [fss_one_wit, h1, h2]

/-- Flipping the origin exchanges `τ` and `τ ∪ {0}`. -/
theorem fss_one_symmDiff_eq {τ : Finset Site} (h0 : (0 : Site) ∉ τ) :
    symmDiff τ {0} = insert 0 τ ∧ symmDiff (insert 0 τ) {0} = τ := by
  have h1 : symmDiff τ {0} = insert 0 τ := by
    ext y
    rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hy : y = 0
    · subst hy
      simp [h0]
    · simp [hy]
  refine ⟨h1, ?_⟩
  rw [← h1, symmDiff_symmDiff_cancel_right]

/-- Sums against the two-point vector. -/
theorem fss_one_sum_wit {τ : Finset Site} (hτ : τ ⊆ fss_omega 1) (h0 : (0 : Site) ∉ τ)
    (p q : ℝ) (f : Finset Site → ℝ) :
    ∑ S ∈ (fss_omega 1).powerset, fss_one_wit τ p q S * f S =
      p * f τ + q * f (insert 0 τ) := by
  have hne : τ ≠ insert 0 τ := fun h ↦ h0 (by
    rw [h]
    exact Finset.mem_insert_self 0 τ)
  have hsub : ({τ, insert 0 τ} : Finset (Finset Site)) ⊆ (fss_omega 1).powerset := by
    intro S hS
    rw [Finset.mem_insert, Finset.mem_singleton] at hS
    rw [Finset.mem_powerset]
    rcases hS with rfl | rfl
    · exact hτ
    · exact Finset.insert_subset fss_one_zero_mem_omega hτ
  rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
  · rw [fss_one_wit_self, fss_one_wit_insert h0]
  · intro S _ hS
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [fss_one_wit_of_ne hS.1 hS.2, zero_mul]

/-- **The two-point witnesses.** Let `τ` be a collar configuration (`0 ∉ τ ⊆ Ω_1`) and `p, q ≥ 0`
with `p + q = 1`, `q = e^{-2K h(τ)} p` (the centre spin has its Gibbs conditional law) and
`(p - q) σ_{-e_d}(τ) = (p - q) σ_{e_d}(τ)` for every `d`. Then the two-point vector is a
feasible witness of level one, with energy `Σ_d (p - q) σ_{e_d}(τ)`. -/
theorem fss_one_wit_mem {K : ℝ} {τ : Finset Site} (hτ : τ ⊆ fss_omega 1)
    (h0 : (0 : Site) ∉ τ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hbal : q = Real.exp (-2 * (K * fss_one_h τ)) * p)
    (hhom : ∀ d : Fin 3, (p - q) * spin τ (-unitVec d) = (p - q) * spin τ (unitVec d)) :
    fss_one_wit τ p q ∈ fss_feasible 1 K ∧
      fss_obj 1 (fss_one_wit τ p q) = ∑ d : Fin 3, (p - q) * spin τ (unitVec d) := by
  have hs : spin τ 0 = 1 := by simp [spin, h0]
  have hs' : spin (insert 0 τ) 0 = -1 := by simp [spin]
  have hsd := fss_one_symmDiff_eq h0
  have hτ' : insert 0 τ ⊆ fss_omega 1 := Finset.insert_subset fss_one_zero_mem_omega hτ
  have hmean0 : ∀ d : Fin 3,
      fss_mean 1 (fss_one_wit τ p q) (0, d) = (p - q) * spin τ (unitVec d) := by
    intro d
    rw [fss_mean, fss_one_sum_wit hτ h0 p q (bondSpin (0, d))]
    simp only [bondSpin, zero_add, hs, hs', spin_insert_of_ne τ (fss_one_unitVec_ne_zero d)]
    ring
  have hmean1 : ∀ d : Fin 3,
      fss_mean 1 (fss_one_wit τ p q) (0 - unitVec d, d) = (p - q) * spin τ (-unitVec d) := by
    intro d
    rw [fss_mean, fss_one_sum_wit hτ h0 p q (bondSpin (0 - unitVec d, d))]
    simp only [bondSpin, zero_sub, neg_add_cancel, hs, hs',
      spin_insert_of_ne τ (fss_one_neg_unitVec_ne_zero d)]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    have h1 : S ≠ τ := fun h ↦ hS (by
      rw [h]
      exact Finset.mem_powerset.2 hτ)
    have h2 : S ≠ insert 0 τ := fun h ↦ hS (by
      rw [h]
      exact Finset.mem_powerset.2 hτ')
    exact fss_one_wit_of_ne h1 h2 p q
  · intro S _
    simp only [fss_one_wit]
    split_ifs
    exacts [hp, hq, le_rfl]
  · have h := fss_one_sum_wit hτ h0 p q fun _ ↦ 1
    simp only [mul_one] at h
    rw [h, hpq]
  · intro x hx S _
    rw [fss_one_mem_cube] at hx
    subst hx
    have e : -2 * K * spin S 0 *
        ∑ d : Fin 3, (spin S (0 + unitVec d) + spin S (0 - unitVec d)) =
        -2 * (K * (spin S 0 * fss_one_h S)) := by
      simp only [fss_one_h, zero_add, zero_sub]
      ring
    rw [e]
    by_cases h1 : S = τ
    · rw [h1, hsd.1, fss_one_wit_insert h0, fss_one_wit_self, hs, one_mul]
      exact hbal
    · by_cases h2 : S = insert 0 τ
      · rw [h2, hsd.2, fss_one_wit_insert h0, fss_one_wit_self, hs', fss_one_h_insert, hbal,
          ← mul_assoc, ← Real.exp_add]
        have e0 : -2 * (K * (-1 * fss_one_h τ)) + -2 * (K * fss_one_h τ) = 0 := by ring
        rw [e0, Real.exp_zero, one_mul]
      · rw [fss_one_wit_of_ne h1 h2, mul_zero]
        refine fss_one_wit_of_ne (fun h ↦ h2 ?_) (fun h ↦ h1 ?_) p q
        · rw [← hsd.1, ← h, symmDiff_symmDiff_cancel_right]
        · rw [← hsd.2, ← h, symmDiff_symmDiff_cancel_right]
  · rintro ⟨y, d⟩ hb
    rw [fss_mem_bonds_iff, fss_one_mem_cube, fss_one_mem_cube] at hb
    rcases hb with hb | hb
    · have hy : y = 0 := hb
      rw [hy]
    · have hy : y = 0 - unitVec d := eq_sub_of_add_eq hb
      rw [hy]
      show fss_mean 1 (fss_one_wit τ p q) (0 - unitVec d, d) =
        fss_mean 1 (fss_one_wit τ p q) (0, d)
      rw [hmean1 d, hmean0 d]
      exact hhom d
  · simp only [fss_obj, hmean0]

/-- The collar configuration `τ₀ = {e_0, e_1, e_2}` (three minus and three plus neighbours). -/
def fss_one_tau : Finset Site := Finset.univ.image unitVec

/-- The spins of `τ₀`: minus at `e_d`, plus at `-e_d`, and the origin is not in `τ₀`. -/
theorem fss_one_tau_spin (d : Fin 3) :
    spin fss_one_tau (unitVec d) = -1 ∧ spin fss_one_tau (-unitVec d) = 1 := by
  have h1 : unitVec d ∈ fss_one_tau := Finset.mem_image_of_mem _ (Finset.mem_univ d)
  have h2 : -unitVec d ∉ fss_one_tau := by
    intro h
    obtain ⟨d', -, h'⟩ := Finset.mem_image.1 h
    have := congrFun h' d
    by_cases hdd : d = d' <;> simp [unitVec, hdd] at this
  simp [spin, h1, h2]

/-- **The witness of energy zero**: the collar `τ₀` (`h = 0`) with a uniform centre spin. -/
theorem fss_one_wit_zero (K : ℝ) :
    fss_one_wit fss_one_tau (1 / 2) (1 / 2) ∈ fss_feasible 1 K ∧
      fss_obj 1 (fss_one_wit fss_one_tau (1 / 2) (1 / 2)) = 0 := by
  have hτ : fss_one_tau ⊆ fss_omega 1 := by
    intro y hy
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hy
    simpa using fss_add_mem_omega (R := 1) (fss_zero_mem_cube _) d
  have h0 : (0 : Site) ∉ fss_one_tau := by
    intro h
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h
    exact fss_one_unitVec_ne_zero d hd
  have hh : fss_one_h fss_one_tau = 0 := by
    unfold fss_one_h
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [(fss_one_tau_spin d).1, (fss_one_tau_spin d).2]
    norm_num
  obtain ⟨hmem, hobj⟩ := fss_one_wit_mem (K := K) hτ h0 (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hh]; simp) (fun d ↦ by simp)
  refine ⟨hmem, ?_⟩
  rw [hobj]
  simp

/-- **The witness of maximal energy**: all collar spins plus, the centre spin with its Gibbs
conditional law of mean `tanh 6K`. -/
theorem fss_one_wit_top (K : ℝ) :
    fss_one_wit ∅ (Real.exp (6 * K) / (2 * Real.cosh (6 * K)))
        (Real.exp (-(6 * K)) / (2 * Real.cosh (6 * K))) ∈ fss_feasible 1 K ∧
      fss_obj 1 (fss_one_wit ∅ (Real.exp (6 * K) / (2 * Real.cosh (6 * K)))
        (Real.exp (-(6 * K)) / (2 * Real.cosh (6 * K)))) = 3 * Real.tanh (6 * K) := by
  have hc : 0 < 2 * Real.cosh (6 * K) := mul_pos two_pos (Real.cosh_pos _)
  have hs : ∀ y : Site, spin (∅ : Finset Site) y = 1 := fun y ↦ by simp [spin]
  have hh : fss_one_h ∅ = 6 := by
    unfold fss_one_h
    simp only [hs]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  obtain ⟨hmem, hobj⟩ := fss_one_wit_mem (K := K) (τ := ∅) (Finset.empty_subset _)
    (Finset.notMem_empty _) (p := Real.exp (6 * K) / (2 * Real.cosh (6 * K)))
    (q := Real.exp (-(6 * K)) / (2 * Real.cosh (6 * K)))
    (div_nonneg (Real.exp_pos _).le hc.le) (div_nonneg (Real.exp_pos _).le hc.le)
    (by
      rw [← add_div, div_eq_one_iff_eq hc.ne', Real.cosh_eq]
      ring)
    (by
      rw [hh, ← mul_div_assoc, ← Real.exp_add]
      congr 2
      ring)
    (fun d ↦ by rw [hs, hs])
  refine ⟨hmem, ?_⟩
  rw [hobj]
  simp only [hs, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, ← sub_div]
  rw [div_div]
  norm_num

/-! ### The first level -/

/-- **(B) The first level.** `L_1(K) = 0` and `U_1(K) = 3 tanh 6K` for `K ≥ 0`. -/
theorem fss_level_one {K : ℝ} (hK : 0 ≤ K) :
    fss_L 1 K = 0 ∧ fss_U 1 K = 3 * Real.tanh (6 * K) := by
  obtain ⟨hm0, ho0⟩ := fss_one_wit_zero K
  obtain ⟨hm1, ho1⟩ := fss_one_wit_top K
  constructor
  · refine le_antisymm ((fss_L_le_obj hm0).trans_eq ho0) ?_
    refine le_csInf ⟨_, _, hm0, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (fss_one_obj_bounds hK hP).1
  · refine le_antisymm ?_ (ho1.symm.le.trans (fss_obj_le_U hm1))
    refine csSup_le ⟨_, _, hm0, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (fss_one_obj_bounds hK hP).2

end

end Ising3D
