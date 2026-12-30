import Mathlib.Basic.NNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.Valuation.Basic
namespace PCurvatureTheory.Frob.Near
open Polynomial Matrix Finset
open scoped PowerSeries NNReal
variable {K μ : Type} [Field K] (v : Valuation K ℝ≥0)

def InitialCoeffsLe (W : ℕ) (c : ℝ≥0) (y : K⟦X⟧) : Prop := ∀ k < W, v (y.coeff k) ≤ c

def CoeffsBoundGaussNorm [Fintype μ] (n W : ℕ) (B : ℝ≥0) (y : μ → K⟦X⟧) : Prop :=
  ∀ (h : μ → K⟦X⟧) (c : ℝ≥0), (∀ i, ∀ k > n, (h i).coeff k = 0) → InitialCoeffsLe v W c (∑ i, h i * y i) → ∀ i k, v ((h i).coeff k) ≤ B * c

theorem natCast_le (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => exact Nat.cast_succ (R := K) n ▸ v.map_add_le ih (by simp)

variable {v} {W n p : ℕ} {c d : ℝ≥0}

namespace InitialCoeffsLe
variable {y z : K⟦X⟧}

theorem sub (h : InitialCoeffsLe v W c y) (h' : InitialCoeffsLe v W c z) : InitialCoeffsLe v W c (y - z) := fun k l => by simpa using v.map_sub_le (h k l) (h' k l)

theorem sum {s : Finset μ} {y : μ → K⟦X⟧} (h : ∀ i, InitialCoeffsLe v W c (y i)) : InitialCoeffsLe v W c (∑ i ∈ s, y i) := fun k l => by
  simpa using v.map_sum_le fun i _ => h i k l

theorem mul (h : InitialCoeffsLe v W 1 y) (h' : InitialCoeffsLe v W c z) : InitialCoeffsLe v W c (y * z) := fun k l => by
  rw [PowerSeries.coeff_mul]
  refine v.map_sum_le fun i hi => ?_
  rw [mem_antidiagonal] at hi
  simpa using mul_le_mul' (h i.1 (by omega)) (h' i.2 (by omega))

theorem C_mul (h : InitialCoeffsLe v W c y) (t : K) : InitialCoeffsLe v W (v t * c) (.C t * y) := fun k l => by simpa using mul_le_mul' le_rfl (h k l)

theorem X_pow : InitialCoeffsLe v W 1 (.X ^ n) := fun k _ => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> simp

theorem mono {W'} (h : InitialCoeffsLe v W c y) (l : W' ≤ W) (l' : c ≤ d) : InitialCoeffsLe v W' d y := fun k hk => (h k (by omega)).trans l'

theorem derivative (h : InitialCoeffsLe v (W + 1) c y) : InitialCoeffsLe v W c y.derivative := fun k l => by
  simpa [PowerSeries.coeff_derivative] using mul_le_mul' (h (k + 1) (by omega)) (natCast_le v (k + 1))

theorem expand (h : InitialCoeffsLe v W c y) (hp : p ≠ 0) : InitialCoeffsLe v (p * W) c (y.expand p hp) := fun k l => by
  rw [PowerSeries.coeff_expand]
  split_ifs
  exacts [h _ (Nat.div_lt_of_lt_mul l), by simp]

end InitialCoeffsLe

variable [Fintype μ] {y : μ → K⟦X⟧}

theorem CoeffsBoundGaussNorm.expand (H : CoeffsBoundGaussNorm v n W d y) (hp : p ≠ 0) : CoeffsBoundGaussNorm v (p * n) (p * W) d fun i => (y i).expand p hp := by
  intro h c deg le i k
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < p ∧ k = p * m + r := ⟨_, _, Nat.mod_lt k (by omega), (Nat.div_add_mod k p).symm⟩
  have part (f y : K⟦X⟧) (m) : (.mk (fun m => f.coeff (p * m + r)) * y).coeff m = (f * y.expand p hp).coeff (p * m + r) := by
    simp only [PowerSeries.coeff_mul]
    refine sum_of_injOn (fun x => (p * x.1 + r, p * x.2)) (fun a _ b _ e => by simpa [hp, Prod.ext_iff] using e)
      (fun a e => by simp only [mem_coe, mem_antidiagonal] at e ⊢; rw [← e]; ring) (fun ⟨a, b⟩ e ne => ?_) (by simp)
    rw [PowerSeries.coeff_expand_of_not_dvd, mul_zero]
    rintro ⟨b, rfl⟩
    rw [mem_antidiagonal] at e
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ m by by_contra!; nlinarith)
    exact ne ⟨(s, b), by simp [add_comm], Prod.ext (by dsimp at e ⊢; linarith) rfl⟩
  simpa using H (fun i => .mk fun m => (h i).coeff (p * m + r)) c (fun i k l => by simpa using deg i _ (by nlinarith))
    (fun k l => by simpa only [map_sum, part] using le (p * k + r) (by nlinarith)) i m

variable [DecidableEq μ]

theorem sign_smul (σ : Equiv.Perm μ) (x : K) : v (σ.sign • x) = v x := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

theorem det_le {N : Matrix μ μ K} {c : μ → ℝ≥0} (h : ∀ i j, v (N i j) ≤ c j) : v N.det ≤ ∏ j, c j := by
  rw [det_apply]
  exact v.map_sum_le fun σ _ => by rw [sign_smul, map_prod]; gcongr; apply h

theorem det_eq_one {U : Matrix μ μ K} (r : μ → ℕ) (le : ∀ i j, v (U i j) ≤ 1) (one : ∀ i, U i i = 1)
    (lt : ∀ i j, i ≠ j → r i ≤ r j → v (U i j) < 1) : v U.det = 1 := by
  rw [det_apply, ← add_sum_erase _ _ (mem_univ 1)]
  simp only [Equiv.Perm.sign_one, Equiv.Perm.one_apply, one, prod_const_one, one_smul]
  refine v.map_one_add_of_lt (v.map_sum_lt one_ne_zero fun σ hσ => ?_)
  obtain ⟨i, hi, max⟩ := exists_max_image σ.support r (by simpa [nonempty_iff_ne_empty] using hσ)
  rw [sign_smul, map_prod, ← mul_prod_erase _ _ (mem_univ i)]
  exact (mul_le_of_le_one_right' (prod_le_one fun _ _ => le _ _)).trans_lt
    (lt _ _ (Equiv.Perm.mem_support.1 hi) (max _ (Equiv.Perm.apply_mem_support.2 hi)))

noncomputable def jets {α : Type} (y : μ → K⟦X⟧) (n : ℕ) (ρ : α → ℕ) : Matrix α (μ × Fin n) K := .of fun s t => (.X ^ t.2.1 * y t.1).coeff (ρ s)

omit [DecidableEq μ] in
theorem jets_mulVec {α : Type} (ρ : α → ℕ) {h : μ → K⟦X⟧} (deg : ∀ i, ∀ k ≥ n, (h i).coeff k = 0) (s : α) :
    (jets y n ρ *ᵥ fun t => (h t.1).coeff t.2) s = (∑ i, h i * y i).coeff (ρ s) := by
  have (i : μ) : h i = ∑ k ∈ range n, .C ((h i).coeff k) * .X ^ k := by
    ext k
    simpa [PowerSeries.coeff_X_pow] using deg i k
  conv_rhs => enter [2, 2, i]; rw [this, sum_range, sum_mul]
  simp only [mulVec, dotProduct, jets, of_apply, Fintype.sum_prod_type, map_sum, mul_assoc, PowerSeries.coeff_C_mul]
  simp only [mul_comm]

theorem minor_le (hy : ∀ i, InitialCoeffsLe v W 1 (y i)) {ρ : μ × Fin (2 * n) → ℕ} (hρ : ∀ s, ρ s < W) {h : μ → K⟦X⟧} {a : μ} {k : ℕ}
    (deg : ∀ i, ∀ k > n, (h i).coeff k = 0) (le : ∀ i k, v ((h i).coeff k) ≤ 1) (one : (h a).coeff k = 1)
    (lt : ∀ i, ∀ l < k, v ((h i).coeff l) < 1) (small : InitialCoeffsLe v W c (∑ i, h i * y i)) : v (jets y (2 * n) ρ).det ≤ c ^ n := by
  have hk : k ≤ n := not_lt.1 fun l => by simp [deg a k l] at one
  let Q (t : μ × Fin (2 * n)) := t.1 = a ∧ k ≤ t.2 ∧ t.2 < k + n
  let U : Matrix (μ × Fin (2 * n)) (μ × Fin (2 * n)) K :=
    .of fun s t => if Q t then (.X ^ (t.2 - k) * h s.1).coeff s.2 else if s = t then 1 else 0
  have hU : v U.det = 1 := by
    refine det_eq_one (fun t => 2 * t.2 + if t.1 = a then 0 else 1) (fun s t => ?_) (fun t => ?_) (fun s t ne r => ?_) <;>
      simp only [U, of_apply, PowerSeries.coeff_X_pow_mul']
    · split_ifs <;> simp [le]
    · by_cases q : Q t
      · simp [q, q.1, Nat.sub_sub_self q.2.1, one]
      · simp [q]
    · simp only [ne, ↓reduceIte]
      split_ifs with q l
      · exact lt _ _ (by simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at ne; grind)
      all_goals simp
  have : v (jets y (2 * n) ρ * U).det ≤ ∏ t, if Q t then c else 1 := det_le fun s t => by
    by_cases q : Q t <;> simp only [Matrix.mul_apply, U, of_apply, q, ↓reduceIte]
    · refine (congrArg v (jets_mulVec ρ (h := fun i => .X ^ (t.2 - k) * h i) (fun i l hl => ?_) s)).trans_le ?_
      · simp [PowerSeries.coeff_X_pow_mul', deg i (l - (t.2 - k)) (by have := q.2; omega)]
      · simpa only [mul_assoc, mul_sum] using InitialCoeffsLe.X_pow.mul small _ (hρ s)
    · simpa [jets] using InitialCoeffsLe.X_pow.mul (hy t.1) _ (hρ s)
  have card : #{t | Q t} = n := card_eq_of_bijective (fun i l => (a, ⟨k + i, by omega⟩))
    (fun t q => by obtain ⟨rfl, _, _⟩ := (mem_filter.1 q).2; exact ⟨t.2 - k, by omega, by ext <;> simp; omega⟩)
    (fun i l => by simpa [Q]) (by simp)
  simpa [hU, prod_ite, card] using this

theorem firm_of_large_minor (hy : ∀ i, InitialCoeffsLe v W 1 (y i)) {ρ : μ × Fin (2 * n) → ℕ} (hρ : ∀ s, ρ s < W) (hn : n ≠ 0)
    (big : 1 ≤ d ^ n * v (jets y (2 * n) ρ).det) : CoeffsBoundGaussNorm v n W d y := by
  classical
  intro h c deg small i l
  have : ∃ k a, ∀ i l, v ((h i).coeff l) ≤ v ((h a).coeff k) := by
    have : Nonempty μ := ⟨i⟩
    obtain ⟨t, ht⟩ := Finite.exists_max fun t : μ × Fin (n + 1) => v ((h t.1).coeff t.2)
    exact ⟨t.2, t.1, fun i l => if hl : l < n + 1 then ht (i, ⟨l, hl⟩) else by simp [deg i l (by omega)]⟩
  obtain ⟨a, max⟩ := Nat.find_spec this
  refine (max i l).trans ?_
  generalize ht : (h a).coeff (Nat.find this) = t at max
  rcases eq_or_ne t 0 with rfl | ne
  · simp
  have pos : 0 < v t := v.pos_iff.2 ne
  have := minor_le hy hρ (h := fun i => .C t⁻¹ * h i) (a := a) (k := Nat.find this) (c := v t⁻¹ * c) (fun i k l => by simp [deg i k l])
    (fun i k => by simpa [inv_mul_le_iff₀ pos] using max i k) (by simp [ht, ne])
    (fun i k l => by simpa [inv_mul_lt_iff₀ pos] using not_le.1 fun le => Nat.find_min this l ⟨i, fun _ _ => (max _ _).trans le⟩)
    (by simpa only [mul_assoc, mul_sum] using small.C_mul t⁻¹)
  have := big.trans (mul_le_mul' le_rfl this)
  rwa [← mul_pow, one_le_pow_iff_of_nonneg (by positivity) hn, mul_left_comm, map_inv₀, le_inv_mul_iff₀ pos, mul_one] at this

end PCurvatureTheory.Frob.Near
