import Conjectures.Green12Spectral.Neg
import Conjectures.Green12Spectral.Trace

/-!
# The odd-cycle count of the ladder from the spectrum
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

theorem odd_pt (L : ℝ) (n : ℕ) (hn : Even n) (l : ℝ) (hl : |l| ≤ L) :
    -(L ^ n * (max (-l) 0) ^ 5) ≤ l ^ (n + 5) := by
  have hL : 0 ≤ L := (abs_nonneg l).trans hl
  rcases le_total 0 l with h | h
  · have : max (-l) 0 = 0 := max_eq_right (by linarith)
    rw [this]
    have : 0 ≤ l ^ (n + 5) := pow_nonneg h _
    simpa using this
  · have h1 : max (-l) 0 = -l := max_eq_left (by linarith)
    rw [h1]
    have ht : -l ≤ L := by rw [abs_of_nonpos h] at hl; exact hl
    have h2 : l ^ (n + 5) = -((-l) ^ n * (-l) ^ 5) := by
      have : l = -(-l) := by ring
      rw [pow_add]
      have e1 : l ^ n = (-l) ^ n := by
        rw [← hn.neg_pow l]
      have e2 : l ^ 5 = -((-l) ^ 5) := by
        have : (-l) ^ 5 = -(l ^ 5) := by ring
        rw [this]; ring
      rw [e1, e2]; ring
    rw [h2, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ht n) (pow_nonneg (by linarith) 5)

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (H : Host X Y)

include H in
theorem nonempty_prod : Nonempty (X × Y) := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := H.he1
    simp at this
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := H.hf1
    simp at this
  obtain ⟨x⟩ := hX
  obtain ⟨y⟩ := hY
  exact ⟨(x, y)⟩

theorem abs_le_top (lam : X × Y → ℝ) (w : X × Y → X × Y → ℝ)
    (horth : ∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0)
    (heig : ∀ j a, ∑ b, H.Tt a b * w j b = lam j * w j a) (L : ℝ) (hL : ∀ j, lam j ≤ L)
    (j : X × Y) : |lam j| ≤ L := by
  set u : X × Y → ℝ := fun a => |w j a| with hu
  have h1 : lam j = quad H.Tt (w j) := (quad_eig_self H.Tt lam w horth heig j).symm
  have h2 : |quad H.Tt (w j)| ≤ quad H.Tt u := by
    unfold quad
    calc |∑ p, ∑ q, w j p * H.Tt p q * w j q|
        ≤ ∑ p, |∑ q, w j p * H.Tt p q * w j q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ∑ q, |w j p * H.Tt p q * w j q| :=
          Finset.sum_le_sum (fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ p, ∑ q, u p * H.Tt p q * u q := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
          simp only [hu, abs_mul]
          rw [abs_of_nonneg (H.Tt_nonneg p q)]
  have h3 : quad H.Tt u ≤ L := by
    unfold quad
    rw [eig_quad H.Tt lam w horth heig u]
    have hpars := eig_parseval w horth u u
    have hu1 : ∑ a, u a * u a = 1 := by
      have : ∀ a, u a * u a = w j a * w j a := fun a => by simp only [hu]; exact abs_mul_abs_self _
      simp_rw [this]; simpa using horth j j
    calc ∑ k, lam k * (∑ a, w k a * u a) ^ 2 ≤ ∑ k, L * (∑ a, w k a * u a) ^ 2 :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hL k) (sq_nonneg _))
      _ = L * ∑ k, (∑ a, w k a * u a) * (∑ a, w k a * u a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = L := by rw [← hpars, hu1, mul_one]
  rw [h1]
  exact h2.trans h3

theorem spectral_core {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (hB : OpB H.gh s)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 11 / 8)
    (ha : ∀ σ : ℝ, 0 ≤ σ → σ ≤ s → σ ^ 5 * (1 - σ) ^ 5 ≤ α ^ 5 * σ ^ 4)
    (hb : (H.C * s) ^ 3 * H.Mc s * s ≤ β ^ 5)
    (n : ℕ) (hn : Even n) :
    (1 + H.xx) ^ n * ((1 + H.xx) ^ 5 - (11 / 8) ^ 5 * H.xx) ≤ H.ladder (n + 4) := by
  have := H.nonempty_prod
  obtain ⟨S⟩ := exists_svd H.gh
  have hx : H.xx = ∑ k, S.sig k ^ 4 := S.sum_gram_sq
  have hx0 : 0 ≤ H.xx := by rw [hx]; exact Finset.sum_nonneg (fun k _ => by positivity)
  obtain ⟨lamT, w, hw, hweig⟩ := exists_eig H.Tt H.Tt_symm
  have hlad : H.ladder (n + 4) = ∑ j, lamT j ^ (n + 5) := by
    rw [H.ladder_eq_cyc]
    exact cyc_sum_eig H.Tt H.Tt_symm lamT w hw hweig (n + 4)
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ lamT
    (Finset.univ_nonempty : (Finset.univ : Finset (X × Y)).Nonempty)
  set L := lamT j0 with hLdef
  have hLle : ∀ j, lamT j ≤ L := fun j => hj0 j (Finset.mem_univ j)
  have hLx : 1 + H.xx ≤ L := by
    have h1 := H.quad_Tt_rho S
    unfold quad at h1
    rw [eig_quad H.Tt lamT w hw hweig H.rho] at h1
    have hpars := eig_parseval w hw H.rho H.rho
    have hρ : ∑ a, H.rho a * H.rho a = 1 := H.ip_rho_rho
    rw [← h1]
    calc ∑ k, lamT k * (∑ a, w k a * H.rho a) ^ 2 ≤ ∑ k, L * (∑ a, w k a * H.rho a) ^ 2 :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hLle k) (sq_nonneg _))
      _ = L * ∑ k, (∑ a, w k a * H.rho a) * (∑ a, w k a * H.rho a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = L := by rw [← hpars, hρ, mul_one]
  have hLpos : 0 < L := by linarith
  have habs : ∀ j, |lamT j| ≤ L := fun j => H.abs_le_top lamT w hw hweig L hLle j
  have hneg := H.neg_bound S hs hs1 hB α β hα hβ ha hb lamT w hw hweig
  rw [← hx] at hneg
  have hc : (α + β) ^ 5 ≤ (11 / 8) ^ 5 := pow_le_pow_left₀ (by positivity) hαβ 5
  have hN : ∑ j, (max (-lamT j) 0) ^ 5 ≤ (11 / 8) ^ 5 * H.xx :=
    hneg.trans (mul_le_mul_of_nonneg_right hc hx0)
  -- trace lower bound
  have hg : ∀ j, 0 ≤ lamT j ^ (n + 5) + L ^ n * (max (-lamT j) 0) ^ 5 := by
    intro j
    have := odd_pt L n hn (lamT j) (habs j)
    linarith
  have hsum : L ^ (n + 5) ≤ ∑ j, lamT j ^ (n + 5) + L ^ n * ∑ j, (max (-lamT j) 0) ^ 5 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have := Finset.single_le_sum (f := fun j => lamT j ^ (n + 5) + L ^ n * (max (-lamT j) 0) ^ 5)
      (fun j _ => hg j) (Finset.mem_univ j0)
    have e : max (-lamT j0) 0 = 0 := max_eq_right (by linarith)
    simp only [e] at this
    simpa using this
  have hLn : 0 ≤ L ^ n := by positivity
  have h1 : L ^ n * (L ^ 5 - (11 / 8) ^ 5 * H.xx) ≤ H.ladder (n + 4) := by
    rw [hlad]
    have := mul_le_mul_of_nonneg_left hN hLn
    have e : L ^ (n + 5) = L ^ n * L ^ 5 := pow_add _ _ _
    nlinarith
  -- monotonicity in L
  have hL0 : (11 / 8 : ℝ) ^ 5 * H.xx ≤ (1 + H.xx) ^ 5 := by
    have hb := one_add_mul_le_pow (a := H.xx) (by linarith) 5
    have h5 : (11 / 8 : ℝ) ^ 5 ≤ 5 := by norm_num
    have := mul_le_mul_of_nonneg_right h5 hx0
    push_cast at hb
    linarith
  refine le_trans ?_ h1
  have hLx5 : (1 + H.xx) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by linarith) hLx 5
  have hLxn : (1 + H.xx) ^ n ≤ L ^ n := pow_le_pow_left₀ (by linarith) hLx n
  exact mul_le_mul hLxn (by linarith) (by linarith) hLn

end Host

end Green12Spectral
