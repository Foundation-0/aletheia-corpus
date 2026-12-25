import Conjectures.Green12Spectral.Interp
import Conjectures.Green12Spectral.Hs

/-!
# The `ℓ¹`-column bound for the two-factor matrix
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (H : Host X Y) (S : SVDData H.gh)

/-- The kernel `∑ᵢ cᵢ fᵢ(a) gᵢ(d)`. -/
noncomputable def Hc (c : Y → ℝ) (a : X) (d : Y) : ℝ := ∑ i, c i * S.fv i a * S.gv i d

theorem Hc_opV (c : Y → ℝ) (hc : ∀ i, |c i| ≤ 1) : OpV (H.Hc S c) 1 := by
  intro ψ
  set t : Y → ℝ := fun i => ∑ d, S.gv i d * ψ d with ht
  have h1 : ∀ a, ∑ d, H.Hc S c a d * ψ d = ∑ i, (c i * t i) * S.fv i a := by
    intro a
    unfold Hc
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [ht]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  have h2 : ∑ a, (∑ i, (c i * t i) * S.fv i a) ^ 2 =
      ∑ i, (if 0 < S.sig i then (c i * t i) ^ 2 else 0) := by
    have h3 : ∀ a, (∑ i, (c i * t i) * S.fv i a) ^ 2 =
        ∑ i, ∑ l, (c i * t i) * (c l * t l) * (S.fv i a * S.fv l a) := by
      intro a
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
    simp_rw [h3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    have h4 : ∀ l, ∑ a, (c i * t i) * (c l * t l) * (S.fv i a * S.fv l a) =
        (c i * t i) * (c l * t l) * (if i = l ∧ 0 < S.sig i then 1 else 0) := by
      intro l; rw [← S.fv_orth i l]; exact (Finset.mul_sum _ _ _).symm
    simp_rw [h4]
    rw [Finset.sum_eq_single i]
    · by_cases hi : 0 < S.sig i <;> simp [hi, sq]
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  have h5 : ∑ i, t i ^ 2 ≤ ∑ d, ψ d ^ 2 := by
    have := bessel_orth Finset.univ S.gv (fun _ => (1 : ℝ)) (fun _ _ => one_pos)
      (fun k _ l _ hkl => by rw [S.gv_orth k l]; simp [hkl])
      (fun k _ => by rw [S.gv_orth k k]; simp) ψ
    simpa [sq, ht] using this
  have h6 : ∑ i, (if 0 < S.sig i then (c i * t i) ^ 2 else 0) ≤ ∑ i, t i ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs
    · have : (c i) ^ 2 ≤ 1 := by
        have := hc i
        nlinarith [abs_nonneg (c i), sq_abs (c i)]
      calc (c i * t i) ^ 2 = c i ^ 2 * t i ^ 2 := by ring
        _ ≤ 1 * t i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = _ := one_mul _
    · exact sq_nonneg _
  simp_rw [h1]
  rw [h2, one_pow, one_mul]
  exact h6.trans h5

variable (z : X × Y → X × Y → ℝ)

theorem Kgen (c : Y → ℝ) (j : X × Y) :
    ∑ i, c i * H.Kij S z i j =
      ∑ a, ∑ b, ∑ c', ∑ d, (z j (a, b) * H.r (a, b)) * (z j (c', d) * H.r (c', d)) *
        H.Hc S c a d * H.gh c' b := by
  unfold Kij Hc
  have h1 : ∀ i, c i * ∑ p : X × Y, ∑ q : X × Y, z j p * z j q *
      (H.r p * H.r q * (S.fv i p.1 * S.gv i q.2) * H.gh q.1 p.2) =
      ∑ a, ∑ b, ∑ c', ∑ d, (z j (a, b) * H.r (a, b)) * (z j (c', d) * H.r (c', d)) *
        (c i * S.fv i a * S.gv i d) * H.gh c' b := by
    intro i
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun d _ => ?_))))
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem mass_le (j : X × Y) (hz : ∑ p, z j p * z j p = 1) :
    ∑ a, ∑ b, (z j (a, b) * H.r (a, b)) ^ 2 ≤ H.C := by
  have h1 : ∑ a, ∑ b, (z j (a, b) * H.r (a, b)) ^ 2 =
      ∑ p : X × Y, z j p * z j p * H.W p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have := H.r_sq (a, b)
    calc (z j (a, b) * H.r (a, b)) ^ 2 = z j (a, b) * z j (a, b) * (H.r (a, b) * H.r (a, b)) := by
          ring
      _ = _ := by rw [this]
  rw [h1]
  calc ∑ p : X × Y, z j p * z j p * H.W p.1 p.2 ≤ ∑ p : X × Y, z j p * z j p * H.C :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (H.hWC p.1 p.2)
          (mul_self_nonneg _))
    _ = H.C := by rw [← Finset.sum_mul, hz, one_mul]

theorem Ka_bound {s : ℝ} (hs : 0 ≤ s) (hT : OpT H.gh s) (j : X × Y)
    (hz : ∑ p, z j p * z j p = 1) : ∑ i, |H.Kij S z i j| ≤ H.C * s := by
  set c : Y → ℝ := fun i => sgn (H.Kij S z i j) with hcdef
  have h1 : ∑ i, |H.Kij S z i j| = ∑ i, c i * H.Kij S z i j :=
    Finset.sum_congr rfl (fun i _ => (sgn_mul_self _).symm)
  rw [h1, H.Kgen S z c j]
  have h2 := tri_bound (fun a b => z j (a, b) * H.r (a, b)) (H.Hc S c) H.gh 1 s zero_le_one hs
    (H.Hc_opV S c (fun i => abs_sgn_le _)) hT
  have h3 := H.mass_le z j hz
  have h4 : 0 ≤ 1 * s := by linarith
  calc _ ≤ |∑ a, ∑ b, ∑ c', ∑ d, (z j (a, b) * H.r (a, b)) * (z j (c', d) * H.r (c', d)) *
        H.Hc S c a d * H.gh c' b| := le_abs_self _
    _ ≤ 1 * s * ∑ a, ∑ b, (z j (a, b) * H.r (a, b)) ^ 2 := h2
    _ ≤ 1 * s * H.C := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

theorem Hc_sq (c : Y → ℝ) : ∑ a, ∑ d, H.Hc S c a d ^ 2 ≤ ∑ i, c i ^ 2 := by
  have h1 : ∀ a d, H.Hc S c a d ^ 2 =
      ∑ i, ∑ l, (c i * c l) * (S.fv i a * S.fv l a) * (S.gv i d * S.gv l d) := by
    intro a d
    unfold Hc
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
  have h2 : ∑ a, ∑ d, H.Hc S c a d ^ 2 =
      ∑ i, c i ^ 2 * (∑ a, S.fv i a * S.fv i a) := by
    simp_rw [h1]
    calc ∑ a, ∑ d, ∑ i, ∑ l, (c i * c l) * (S.fv i a * S.fv l a) * (S.gv i d * S.gv l d)
        = ∑ a, ∑ i, ∑ l, ∑ d, (c i * c l) * (S.fv i a * S.fv l a) * (S.gv i d * S.gv l d) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ a, ∑ i, (c i * c i) * (S.fv i a * S.fv i a) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
          rw [Finset.sum_eq_single i]
          · rw [← Finset.mul_sum, S.gv_orth i i]; simp
          · intro l _ hl
            rw [← Finset.mul_sum, S.gv_orth i l]; simp [Ne.symm hl]
          · simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [h2]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := S.fv_orth i i
  have h3 : ∑ a, S.fv i a * S.fv i a ≤ 1 := by
    rw [this]; split_ifs <;> norm_num
  calc c i ^ 2 * ∑ a, S.fv i a * S.fv i a ≤ c i ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := mul_one _

variable (horth : ∀ j k, ∑ a, z j a * z k a = if j = k then 1 else 0)

include horth in
theorem Kb_bound {s : ℝ} (hs : 0 ≤ s) (hT : OpT H.gh s) (c : Y → ℝ) :
    ∑ j, (∑ i, c i * H.Kij S z i j) ^ 2 ≤ H.Mc s * ∑ i, c i ^ 2 := by
  set Φ : (X × Y) × (X × Y) → ℝ := fun pq =>
    H.r pq.1 * H.r pq.2 * H.Hc S c pq.1.1 pq.2.2 * H.gh pq.2.1 pq.1.2 with hΦ
  have hK : ∀ j, ∑ i, c i * H.Kij S z i j =
      ∑ pq : (X × Y) × (X × Y), (z j pq.1 * z j pq.2) * Φ pq := by
    intro j
    rw [H.Kgen S z c j]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun d _ => ?_))))
    simp only [hΦ]
    ring
  have hB := bessel_orth (Finset.univ : Finset (X × Y)) (fun j (pq : (X × Y) × (X × Y)) =>
      z j pq.1 * z j pq.2) (fun _ => (1 : ℝ)) (fun _ _ => one_pos)
    (fun k _ l _ hkl => by
      rw [Fintype.sum_prod_type]
      simp only []
      have : ∀ a b, z k a * z k b * (z l a * z l b) = (z k a * z l a) * (z k b * z l b) :=
        fun a b => by ring
      simp_rw [this]
      rw [← Finset.sum_mul_sum, horth k l]; simp [hkl])
    (fun k _ => by
      rw [Fintype.sum_prod_type]
      simp only []
      have : ∀ a b, z k a * z k b * (z k a * z k b) = (z k a * z k a) * (z k b * z k b) :=
        fun a b => by ring
      simp_rw [this]
      rw [← Finset.sum_mul_sum, horth k k]; simp) Φ
  simp_rw [hK]
  have hΦ2 : ∑ pq : (X × Y) × (X × Y), Φ pq * Φ pq =
      ∑ a, ∑ b, ∑ c', ∑ d, H.W a b * H.W c' d * H.Hc S c a d ^ 2 * H.gh c' b ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun d _ => ?_))))
    simp only [hΦ]
    have h1 := H.r_sq (a, b)
    have h2 := H.r_sq (c', d)
    calc H.r (a, b) * H.r (c', d) * H.Hc S c a d * H.gh c' b *
          (H.r (a, b) * H.r (c', d) * H.Hc S c a d * H.gh c' b)
        = (H.r (a, b) * H.r (a, b)) * (H.r (c', d) * H.r (c', d)) * H.Hc S c a d ^ 2 *
          H.gh c' b ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  have hs' := H.hs_bound hs hT (H.Hc S c)
  simp only [div_one] at hB
  calc ∑ j, (∑ pq : (X × Y) × (X × Y), z j pq.1 * z j pq.2 * Φ pq) ^ 2
      ≤ ∑ pq : (X × Y) × (X × Y), Φ pq * Φ pq := by simpa using hB
    _ ≤ H.Mc s * ∑ a, ∑ d, H.Hc S c a d ^ 2 := by rw [hΦ2]; exact hs'
    _ ≤ H.Mc s * ∑ i, c i ^ 2 :=
        mul_le_mul_of_nonneg_left (H.Hc_sq S c) (H.Mc_nonneg s hs)

include horth in
theorem lam5_bound {s : ℝ} (hs : 0 ≤ s) (hT : OpT H.gh s)
    (lam : X × Y → ℝ) (heig : ∀ j a, ∑ b, H.Ss a b * z j b = lam j * z j a) :
    ∑ j, |lam j| ^ 5 ≤ (H.C * s) ^ 3 * H.Mc s * ∑ i, S.sig i ^ 5 := by
  have hC := H.C_ge_one
  have hM := H.Mc_nonneg s hs
  have hrt := rt_ineq (H.Kij S z) S.sig S.sig_nonneg (H.C * s) (Real.sqrt (H.Mc s))
    (by positivity) (Real.sqrt_nonneg _)
    (fun j => H.Ka_bound S z hs hT j (by simpa using horth j j))
    (fun c => by
      rw [Real.sq_sqrt hM]
      exact H.Kb_bound S z horth hs hT c)
  rw [Real.sq_sqrt hM] at hrt
  have : ∀ j, lam j = ∑ i, S.sig i * H.Kij S z i j := fun j => H.lam_eq S lam z horth heig j
  simp_rw [this]
  exact hrt

end Host

end Green12Spectral
