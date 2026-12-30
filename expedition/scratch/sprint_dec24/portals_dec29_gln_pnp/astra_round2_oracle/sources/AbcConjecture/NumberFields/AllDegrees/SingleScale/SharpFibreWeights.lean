import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone Hadamard

namespace LiftSharp
section Weights
variable {n : ℕ} (j : Fin n)
theorem lev_top (l : ℕ) : lev (fun i => planeWeight j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [lev, Finset.sum_eq_single j (fun i _ h => by simp [planeWeight, h]) (by simp)]
  simp [planeWeight]
theorem sum_bot {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem lev_bot (l : ℕ) : lev (fun i => planeWeight j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [lev, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [planeWeight, if_true]; split_ifs <;> rfl, sum_bot j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem interlace : Interlace (fun i => planeWeight j (false, i)) fun i => planeWeight j (true, i) := fun l => by
  simp only [lev_top, lev_bot]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem mass_sub (κ : ℝ) :
    Heights.mass n κ (fun i => planeWeight j (false, i)) - Heights.mass n κ (fun i => planeWeight j (true, i)) = κ := by
  rw [Heights.mass, Heights.mass, Finset.sum_eq_single j (fun i _ h => by simp [planeWeight, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [planeWeight, if_true]; split_ifs <;> simp, sum_bot j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [planeWeight]
    ring
  · simp [planeWeight, Nat.eq_zero_of_not_pos h]
theorem gramDist_planeWeight_sq_bounds {A : Host} (S : Window A n) :
    S.κ ≤ gd S (planeWeight j) 0 ^ 2 ∧ gd S (planeWeight j) 0 ^ 2 ≤ n * S.κ * (∑ q, (planeWeight j q : ℝ)) ^ 2 := by
  have k0 := S.κ_nonneg
  have g0 : ∀ x y, 0 ≤ gram Bool n S.κ x y := fun x y => by unfold gram; split_ifs <;> positivity
  have g1 : ∀ x y, gram Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold gram
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ k0
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (planeWeight j x : ℝ) * gram Bool n S.κ x y * planeWeight j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g0 x y)) (NNReal.coe_nonneg _)
  simp only [gd, Gam, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (planeWeight j x : ℝ) * gram Bool n S.κ x y * planeWeight j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [planeWeight, gram, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left k0 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (planeWeight j x).coe_nonneg (planeWeight j y).coe_nonneg)
    linarith
end Weights

def plane {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def share {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem pulls_shift {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    Pulls (fun v => v + shift N v) (plane w 0) (plane w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [form, plane, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem map_plane {A : Host} {𝒜 : Type} (P : A.FieldPair) (w : 𝒜 → A.O) (s : A.O) :
    (Matrix.of fun α l => P.2 (plane w s α l)) =
      shearRows (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (plane w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [plane, shearRows]
theorem sum_ite_two {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_share (K : ℕ) : ∑ v : Fin (K + 2), (share v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold share; split_ifs <;> simp, sum_ite_two]
  ring
theorem sum_labels_ge (half : HalfLabels) {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (r0 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, nrm (z v) = r) (hy : ∀ v, nrm (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (share v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_ite_two]
    field_simp
    ring
  · have tri := dist_triangle (u v) (share v • y v) (z v)
    have hu := hu v
    unfold share at tri hu
    split_ifs at tri hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at tri hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) r0.le
    · have := half (y v) (z v) r e (hz v) (hd v) r0 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) r0.le
theorem mul_sub_le {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (k0 : 0 ≤ k) (e0 : 0 ≤ e) (lam0 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (G0 : 0 ≤ G) (G1 : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg k0 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos lam0)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) k0
end LiftSharp

end AbcNumberFields.DegreeFree.Layer
