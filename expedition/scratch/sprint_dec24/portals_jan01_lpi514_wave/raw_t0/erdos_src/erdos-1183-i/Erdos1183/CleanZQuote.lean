import Erdos1183.CleanZFresh

/-!
A sparse surrogate has already averaged its independent mask.
The resulting query therefore depends on just the previous word
and target. It can be charged row by row against earlier weights.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s b L d : ℕ} {K ι : Type*} [Fintype K] [DecidableEq K]
    {z : ℝ} {key : Fin s → K} {hr : z/2 ∈ Set.Icc (0:ℝ) 1}

def quoteZ (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (key : Fin s → K) (b L : ℕ)
    (w u : Word s) :=
  8^b * (toss K hr).P (coarse key w u b L)

theorem quoteZ_nn (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (key : Fin s → K) (b L : ℕ)
    (w u : Word s) : 0 ≤ quoteZ hr key b L w u :=
  mul_nonneg (by positivity) ((toss K hr).P_nn _)

theorem quoteZ_short (hd : Double key) (hb : 80*(b:ℝ) ≤ z*s)
    (w u : Word s) : quoteZ hr key b L w u ≤ Real.exp (-z*s/32) := by
  refine le_trans ?_ (compressed_price hb)
  exact mul_le_mul_of_nonneg_left
    (((toss K hr).P_mono coarse_sub).trans ((sparse_sites hd hr b).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))) (by positivity)

variable [Fintype ι] [DecidableEq ι] {a : Fresh s ι} {p : Bank ι}
    {old ext : Finset ι} {f : (ι → Bool) → ℝ}
    {W U : (ι → Bool) → Word s} {n : ℝ}

theorem Fresh.Valid.quote_price (v : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hf : Reads old f) (hnf : ∀ x, 0 ≤ f x) (ha : Disjoint old a.scope)
    (hw : Reads ext W) (hu : Reads ext U) (hd : Disjoint ext a.scope)
    (hr : z/2 ∈ Set.Icc (0:ℝ) 1) (hm : Double key) (hb : 80*(b:ℝ) ≤ z*s) (L : ℕ) :
    p.law.E (fun x => f x * quoteZ hr key b L (flip (W x) (draw a.key x)) (U x)) ≤
      freshPrice n s L d * Real.exp (-z*s/32) * p.law.E f := by
  let B := fun y : K → Bool =>
    {x | y ∈ coarse key (flip (W x) (draw a.key x)) (U x) b L}
  let ν := toss K hr
  have he : p.law.E (fun x => f x * quoteZ hr key b L (flip (W x) (draw a.key x)) (U x)) =
      8^b * ν.E (fun y => p.law.E (fun x => f x * ind (B y) x)) := by
    unfold Near.quoteZ P E
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    change p.law.mass x * (f x * (8^b * (ν.mass y * ind (B y) x))) = _
    ring
  have hh (y : K → Bool) :
      p.law.E (fun x => f x * ind (B y) x) ≤
        freshPrice n s L d * ((2:ℝ)^(b*2)*ind (sparse K b) y) * p.law.E f := by
    let g := (2:ℝ)^(b*2)*ind (sparse K b) y
    have hg : 0 ≤ g := mul_nonneg (by positivity) (ind_nn _ _)
    refine le_trans (v.extend (B := B y) (M := fun _ => draw key y)
      (g := fun _ => g) hn hs hf hnf ha hw hu (fun _ _ _ => rfl) hd
      (fun _ _ _ => rfl) (fun _ => hg) ?_ (fun _ h => h.2)) ?_
    · intro x hx
      have hy : y ∈ sparse K b := hx.1
      unfold g
      rw [ind_of_mem hy,mul_one]
      exact pow_le_pow_right₀ (by norm_num) ((card_le_card sdiff_subset).trans (hm.draw_size hy))
    have he : p.law.E (fun x => f x * g) = g*p.law.E f :=
      (p.law.E_congr (fun _ => mul_comm _ g)).trans (p.law.E_mul _ _)
    rw [he,← mul_assoc]
  have hv := ν.E_mono hh
  have ha' : ν.E (fun y => freshPrice n s L d * (2^(b*2)*ind (sparse K b) y) * p.law.E f) =
      (freshPrice n s L d * p.law.E f) * (2^(b*2)*ν.P (sparse K b)) := by
    rw [P,← ν.E_mul (2^(b*2)) _,← ν.E_mul]
    exact ν.E_congr fun _ => by ring
  rw [ha'] at hv
  rw [he]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 8^b)).trans ?_
  have hp := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sparse_sites hm hr b) (by positivity : (0:ℝ) ≤ 2^(b*2)))
    (by positivity : (0:ℝ) ≤ 8^b)).trans (compressed_price hb)
  have h := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (freshPrice_nn hn s L d) (p.law.E_nn hnf))
  unfold ν
  linarith only [h]

end
end Erdos1183.Near
