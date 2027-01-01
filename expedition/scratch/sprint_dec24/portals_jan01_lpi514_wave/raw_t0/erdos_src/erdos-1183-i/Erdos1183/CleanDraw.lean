import Erdos1183.CleanBuckets

/-!
Exact row estimates for the independent table at one gate.
Admitted positions may coincide in pairs at the gate key.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {K : Type*} [DecidableEq K]

def toss (K : Type*) [Fintype K] [DecidableEq K]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law (K → Bool) :=
  product (fun _ : K => coin p hp)

def draw (key : Fin s → K) (x : K → Bool) : Sites s :=
  univ.filter fun i => x (key i) = true

def ask (k : K) (b : Bool) : Set (K → Bool) := {x | x k = b}

omit [DecidableEq K] in
theorem ask_read (k : K) (b : Bool) :
    Reads (κ := fun _ : K => Bool) {k} (ind (ask k b)) := by
  intro x y h
  by_cases he : y k = b <;> simp [ind, cut, ask, h k (mem_singleton_self _), he]

omit [DecidableEq K] in
theorem singleton_separate (I : Finset K) :
    Separate I (fun k => ({k} : Finset K)) := by
  intro k _ l _ h
  simp [h]

omit [DecidableEq K] in
theorem draw_read (key : Fin s → K) (I : Sites s)
    {x y : K → Bool} (h : ∀ i ∈ I, x (key i) = y (key i)) :
    I ∩ draw key x = I ∩ draw key y := by
  ext i
  by_cases hi : i ∈ I
  · simp [draw, hi, h _ hi]
  · simp [hi]

omit [DecidableEq K] in
theorem ask_true (I : Sites s) (key : Fin s → K) (x : K → Bool) :
    select I (fun i => ask (key i) true) x = I ∩ draw key x := by
  ext i
  rw [select, mem_filter]
  simp [ask, draw]

def opposite (w z : Word s) : Word s := fun i => decide (w i = z i)

omit [DecidableEq K] in
theorem ask_mismatch (I : Sites s) (key : Fin s → K) (x : K → Bool) (w z : Word s) :
    select I (fun i => ask (key i) (opposite w z i)) x =
    I ∩ errors (flip w (I ∩ draw key x)) z := by
  ext i
  rw [select, mem_filter]
  by_cases hi : i ∈ I
  · cases hx : x (key i) <;> cases hw : w i <;> cases hz : z i <;>
      simp [ask, opposite, flip, draw, hi, hx, hw, hz]
  · simp [hi]

variable [Fintype K] {p : ℝ} {hp : p ∈ Set.Icc (0 : ℝ) 1}
  {I : Sites s} {key : Fin s → K} {B : Set (K → Bool)} {e m t u : ℝ}

theorem toss_ask (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : K) (b : Bool) :
    (toss K hp).P (ask k b) = if b then p else 1-p := by
  let f := fun x : Bool => if x = b then (1 : ℝ) else 0
  have h : ind (ask k b) = fun x => f (x k) := by
    funext x
    by_cases he : x k = b <;> simp [ind, cut, ask, f, he]
  rw [P,h,toss,E_eval,coin_E]
  cases b <;> simp [f]

theorem draw_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (he : 0 ≤ e) (he' : e ≤ 1) (hm : m ≤ I.card*p)
    (bad : ∀ x ∈ B, ((I ∩ draw key x).card : ℝ) ≤ (1-e)*m) :
    (toss K hp).P B ≤ Real.exp (-(e^2)*m/8) := by
  refine bucket_lower (fun _ => coin p hp) (A := fun i => ask (key i) true)
    hk he he' (fun i _ => ask_read (key i) true) (singleton_separate _) ?_ hm ?_
  · intro i _
    exact (toss_ask hp (key i) true).symm.le
  · intro x hx
    rw [ask_true]
    exact bad x hx

theorem mismatch_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p ≤ 1/2)
    (hk : Double key) (w z : Word s) (he : 0 ≤ e) (he' : e ≤ 1)
    (hm : m ≤ I.card*p)
    (bad : ∀ x ∈ B, ((errors (flip w (I ∩ draw key x)) z).card : ℝ) ≤ (1-e)*m) :
    (toss K hp).P B ≤ Real.exp (-(e^2)*m/8) := by
  refine bucket_lower (fun _ => coin p hp) (A := fun i => ask (key i) (opposite w z i))
    hk he he' (fun i _ => ask_read (key i) _) (singleton_separate _) ?_ hm ?_
  · intro i _
    change p ≤ (toss K hp).P (ask (key i) _)
    rw [toss_ask]
    split <;> linarith
  · intro x hx
    rw [ask_mismatch]
    exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) (bad x hx)

theorem draw_upper (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (ht : 0 ≤ t) (bad : ∀ x ∈ B, u ≤ ((I ∩ draw key x).card : ℝ)) :
    (toss K hp).P B ≤ Real.exp (Real.exp (t*2)*(I.card*p) - t*u) := by
  refine bucket_upper (fun _ => coin p hp) (H := fun k => ask k true) hk ht hp.1
    (fun k _ => ask_read k _) (singleton_separate _) ?_ ?_
  · intro k _
    exact (toss_ask hp k true).le
  · intro x hx
    simpa only [Function.comp_def,ask_true] using bad x hx

end
end Erdos1183.Near
