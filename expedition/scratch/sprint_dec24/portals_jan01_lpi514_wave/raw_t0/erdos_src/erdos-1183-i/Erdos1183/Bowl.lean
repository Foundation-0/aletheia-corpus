import Erdos1183.Track

/-! A convex or quasiconvex integral lift of bounded range admits a short
nondecreasing code, even when its minimum lies in the interior. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


def Bowl (s : Finset α) (x : α → ℤ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≤ b → b ≤ c → x b ≤ max (x a) (x c)

theorem Bowl.comp {x : α → ℤ} (h : Bowl s x) {f : ℤ → ℤ} (hf : Monotone f) :
    Bowl s (fun i => f (x i)) := by
  intro a ha b hb c hc h1 h2
  exact (hf (h a ha b hb c hc h1 h2)).trans_eq (hf.map_max)

theorem Bowl.track {x : α → ℤ} (h : Bowl s x)
    (hd : ∀ a ∈ s, ∀ b ∈ s, x a - x b ≤ k) : Track s x (2*k) := by
  rcases s.eq_empty_or_nonempty with e|hn
  · exact (track_const (F := x) (s := s) (by simp [e])).mono (Nat.zero_le _)
  obtain ⟨p,hp,hmin⟩ := exists_min_image s x hn
  let r := fun a => if a ≤ p then (k:ℤ) + x p - x a else (k:ℤ) + x a - x p
  have hb : ∀ a ∈ s, 0 ≤ r a ∧ r a ≤ (2*k:ℕ) := by
    intro a ha
    have ha' := hmin a ha
    have h' := hd a ha p hp
    unfold r
    split <;> omega
  have hm : MonotoneOn r (s : Set α) := by
    intro a ha b hb' hab
    by_cases hb : b ≤ p
    · have hh := h a ha b hb' p hp hab hb
      have h1 := hmin a ha
      simp only [r,hab.trans hb,hb,ite_true]
      omega
    · by_cases ha' : a ≤ p
      · simp only [r,ha',ite_true,hb,ite_false]
        have := hmin a ha
        have := hmin b hb'
        omega
      · have hh := h p hp a ha b hb' (le_of_not_ge ha') hab
        have := hmin b hb'
        simp only [r,ha',ite_false,hb]
        omega
  refine ⟨fun a => (r a).toNat, fun a ha => by dsimp only; have := hb a ha; omega,
    fun _ ha _ hb hab => Int.toNat_le_toNat (hm ha hb hab),?_⟩
  intro a ha b hb' he
  have h1 := hb a ha
  have h2 := hb b hb'
  have h3 := hmin a ha
  have h4 := hmin b hb'
  have hr : r a = r b := by dsimp only at he; omega
  unfold r at hr
  split at hr <;> split at hr <;> omega

def modBin (P W x : ℤ) : ℤ := (x % P) / W
def counter (P W x : ℤ) : ℤ := (x / P) * (P / W + 1) + modBin P W x

variable {P W : ℤ}

theorem bin_bounds (hp : 0 < P) (hw : 0 < W) (x : ℤ) :
    0 ≤ modBin P W x ∧ modBin P W x ≤ P / W :=
  ⟨Int.ediv_nonneg (Int.emod_nonneg _ hp.ne') hw.le,
    Int.ediv_le_ediv hw (Int.emod_lt_of_pos x hp).le⟩

theorem strict_count (hp : 0 < P) (hw : 0 < W) {x y : ℤ} (h : x/P < y/P) :
    counter P W x < counter P W y := by
  have he : x/P+1 ≤ y/P := by omega
  have hn : 0 ≤ P/W := Int.ediv_nonneg hp.le hw.le
  have h1 := (bin_bounds hp hw x).2
  have h2 := (bin_bounds hp hw y).1
  unfold counter
  linarith only [h1,h2,mul_le_mul_of_nonneg_right he (show 0 ≤ P/W+1 by omega)]

theorem counter_mono (hp : 0 < P) (hw : 0 < W) : Monotone (counter P W) := by
  intro x y h
  rcases (Int.ediv_le_ediv hp h).eq_or_lt with e|he
  · unfold counter modBin
    rw [e]
    apply add_le_add le_rfl
    apply Int.ediv_le_ediv hw
    rw [Int.emod_def,Int.emod_def,e]
    omega
  · exact (strict_count hp hw he).le

theorem bin_of_counter (hp : 0 < P) (hw : 0 < W) {x y : ℤ}
    (h : counter P W x = counter P W y) : modBin P W x = modBin P W y := by
  rcases lt_trichotomy (x/P) (y/P) with he|he|he
  · exact False.elim ((strict_count hp hw he).ne h)
  · unfold counter at h
    rw [he] at h
    exact add_left_cancel h
  · exact False.elim ((strict_count hp hw he).ne h.symm)

theorem counter_identity (P W x : ℤ) :
    W * counter P W x = x + (W-P%W)*(x/P) - (x%P)%W := by
  unfold counter modBin
  have h1 := Int.emod_add_mul_ediv x P
  have h2 := Int.emod_add_mul_ediv P W
  have h3 := Int.emod_add_mul_ediv (x%P) W
  linarith only [h1,congrArg (· * (x/P)) h2,h3]

theorem counter_range (hp : 0 < P) (hw : 0 < W) (hle : W ≤ P)
    {x y : ℤ} (h : x-y ≤ (k:ℤ)*W) :
    counter P W x - counter P W y ≤ ((2*k+2:ℕ) : ℤ) := by
  have he : x/P - y/P ≤ (k:ℤ) + 1 := by
    have ht : (k:ℤ)*W ≤ k*P := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg k)
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,h,Int.emod_add_mul_ediv x P,Int.emod_add_mul_ediv y P,
      Int.emod_nonneg x hp.ne',Int.emod_lt_of_pos y hp]
  have hx : (W-P%W)*(x/P - y/P) ≤ W*((k:ℤ)+1) := by
    exact (mul_le_mul_of_nonneg_left he (by have := Int.emod_lt_of_pos P hw; omega)).trans
      (mul_le_mul_of_nonneg_right (by have := Int.emod_nonneg P hw.ne'; omega) (by omega))
  apply le_of_mul_le_mul_left _ hw
  rw [mul_sub,counter_identity,counter_identity]
  push_cast
  linarith only [h,hx,Int.emod_nonneg (x%P) hw.ne',Int.emod_lt_of_pos (y%P) hw]

theorem Bowl.bin {x : α → ℤ} (h : Bowl s x)
    (hp : 0 < P) (hw : 0 < W) (hle : W ≤ P)
    (hd : ∀ a ∈ s, ∀ b ∈ s, x a - x b ≤ (k:ℤ)*W) :
    Track s (fun i => modBin P W (x i)) (2*(2*k+2)) :=
  ((h.comp (counter_mono hp hw)).track
    (fun a ha b hb => counter_range hp hw hle (hd a ha b hb))).of_fibers
    (fun _ _ _ _ he => bin_of_counter hp hw he)

end
end Erdos1183.Row
