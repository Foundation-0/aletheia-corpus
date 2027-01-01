import validation.Blocks
import validation.Paired

/-!
# Recovering interval costs from rank bounds

For a fixed word w, use successive differences of the paired optimum on
prefixes. Uyar's shared-endpoint inequality shows that the differences
pay for the two independent monochromatic families on *every* interval.
Every prefix total is the smallest possible under that requirement.

Consequently the existence of word bounds linear in the dimension is
equivalent to the interval version below with positive integer charges.
This converse uses no details about how the word was generated.
-/

namespace IntervalReview
open Finset Erdos1183 Erdos1183.Paired
noncomputable section

def total (d : ℕ → ℕ) (a m : ℕ) := ∑ i ∈ range m, d (a + i)

def cost (w : ℕ → Bool) (i : ℕ) := score w (i+1) - score w i

/-- A charge for each step. The additive one allows the shared vertex. -/
def Covers (w : ℕ → Bool) (d : ℕ → ℕ) :=
  ∀ a m : ℕ, score (shift w a) m ≤ total d a m + 1

theorem cost_pos (w : ℕ → Bool) (i : ℕ) : 0 < cost w i := by
  have h := glue w i 1
  have hh := one_step (shift w i)
  unfold cost
  omega

theorem telescope (w : ℕ → Bool) (a m : ℕ) :
    score w a + total (cost w) a m = score w (a+m) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have h := score_mono w (Nat.le_succ (a+m))
    unfold total at *
    rw [sum_range_succ,← Nat.add_assoc,ih,Nat.add_succ]
    exact Nat.add_sub_of_le h

theorem covers (w : ℕ → Bool) : Covers w (cost w) := by
  intro a m
  have h := glue w a m
  have hh := telescope w a m
  omega

theorem start (w : ℕ → Bool) : shift w 0 = w := by
  funext i
  simp [shift]

theorem initial_cost (w : ℕ → Bool) (n : ℕ) : total (cost w) 0 n + 1 = score w n := by
  have h := covers w 0 n
  rw [start] at h
  have ht := telescope w 0 n
  rw [Nat.zero_add] at ht
  have hp := score_pos w 0
  omega

/-- For every fixed word the same positive cost minimizes every prefix,
even among all nonnegative integer costs for all intervals. -/
theorem least_prefix_cost (w : ℕ → Bool) (n : ℕ) :
    IsLeast {s : ℕ | ∃ d : ℕ → ℕ, Covers w d ∧ total d 0 n = s} (score w n - 1) := by
  refine ⟨⟨cost w,covers w,?_⟩,?_⟩
  · have := initial_cost w n
    omega
  · rintro y ⟨d,hd,rfl⟩
    have h := hd 0 n
    rw [start] at h
    omega

theorem bounded_by_score (w : ℕ → Bool) (m : ℕ) : RankBound m w (score w m) := by
  intro L hm hc
  obtain ⟨b,hb⟩ := hm
  have ok : Valid w b L := ⟨(Explicit.closed_iff L).mpr hc,hb⟩
  have h := ok.le
  unfold score
  cases b <;> omega

/-- This inequality applies to all translated weighted posets on the
chosen rank interval. Even collisions of weights count separately. -/
theorem weighted (w : ℕ → Bool) (a m : ℕ) :
    WordBound m (shift w a) (total (cost w) a m + 1) := by
  apply (BlockReview.rank_iff_word _ _ _).mp
  intro L hm hc
  exact (bounded_by_score _ _ L hm hc).trans (covers w a m)

def Local : Prop :=
  ∃ D : ℕ, ∀ N : ℕ, ∃ (w : ℕ → Bool) (d : ℕ → ℕ),
    (∀ i, 0 < d i) ∧ total d 0 N ≤ D*(N+1) ∧
    ∀ a m, a+m ≤ N → WordBound m (shift w a) (total d a m + 1)

/-- No extra existence hypothesis is needed to pass to local charges. -/
theorem linear_iff_local : LinearWords ↔ Local := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+C,fun N => ?_⟩
    obtain ⟨w,h⟩ := hC N
    have hb (b : Bool) : best w N b ≤ C*(N+1) := by
      obtain ⟨L,hL,he⟩ := attained w N b
      rw [← he]
      exact h.rank L ⟨b,hL.2⟩ ((Explicit.closed_iff L).mp hL.1)
    refine ⟨w,cost w,cost_pos w,?_,fun a m _ => weighted w a m⟩
    rw [Nat.add_mul]
    have hh : score w N ≤ C*(N+1)+C*(N+1) := Nat.add_le_add (hb true) (hb false)
    have hp := initial_cost w N
    omega
  · rintro ⟨D,hD⟩
    refine ⟨D+1,fun N => ?_⟩
    obtain ⟨w,d,_,hn,hw⟩ := hD N
    have h := hw 0 N (by simp)
    rw [start] at h
    refine ⟨w,?_⟩
    intro α po fi wt a b hp ht hi
    refine (h α wt a b hp ht hi).trans ?_
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- A simultaneous word with a canonical interval bound. The cost on
every prefix is bounded by the finite paired slope times its length. -/
theorem optimal_local :
    ∃ (w : ℕ → Bool) (d : ℕ → ℕ),
      (∀ i, 0 < d i) ∧ Covers w d ∧
      (∀ n, total d 0 n + 1 = score w n ∧ (total d 0 n : ℝ) ≤ gamma*n) ∧
      ∀ a m, WordBound m (shift w a) (total d a m + 1) := by
  obtain ⟨w,hw⟩ := sharp_prefixes
  refine ⟨w,cost w,cost_pos w,covers w,fun n => ⟨initial_cost w n,?_⟩,weighted w⟩
  have h := hw n
  rw [← initial_cost w n,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

#print axioms least_prefix_cost
#print axioms weighted
#print axioms linear_iff_local
#print axioms optimal_local

end
end IntervalReview
