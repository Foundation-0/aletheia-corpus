import HarnessLisp.TreeOrder
import HarnessLisp.TreeBound

/-! Search in a total enumeration. A witness of eventual success
    from every position licenses a terminating data computation. -/
namespace HarnessLisp.TreeSeek
open RichTree RichTree.X DataFlow TreeOrder TreeBound

variable (test : X → X)
def tick (z : X) :=
  if test (cell (l z) (r z)) = nil then cell nil (r z)
  else cell (cell nil nil) (cell (l z) (next (r z)))

theorem ticking (h : Total test) : Total (tick test) := by
  have k := (Total.pair .fst .snd).comp h
  exact .test k (.lit nil) (.pair (.lit nil) .snd)
    (.pair (.lit (cell nil nil)) (.pair .fst (.comp .snd step)))

def Often := ∀ a i, ∃ j, i ≤ j ∧ test (cell a (enum j)) = nil

private theorem from_here (a : X) (i n : Nat) (h : test (cell a (enum (i+n))) = nil) :
    ∃ y, Trace (tick test) (cell a (enum i)) y := by
  induction n generalizing i with
  | zero =>
    exact ⟨_,.done (y := enum i) (by simp only [tick,l,r,Nat.add_zero] at *; rw [if_pos h])⟩
  | succ n ih =>
    by_cases w : test (cell a (enum i)) = nil
    · exact ⟨_,.done (y := enum i) (by simp only [tick,l,r,w,↓reduceIte])⟩
    obtain ⟨y,rest⟩ := ih (i+1) (by rwa [show i+1+n=i+n.succ by omega])
    exact ⟨y,.more (a := nil) (b := nil) (by simp only [tick,l,r,w,↓reduceIte,enum_succ]) rest⟩

theorem trace (h : Often test) (z : X) : ∃ y, Trace (tick test) z y := by
  obtain ⟨i,e⟩ := covers (r z)
  obtain ⟨j,le,k⟩ := h (l z) i
  obtain ⟨y,t⟩ := from_here test (l z) i (j-i) (by rwa [Nat.add_sub_of_le le])
  rw [e] at t
  cases t with
  | done h => exact ⟨_,.done h⟩
  | more h g => exact ⟨_,.more h g⟩

private theorem first {z y} (t : Trace (tick test) z y) {a i} (e : z = cell a (enum i)) :
    ∃ j, i ≤ j ∧ y = enum j ∧ test (cell a y) = nil ∧
      ∀ m, i ≤ m → m < j → test (cell a (enum m)) ≠ nil := by
  induction t generalizing i with
  | done h =>
    subst_vars
    simp only [tick,l,r] at h
    split at h
    · rename_i k
      cases h
      exact ⟨i,Nat.le_refl _,rfl,k,by intros; omega⟩
    · cases h
  | more h _ ih =>
    subst_vars
    simp only [tick,l,r] at h
    split at h
    · cases h
    · rename_i k
      cases h
      obtain ⟨j,m,b,c,d⟩ := ih (i := i+1) rfl
      refine ⟨j,by omega,b,c,fun n l w => ?_⟩
      by_cases u : n = i
      · subst n; exact k
      · exact d n (by omega) w

theorem seek (h : Total test) (e : Often test) :
    ∃ f, Total f ∧ ∀ a, ∃ j, f a = enum j ∧ test (cell a (f a)) = nil ∧
      ∀ m, m < j → test (cell a (enum m)) ≠ nil := by
  let g z := Classical.choose (trace test e z)
  have ok : ∀ z, Trace (tick test) z (g z) := fun z => Classical.choose_spec (trace test e z)
  have t := (Total.pair .copy (.lit nil)).comp (Total.loop (ticking test h) ok)
  refine ⟨_,t,fun a => ?_⟩
  obtain ⟨j,_,w,k,r⟩ := first test (ok (cell a nil)) (a := a) (i := 0) rfl
  exact ⟨j,w,k,fun m => r m (Nat.zero_le _)⟩

end HarnessLisp.TreeSeek
