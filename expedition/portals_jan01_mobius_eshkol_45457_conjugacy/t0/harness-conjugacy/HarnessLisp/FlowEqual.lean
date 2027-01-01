import HarnessLisp.Flow

/-! Determinism of the data language and a total equality test.
    The test returns nil for equal trees and a nonempty cell otherwise. -/
namespace HarnessLisp.FlowEqual
open Flow RichTree RichTree.X

theorem det {b p x y z} (l : Step b p x y) (r : Step b p x z) : y = z := by
  induction l generalizing z with
  | pair _ _ i j =>
    cases r with
    | pair h k => rw [i h,j k]
  | thenDo _ _ i j =>
    cases r with
    | thenDo h k => cases i h; exact j k
  | chooseNil _ _ i j =>
    cases r with
    | chooseNil _ k => exact j k
    | chooseCell h _ => cases i h
  | chooseCell _ _ i j =>
    cases r with
    | chooseCell _ k => exact j k
    | chooseNil h _ => cases i h
  | yes _ i | no _ i | recur _ i => cases r; apply i; assumption
  | _ => cases r; rfl

/-- Apply the same projection to each tree and compare the two subtrees. -/
private def compareAt (proj : C) : C :=
  .thenDo (.pair (.thenDo .fst proj) (.thenDo .snd proj)) .recur

/-- Check the two roots first. For two cells, skip the right subtrees
    when comparing the left ones already gave a mismatch. -/
def eqBody : C :=
  let different := C.lit (cell nil nil)
  .choose .fst (.choose .snd (.lit nil) different)
    (.choose .snd different (.choose (compareAt .fst) (compareAt .snd) different))

theorem equal (x y : X) :
    Step eqBody eqBody (cell x y) (if x = y then nil else cell nil nil) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .chooseNil .fst (.chooseNil .snd .lit)
    | cell => exact .chooseNil .fst (.chooseCell .snd .lit)
  | cell a b l r =>
    cases y with
    | nil => exact .chooseCell .fst (.chooseNil .snd .lit)
    | cell c d =>
      refine .chooseCell .fst (.chooseCell .snd ?_)
      have h : Step eqBody (compareAt .fst) (cell (cell a b) (cell c d))
          (if a = c then nil else cell nil nil) :=
        .thenDo (.pair (.thenDo .fst .fst) (.thenDo .snd .fst)) (.recur (l c))
      by_cases e : a = c
      · rw [if_pos e] at h
        refine .chooseNil h (.thenDo (.pair (.thenDo .fst .snd) (.thenDo .snd .snd))
          (.recur ?_))
        have k := r d
        by_cases f : b = d
        · rw [if_pos (show cell a b = cell c d by rw [e,f])]
          rwa [if_pos f] at k
        · rw [if_neg (fun g => f (X.cell.inj g).2)]
          rwa [if_neg f] at k
      · rw [if_neg e] at h
        rw [if_neg (fun g => e (X.cell.inj g).1)]
        exact .chooseCell h .lit

end HarnessLisp.FlowEqual
