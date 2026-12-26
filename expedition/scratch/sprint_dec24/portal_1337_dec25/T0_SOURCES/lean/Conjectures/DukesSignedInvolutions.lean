import Conjectures.DukesSignedInvolutions.Ranks128
import Conjectures.DukesSignedInvolutions.Ranks160
import Conjectures.DukesSignedInvolutions.ErrorBound

/-!
# Signed involutions: unimodality in both parities

Dukes, *Permutation statistics on involutions*, Conjecture 4.1(iv),(v):
for `n ≥ 4`, each sign parity `p` and each length parity `q`, the sequence
`j ↦ freq n p (2j+q)` is unimodal (`both_parities`).

The ranks `4 ≤ n ≤ 160` are evaluated by the kernel (`both_parities_le_160`).  From rank
161 on, `errorBound` gives the window inequalities through `windowIneq_of_errorBound`, and
the difference signs propagate outside the window.

The type B statements about ordinary length are not covered.
-/

namespace DukesSignedInvolutions

lemma small_ranks : smallCheck 64 = true := by decide +kernel

/-- The difference signs hold at every rank from 14 to 160. -/
theorem centered_le_160 (n : ℕ) (h : 14 ≤ n) (h' : n ≤ 160) : Centered n := by
  rcases le_or_gt n 128 with h1 | h1
  · exact centered_14_128 n h h1
  · exact centered_129_160 n h1 h'

lemma small (n p q : ℕ) (hn : 4 ≤ n) (hn' : n < 14) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) :=
  oneMode_of_smallCheck 64 (by norm_num) (by decide +kernel) small_ranks n p q hn hn' hp hq

/-- The conjectured unimodality for the ranks `4 ≤ n ≤ 160`. -/
theorem both_parities_le_160 (n p q : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 160) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  rcases lt_or_ge n 14 with h | h
  · exact small n p q hn h hp hq
  · exact oneMode_of_centered (centered_le_160 n h hn') hp

/-- The conjectured unimodality for every `n ≥ 4`, assuming the window inequalities from
rank 161 on. -/
theorem both_parities_of_window_from_161 (hwin : ∀ n, 161 ≤ n → WindowIneq n)
    (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) :=
  both_parities_of_window 161 (by norm_num) small
    (fun m h h' => centered_le_160 m h (by omega)) hwin n p q hn hp hq

/-- Dukes, Conjecture 4.1(iv),(v): for every `n ≥ 4`, sign parity `p` and length parity `q`,
the sequence `j ↦ freq n p (2j+q)` is unimodal. -/
theorem both_parities (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) :=
  both_parities_of_window_from_161
    (fun m hm => windowIneq_of_errorBound m hm (errorBound m hm)) n p q hn hp hq

end DukesSignedInvolutions

