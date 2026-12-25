import Conjectures.DukesSignedInvolutions.Checker

/-!
# Kernel evaluation of the checker for the ranks 14 to 128

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesSignedInvolutions

lemma total_128 : total 128 < 2^(450-1) := by decide +kernel

lemma scan_128 : scan 450 14 (128+1) 0 1 0 1 1 = true := by decide +kernel

/-- The difference signs hold at every rank from 14 to 128. -/
theorem centered_14_128 (n : ℕ) (h : 14 ≤ n) (h' : n ≤ 128) : Centered n :=
  centered_of_scan 450 14 128 (by norm_num) (by norm_num) total_128 scan_128 n h h'

end DukesSignedInvolutions
