import Conjectures.DukesSignedInvolutions.Checker

/-!
# Kernel evaluation of the checker for the ranks 129 to 160

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesSignedInvolutions

lemma total_160 : total 160 < 2^(600-1) := by decide +kernel

lemma scan_160 : scan 600 129 (160+1) 0 1 0 1 1 = true := by decide +kernel

/-- The difference signs hold at every rank from 129 to 160. -/
theorem centered_129_160 (n : ℕ) (h : 129 ≤ n) (h' : n ≤ 160) : Centered n :=
  centered_of_scan 600 129 160 (by norm_num) (by norm_num) total_160 scan_160 n h h'

end DukesSignedInvolutions
