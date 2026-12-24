import HasseWeilGlobalParityDraft

open Math0.HasseWeilGlobalParity

-- These two definitions are the common statements in the local Formal Conjectures
-- and pinned bsd-further sources. Neither upstream module is imported.
namespace InterfaceCheck

variable {K : Type*} [Field K] [NumberField K]

def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

variable [DecidableEq K] (E : WeierstrassCurve.Affine K)

def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

example (C : WeierstrassCurve ℚ) : WeakBSD C.toAffine ↔ WeakBSDEndpoint C := by
  simp only [WeakBSD, HasMeromorphicContinuation, WeakBSDEndpoint, and_assoc]

end InterfaceCheck

variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic] (hbsd : WeakBSDEndpoint E)
local notation "r" => Module.finrank ℤ E.toAffine.Point
#check (@meromorphicOrderAt_L_one E e hbsd : meromorphicOrderAt (L E) 1 = r)
#check (@analyticOrderAt_L_one E e hbsd : analyticOrderAt (L E) 1 = (r : ℕ∞))
#check (@rank_eq_analyticOrderNatAt_L_one E e hbsd : r = analyticOrderNatAt (L E) 1)
#check (@global_parity_conjecture E e hbsd : (-1 : ℂ) ^ r = sign E)
#check (@even_rank_iff_sign_eq_one E e hbsd : Even r ↔ sign E = 1)
#check (@odd_rank_iff_sign_eq_neg_one E e hbsd : Odd r ↔ sign E = -1)
#check (@rank_pos_of_sign_eq_neg_one E e hbsd : sign E = -1 → 1 ≤ r)
#check (@central_nonvanishing_iff_rank_zero E e hbsd : L E 1 ≠ 0 ↔ r = 0)
#check (@infinite_points_of_sign_eq_neg_one E e hbsd : sign E = -1 → Infinite E.toAffine.Point)
#check (@two_le_rank_of_central_zero_and_sign_one E e hbsd : L E 1 = 0 → sign E = 1 → 2 ≤ r)
#check (@rank_one_of_simple_central_zero E e hbsd : L E 1 = 0 → deriv (L E) 1 ≠ 0 →
  r = 1 ∧ sign E = -1)
#check (@deriv_L_zero_determines_rank_parity E e hbsd :
  (Even r ↔ 0 < (deriv (L E) 0).re) ∧ (Odd r ↔ (deriv (L E) 0).re < 0) ∧
  ((deriv (L E) 0).re < 0 → Infinite E.toAffine.Point))
#check (@central_nonvanishing_iff_finite_points_of_rank_eq E e hbsd :
  Module.rank ℤ E.toAffine.Point = (r : Cardinal) → (L E 1 ≠ 0 ↔ Finite E.toAffine.Point))
variable [fg : Module.Finite ℤ E.toAffine.Point]
#check (@central_nonvanishing_iff_finite_points E e hbsd fg : L E 1 ≠ 0 ↔ Finite E.toAffine.Point)
