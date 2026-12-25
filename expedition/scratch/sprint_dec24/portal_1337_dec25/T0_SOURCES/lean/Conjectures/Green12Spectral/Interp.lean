import Conjectures.Green12Spectral.Decomp
import Conjectures.Green12Spectral.Hs
import Conjectures.Green12Spectral.RT

/-!
# Schatten-5 bound for the two-factor term

We apply the interpolation inequality to the matrix `K` of the two-factor operator in the
eigenbasis of `S`.
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (H : Host X Y) (S : SVDData H.gh)
  (lam : X × Y → ℝ) (z : X × Y → X × Y → ℝ)
  (horth : ∀ j k, ∑ a, z j a * z k a = if j = k then 1 else 0)
  (heig : ∀ j a, ∑ b, H.Ss a b * z j b = lam j * z j a)

/-- The matrix of the two-factor operator with `G` replaced by a rank-one piece. -/
noncomputable def Kij (i : Y) (j : X × Y) : ℝ :=
  ∑ p, ∑ q, z j p * z j q *
    (H.r p * H.r q * (S.fv i p.1 * S.gv i q.2) * H.gh q.1 p.2)

include horth heig in
theorem lam_eq (j : X × Y) : lam j = ∑ i, S.sig i * H.Kij S z i j := by
  have h1 := eig_quad H.Ss lam z horth heig (z j)
  have h2 : ∑ k, lam k * (∑ a, z k a * z j a) ^ 2 = lam j := by
    rw [Finset.sum_eq_single j]
    · rw [horth j j]; simp
    · intro k _ hk
      rw [horth k j]; simp [hk]
    · simp
  rw [h2] at h1
  have h3 : ∀ p q : X × Y, z j p * H.Ss p q * z j q =
      ∑ i, S.sig i * (z j p * z j q *
        (H.r p * H.r q * (S.fv i p.1 * S.gv i q.2) * H.gh q.1 p.2)) := by
    intro p q
    simp only [Ss]
    calc z j p * (H.r p * H.r q * H.gh p.1 q.2 * H.gh q.1 p.2) * z j q
        = (∑ i, S.sig i * S.fv i p.1 * S.gv i q.2) *
          (z j p * z j q * (H.r p * H.r q * H.gh q.1 p.2)) := by
          rw [← S.rep p.1 q.2]; ring
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [← h1]
  simp_rw [h3]
  unfold Kij
  calc ∑ p, ∑ q, ∑ i, S.sig i * (z j p * z j q *
        (H.r p * H.r q * (S.fv i p.1 * S.gv i q.2) * H.gh q.1 p.2))
      = ∑ p, ∑ i, ∑ q, S.sig i * (z j p * z j q *
        (H.r p * H.r q * (S.fv i p.1 * S.gv i q.2) * H.gh q.1 p.2)) :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ i, ∑ p, ∑ q, S.sig i * (z j p * z j q *
        (H.r p * H.r q * (S.fv i p.1 * S.gv i q.2) * H.gh q.1 p.2)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]

end Host

end Green12Spectral
