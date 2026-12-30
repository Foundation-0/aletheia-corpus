module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open WittJetsTheory AbcNumberFields.SharpDiscriminant.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_sub_of_zero_below {n : ℕ} (a x : WittVector p S) (hx : RFil.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem zero_below_pow [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : RFil.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact RFil.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem mul_invClear (n : ℕ) (D : WittVector p S) :
    D * invClear n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : invClear n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold invClear
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end AbcNumberFields.SharpDiscriminant.RationalSystems

open AbcNumberFields.SharpDiscriminant.RationalSystems in
theorem AbcNumberFields.SharpDiscriminant.RationalSystems.invClearEqn : AbcNumberFields.SharpDiscriminant.RationalSystems.InvClearEqn := by
  intro p _ S _ _ n D j hj
  rw [mul_invClear, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeff_sub_of_zero_below _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WittJetsTheory.RFil.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (zero_below_pow hE n)
