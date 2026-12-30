import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.TransferAtPointStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' omN wtN wEq)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem coeff_teichmuller_pow_mul (k : ℕ) (τ : ι → ℝ) (x : Tw' ι Unit s → Witt p)
    (c : JetTheory.Kb p) (l : Tw' ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ omN n k τ l) * x l).coeff j = c ^ (omN n k τ l * p ^ j) * (x l).coeff j := by
  rw [WittJetsTheory.teich_mul_coeff, ← pow_mul]

private theorem ev_scale_monomial (k : ℕ) (τ : ι → ℝ) (x : Tw' ι Unit s → Witt p) (c : JetTheory.Kb p)
    (a : Mon (fun _ : Tw' ι Unit s => n)) (r : JetTheory.Kb p) :
    ev (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ omN n k τ l) * x l) (monomial a r) =
      c ^ wtN p n k τ a * ev (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, coeff_teichmuller_pow_mul, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (omN n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ wtN p n k τ a := by
    simp only [AbcNumberFields.E.Homog.wtN, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem endScale : EndScale := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, wtN p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ev_scale_monomial, hsupp a ha]

end AbcNumberFields.DegreeFree.Homog
