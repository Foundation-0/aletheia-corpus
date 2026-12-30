module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.HarderNarasimhan.FrobeniusContact.HasseDerivatives
import AbcConjecture.Foundations.HarderNarasimhan.FrobeniusContact.ContactLowerBound
import AbcConjecture.Foundations.HarderNarasimhan.FrobeniusContact.FrobeniusPullback

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

theorem genericProduct_div_le_contact (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.Off (zeroPt g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : Curve M) :
    D.hn.genericProduct c / ξ ≤ c.con g (ξ⁻¹ • D.hn.fib (zeroPt g)) := FrobeniusContact.genericProduct_div_le_curve_contact hg D hk hoff hξ h0 c
theorem ct (hM : M.mass = 1) (D : Data M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.Off (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsIntegerLabel z' R') : let x := (D.fib (-g 0 1, g 0 0)).ctr
    nrm x ^ 2 / ξ - dist z'.ctr (ξ⁻¹ • x) * nrm x ≤
      (D.h hM).conInt g z' R' - z'.mean * ∑ v, (D.z v).mean := by
  have := FrobeniusContact.contact_centered_lower_bound hg D hk hoff hξ h0 hM z'
  rw [D.hn.con_eq_conInt hg hz, zeroPt, D.mean_fib hoff.1, D.hnCurve_fiber_of_off hoff] at this
  exact le_sub_iff_add_le.2 this
theorem frob_lev (Λ : Lev K) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.hn.fib p = (Λ.q : ℝ≥0) • D.hn.fib (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.φ_eq, Λ.φ_eq]
  exact FrobeniusContact.fib_frob (FrobeniusContact.frobPow_lev Λ) D D' (fun v a => (hg v a).trans (Λ.φ_eq _)) hz hp
theorem frob (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.hn.fib p = ((P : ℝ≥0) ^ i) • D.hn.fib (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using FrobeniusContact.fib_frob (FrobeniusContact.frobPow_char P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end HarderNarasimhan
end AbcFoundations
