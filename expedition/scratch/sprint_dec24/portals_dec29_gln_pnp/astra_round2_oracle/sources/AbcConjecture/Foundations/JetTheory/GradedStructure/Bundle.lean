module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.PolynomialRepresentations
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Action
public import AbcConjecture.Foundations.JetTheory.RankTwo.Splitting
import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.SplittingLevels

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteLengthSystem.{0} K}

theorem SL2Structure.fib_eq (S : SL2Structure M) {m : ℕ} (hS : S.toIntGrading.Bdd m) {k : ℕ} (D D' : Data M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = nodeMat (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.Stable ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.wh (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (hbest : ∀ f' g', IsCoprime f' g' → gapAt (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      gapAt (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.hn.fib (s, 1) = ((gapAt (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.wh (lineVal f g s) ⊞₂ D.hn.fib (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    SectionTransport.injective_nodes hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_splitting n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @SectionTransport.fib_eq_of_split _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have gap := gapAt_of_split hb hG h h' hd hfg
  by_cases hpar : f * y = g * x
  · rw [gap.1 hpar, split hfg hpar s]
    congr 3
  ·
    obtain ⟨f', g', hc, hpar'⟩ := SectionTransport.exists_line (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, SectionTransport.nodePoly_eq, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (SectionTransport.nodePolynomial_ne_zero b n) (SectionTransport.nodePolynomial_ne_zero b n) hd.symm
    have best := hbest f' g' hc
    rw [(gapAt_of_split hb hG h h' hd hc).1 hpar'] at best
    have low := gap.2 hpar
    obtain rfl : G = 0 := by omega
    rw [split hc hpar' s, Int.toNat_eq_zero.2 (by omega)]
    simp
end AbcFoundations.JetTheory
