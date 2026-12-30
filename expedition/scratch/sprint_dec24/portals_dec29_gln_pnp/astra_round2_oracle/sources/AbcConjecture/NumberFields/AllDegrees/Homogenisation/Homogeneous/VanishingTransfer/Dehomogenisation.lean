import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.TransferAtPointStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' tT t0)

private theorem prod_add_single_t0 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : Tw' ι Unit s → Witt p) (hx : (x tT).coeff 0 = 1) (b : Mon (fun _ : Tw' ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (t0 n hn) e).prod fun (i : Var (fun _ : Tw' ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : Var (fun _ : Tw' ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := t0 n hn) (b := e) (pow_zero ((x tT).coeff 0))
    (h := fun (i : Var (fun _ : Tw' ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (t0 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (t0 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem evalHomOne : EvalHomOne := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (t0 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact prod_add_single_t0 hn x hx a _

end AbcNumberFields.DegreeFree.Homog
