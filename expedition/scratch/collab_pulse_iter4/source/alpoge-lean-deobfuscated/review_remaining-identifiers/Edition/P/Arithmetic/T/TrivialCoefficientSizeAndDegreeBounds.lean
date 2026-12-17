/- Reading edition
Defines a size function vanishing on all coefficients and shows that the resulting
polynomial sizes are bounded by arbitrary coefficient-sensitive sizes, including after
base change.
-/

module
public import P.Arithmetic.A.ArithmeticTablePolynomialSizeBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def trivialSize : RingSize2 R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  bounded_add10 _ := rfl
  bounded_mul5 _ _ := le_rfl
  auxStep5 _ _ := Nat.zero_le _

@[simp] theorem trivialSize_apply (x : R) : (trivialSize R).size x = 0 := rfl

theorem trivialSize_le (x : R) : (trivialSize R).size x ≤ n := Nat.zero_le n

theorem trivialSize_poly_eq_natDegree (p : R[X]) : (trivialSize R).doubleCoverPoly.size p = p.natDegree :=
  le_antisymm ((trivialSize R).polySize_le_degree_add_coeff le_rfl fun _ => le_rfl) ((trivialSize R).natDegree_le_polySize p)

section Map
variable {S : Type} [CommRing S] (ν : RingSize2 R) (f : R →+* S)

theorem trivialSize_poly_map_le (p : R[X]) : (trivialSize S).doubleCoverPoly.size (p.map f) ≤ ν.doubleCoverPoly.size p :=
  ν.polySize_map_le _ f (fun _ => Nat.zero_le _) p

theorem trivialSize_bivariate_map_le (u : R[X][Y]) : (trivialSize S).bivariatePolySize.size (u.map (mapRingHom f)) ≤ ν.bivariatePolySize.size u :=
  ν.bivariateSize_map_le _ f (fun _ => Nat.zero_le _) u

theorem trivialSize_poly_le (p : R[X]) : (trivialSize R).doubleCoverPoly.size p ≤ ν.doubleCoverPoly.size p := by
  simpa using trivialSize_poly_map_le ν (RingHom.id R) p

theorem trivialSize_bivariate_le (u : R[X][Y]) : (trivialSize R).bivariatePolySize.size u ≤ ν.bivariatePolySize.size u := by
  simpa using trivialSize_bivariate_map_le ν (RingHom.id R) u

variable {ν}

theorem EquationTraceTable.PolynomialSizeBound.degree3 {κ : Type} {N : ℕ} {t : EquationTraceTable κ N R} (h : t.PolynomialSizeBound ν n) :
    t.PolynomialSizeBound (trivialSize R) n :=
  ⟨fun c => (trivialSize_bivariate_le ν _).trans (h.eqn c), fun γ => (trivialSize_poly_le ν _).trans (h.trace γ)⟩

end Map

end ArithmeticCore.FrobeniusProjectiveFiltration
