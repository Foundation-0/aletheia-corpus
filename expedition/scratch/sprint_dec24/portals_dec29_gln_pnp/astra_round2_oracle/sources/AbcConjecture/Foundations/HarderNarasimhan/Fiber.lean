module

public import AbcConjecture.Foundations.HarderNarasimhan.Defs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
section HN
variable {K : Type} [Field K] (M : FiniteLengthSystem.{0} K)
abbrev Lat := M.Sub Unit
abbrev FiberFiltration := Fil (Lat M)
variable {M}
theorem apart_nodeMat (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    nodeMat (N.equivFin.symm v).1 0 0 * nodeMat (N.equivFin.symm w).1 0 1 ≠
      nodeMat (N.equivFin.symm v).1 0 1 * nodeMat (N.equivFin.symm w).1 0 0 := by
  have key : ∀ a b : OnePoint K, a ≠ b → nodeMat a 0 0 * nodeMat b 0 1 ≠ nodeMat a 0 1 * nodeMat b 0 0 := by
    intro a b h
    cases a <;> cases b <;> simp_all [nodeMat, eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
def ofNodes (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (R : ℕ) : Data M N.card where
  g v := nodeMat (N.equivFin.symm v).1
  det v := by rw [det_nodeMat]; exact one_ne_zero
  apart := apart_nodeMat N
  z v := intPart R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := intLab_intPart R _
variable [Infinite K]
def hFin (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (R : ℕ) (s : OnePoint K) : FiberFiltration M :=
  (ofNodes N z R).hn.fib (pt s)
open Classical in
def levData (Λ : Lev K) (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (f : ℕ) : Data M (N.image (Λ.root f)).card :=
  ofNodes (N.image (Λ.root f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def hLev (Λ : Lev K) (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (s : OnePoint K) (f : ℕ) : FiberFiltration M :=
  (Λ.Q f)⁻¹ • (levData Λ N z f).hn.fib (pt (Λ.root f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev root (e : ℕ) : OnePoint K → OnePoint K := (Lev.frob K p).root e
def hInf (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (s : OnePoint K) : FiberFiltration M :=
  haveI : Nonempty (FiberFiltration M) := ⟨0⟩
  limUnder atTop (hLev (Lev.frob K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem rat_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
def rat [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), rat_injective p⟩

end HN
end AbcFoundations.JetTheory
