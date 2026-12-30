module

public import AbcConjecture.Foundations.JetTheory.Cones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

def zFr (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  finsetBoxSum (Finset.range d) fun l => if l ∈ s then fOf G (fE (fr g l)) else G.up (j + 1) (fE (fr g l))
def Adapted (g : FinitaryGLZModPow p j) (s : Finset ℕ) (d : ℕ) (Bs : Submodule (ZMod p) (Vec p)) : Prop :=
  FinitaryGLRing.MemFiniteLevel g d ∧ s ⊆ Finset.range d ∧ Bs = Submodule.span (ZMod p) ((fun l => reduceVecModP (fr g l)) '' s)
open Classical in
def zB (G : UniformVariablePoint W j) (Bs : Submodule (ZMod p) (Vec p)) (d : ℕ) : W.M.F :=
  if h : ∃ gs : FinitaryGLZModPow p j × Finset ℕ, Adapted gs.1 gs.2 d Bs then zFr G h.choose.1 h.choose.2 d else 0
def SubspaceAtIndex (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (Vec p) := Finsupp.supported _ _ (Finset.range d : Set ℕ)
def SubspacePointAtIndex (G : UniformVariablePoint W j) (d : ℕ) : W.M.F := zB G (SubspaceAtIndex p d) d
def OppositeSubspacePoint (D : Digits W) (η l : ℝ) (g : FinitaryGLZModPow p j) (d : ℕ) : W.M.F :=
  finsetBoxSum (Finset.range d) (fun i => LiftedLevelPoint D η l j (fE (fr g i))) ⊞₂ negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d)
def hyperplaneDigitPoint (D : Digits W) (η l : ℝ) (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (φ : Form p) (d : ℕ) : W.M.F :=
  zB G (LinearMap.ker φ ⊓ SubspaceAtIndex p d) d ⊞₂ OppositeSubspacePoint D η l g d
open Classical in
def yH (D : Digits W) (η l : ℝ) (G : UniformVariablePoint W j) (φ : Form p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then hyperplaneDigitPoint D η l G 1 φ h.choose else 0

end AbcFoundations.JetTheory
