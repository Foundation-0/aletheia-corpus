module

public import AbcConjecture.Foundations.JetTheory.HyperplanePoints

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

structure InvMember (D : Digits W) (η l : ℝ) (G : UniformVariablePoint W j) where
  T : GrTower (finitaryGLAction W j) (StandardFrameSum G)
  Z : Bands p T.N
  Z_F : ∀ d : Vec p, d ≠ 0 → Z.F 1 d = T.low (zB G (Submodule.span (ZMod p) {d}))
  Z_H : ∀ φ, FinForm p φ → Z.H 1 φ = T.gr.fil (yH D η l G φ)

variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}
namespace InvMember
variable (O : InvMember D η l G)
abbrev gr (u : W.M.F) : O.T.N.F := O.T.gr.fil u
abbrev G' (a : AA p j) : O.T.N.F := O.gr (G.up (j + 1) (fE a))
def Gop (g : FinitaryGLZModPow p j) (i : ℕ) : O.T.N.F := O.T.low fun d => FrameBlockSum G g ((Finset.range d).erase i)
end InvMember

end AbcFoundations.JetTheory
