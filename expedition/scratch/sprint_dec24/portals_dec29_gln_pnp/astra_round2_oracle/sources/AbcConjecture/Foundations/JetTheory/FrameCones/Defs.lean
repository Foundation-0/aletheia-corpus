module

public import AbcConjecture.Foundations.JetTheory.DigitBandCharts
public import AbcConjecture.Foundations.JetTheory.GradedUltraproduct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

def ιE : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def ιO : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev AA (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev FinitaryGLZModPow (p j : ℕ) := FinitaryGLRing (ZMod (p ^ (j + 1)))
abbrev fE (a : AA p j) : NameSampleSpace → ZMod (p ^ (j + 1)) := form _ ιE a
abbrev eA (l : ℕ) : AA p j := Finsupp.single l 1
abbrev fr (g : FinitaryGLZModPow p j) (l : ℕ) : AA p j := g.1 (eA l)
def frBlk (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (l : ℕ) : Blk := ⟨rho _ ι g, {nm (p ^ (j + 1)) (ι l)}⟩
def Theta (W : ResData p) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) : W.M.F :=
  finsetBoxSum β.support fun l => lev ((frBlk ι g l).top W) ((frBlk ι g l).neg W) (β l)
def FrameBlockSum (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (s : Finset ℕ) : W.M.F := finsetBoxSum s fun l => G.up (j + 1) (fE (fr g l))
def StandardFrameSum (G : UniformVariablePoint W j) (d : ℕ) : W.M.F := FrameBlockSum G 1 (Finset.range d)
def IsShift (p j d : ℕ) (σ : Ren) : Prop :=
  Renaming σ.1 (nms (p ^ (j + 1)) ιE d ∪ nms (p ^ (j + 1)) ιO d) ∧ ∀ l < d,
    variableMap₂ σ (coord (p ^ (j + 1)) (ιE l)) = (fun ω => coord (p ^ (j + 1)) (ιE l) ω + coord (p ^ (j + 1)) (ιO l) ω) ∧
    variableMap₂ σ (coord (p ^ (j + 1)) (ιO l)) = coord (p ^ (j + 1)) (ιO l)
def LivesOffOddNames (p j : ℕ) (u : W.M.F) : Prop := ∃ I, LivesOn I u ∧ ∀ l, nm (p ^ (j + 1)) (ιO l) ∉ I
def LivesOffEvenAndOddNames (p j : ℕ) (u : W.M.F) : Prop := ∃ I, LivesOn I u ∧ ∀ l, nm (p ^ (j + 1)) l ∉ I
def VarOffA (p j : ℕ) {Δ : Type} (Z : NameSampleSpace → Δ) : Prop :=
  ∃ I : Finset Name, DependsOn Z (I : Set Name) ∧ ∀ l, nm (p ^ (j + 1)) l ∉ I
def Prec (d : ℕ) (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  LivesOffOddNames p j u ∧ Fil.Keeps ((Blk.names (nms (p ^ (j + 1)) ιE d)).top W) (negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d)) u ∧
    ∀ σ, IsShift p j d σ → σ • (u ⊞₂ Theta W ιO g β) = u ⊞₂ Theta W ιO g β
def InFrameCone (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, Prec d g β u ∧ ip (StandardFrameSum G d) u = ip (StandardFrameSum G d) (Theta W ιE g β)
def FrameConeClosure (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) : Set W.M.F := closure {u | ∃ β, InFrameCone G g β u}
theorem exists_finitaryGLAction (W : ResData p) (j : ℕ) : ∃ a : Act (FinitaryGLZModPow p j) W.M, ∀ g y, a.fil g y = rho _ ιE g • y :=
  ⟨Act.comp ⟨W.act, W.act_length⟩ (rho _ ιE), fun _ _ => rfl⟩
def finitaryGLAction (W : ResData p) (j : ℕ) : Act (FinitaryGLZModPow p j) W.M := (exists_finitaryGLAction W j).choose
theorem finitaryGLAction_fil (g : FinitaryGLZModPow p j) (y : W.M.F) : (finitaryGLAction W j).fil g y = rho _ ιE g • y := (exists_finitaryGLAction W j).choose_spec g y

end AbcFoundations.JetTheory
