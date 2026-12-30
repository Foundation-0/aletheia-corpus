module

public import AbcConjecture.Foundations.Places.VariableEntropy.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace AbcFoundations.JetTheory

abbrev NameSampleSpace := Omega Name
abbrev Ren := GG Name
def UniformNameMeasure : Measure NameSampleSpace :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (Alphabet.size m))).toMeasure
instance : IsProbabilityMeasure UniformNameMeasure := by unfold UniformNameMeasure; infer_instance
def pr (A : NameSampleSpace → Prop) : ℝ := UniformNameMeasure.real {ω | A ω}
open Classical in
def nameCountingProb (I : Finset Name) (A : NameSampleSpace → Prop) : ℝ :=
  FiniteEntropy₂.pr fun x : (n : I) → Fin (Alphabet.size (n : Name)) => A (extend I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : NameSampleSpace → Γ) : Prop := ∃ I : Finset Name, DependsOn Z (I : Set Name)
abbrev pair (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : NameSampleSpace → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev variableMap₂ (g : Ren) (Z : NameSampleSpace → Γ) : NameSampleSpace → Γ := Z ∘ g.1.symm
def CoordinateRestriction₂ (I : Finset Name) : NameSampleSpace → ((n : I) → Fin (Alphabet.size (n : Name))) := fun ω n => ω n
def Unif [Fintype Γ] (E : NameSampleSpace → Γ) : Prop := Loc E ∧ ∀ c, pr (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, pr (fun ω => Z ω = c ∧ Z' ω = z) = pr (fun ω => Z ω = c) * pr (fun ω => Z' ω = z)
def IndepF {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, NameSampleSpace → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, pr (fun ω => ∀ α, Z α ω = c α) = ∏ α, pr (fun ω => Z α ω = c α)
def CondIndep (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) (E : NameSampleSpace → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, pr (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * pr (fun ω => E ω = e) =
    pr (fun ω => Z ω = c ∧ E ω = e) * pr (fun ω => Z' ω = z ∧ E ω = e)
def SameLaw (Z Z' : NameSampleSpace → Γ) : Prop := ∀ c, pr (fun ω => Z ω = c) = pr (fun ω => Z' ω = c)
def FunOf (Z' : NameSampleSpace → Δ) (Z : NameSampleSpace → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : NameSampleSpace → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (pr fun ω => Z ω = c)
def Balanced [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def nameMap (τ : ℕ → Equiv.Perm ℕ) (n : Name) : Name := (n.1, τ n.1 n.2)
def sampleSpacePerm (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm NameSampleSpace where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def ExchangesNames (g : Ren) (I I' : Finset Name) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = sampleSpacePerm τ ∧ (∀ n, nameMap τ (nameMap τ n) = n) ∧ I.image (nameMap τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → nameMap τ n = n

structure Blk where
  g : Ren
  I : Finset Name
namespace Blk
def var (B : Blk) : Var Name := Var.move B.g.1 (fine B.I)
def cov (B : Blk) : Var Name := Var.move B.g.1 (off B.I)
def GeneratesBlock {Γ : Type} (B : Blk) (Z : NameSampleSpace → Γ) : Prop := Setoid.ker Z = B.var
def VarOn {Γ : Type} (B : Blk) (Z : NameSampleSpace → Γ) : Prop := B.var ≤ Setoid.ker Z
def VarOff {Γ : Type} (B : Blk) (Z : NameSampleSpace → Γ) : Prop := Loc Z ∧ B.cov ≤ Setoid.ker Z
def move (g : Ren) (B : Blk) : Blk := ⟨g * B.g, B.I⟩
def names (I : Finset Name) : Blk := ⟨1, I⟩
def Split (B B₁ B₂ : Blk) : Prop :=
  ∃ (g : Ren) (I₁ I₂ : Finset Name), Disjoint I₁ I₂ ∧ B₁.var = (Blk.mk g I₁).var ∧ B₁.cov = (Blk.mk g I₁).cov ∧
    B₂.var = (Blk.mk g I₂).var ∧ B₂.cov = (Blk.mk g I₂).cov ∧
    B.var = (Blk.mk g (I₁ ∪ I₂)).var ∧ B.cov = (Blk.mk g (I₁ ∪ I₂)).cov
end Blk

def nm (q l : ℕ) : Name := (q - 2, l)
def coord (q l : ℕ) : NameSampleSpace → ZMod q := fun ω => ((ω (nm q l) : ℕ) : ZMod q)

end AbcFoundations.JetTheory
