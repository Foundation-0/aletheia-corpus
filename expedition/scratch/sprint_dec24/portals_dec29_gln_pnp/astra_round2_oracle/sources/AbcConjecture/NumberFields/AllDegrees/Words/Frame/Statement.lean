import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Words
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.E.EffectiveCorrespondence AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (ResData)

section Rows
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def frameShift (dep : ι → ℕ) (y : ι → Witt p) : Matrix (G.BlockVariableName dep) (G.BlockVariableName dep) (Witt p) :=
  Matrix.of (G.fr dep y fun a => Pi.single a 1)

def unitRows (dep : ι → ℕ) : G.BlockVariableName dep → G.BlockVariableName dep → Witt p := fun a => Pi.single a 1
end Rows

def FrameRows : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → Witt p) (w : G.BlockVariableName dep → A → Witt p),
    IsFrame (frameShift dep y) ∧ Matrix.of (G.fr dep y w) = frameShift dep y * Matrix.of w

def WordLeftLimit : Prop := ∀ {α L : Type} [RkLat L] (x : LatticeWord α) (f : α → Fil L) (b : α → ℝ),
  Tendsto (fun ε => ValLat.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (ValLat.val (x.eval fun a => (f a).step (b a))))

def WordNearEq : Prop := ∀ {α L : Type} [RkLat L] (x : LatticeWord α) (f g : α → Fil L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, ValLat.val (Θ u) = ValLat.val u) ∧
    x.All fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  ValLat.val (x.eval fun a => (f a).step (b a)) = ValLat.val (x.eval fun a => (g a).step (b a))

def FrameToUniform : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n)
  (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : G.BlockVariableName dep → A → Witt p) (σ : ℝ) (x : LatticeWord (G.Atom dep (ι → Witt p))),
    Continued ζ ξ κ l → Unif (fun ω α => Z α ω) → IsFrame (Matrix.of w) →
    ∃ E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n), Unif (fun ω α => E α ω) ∧
      ValLat.val (x.eval (atomValue ξ Z w σ)) = ValLat.val (x.eval (atomValue ξ E (unitRows dep) σ))

def UniformFree : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n)
  (ξ : CombOver W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)) (σ : ℝ) (x : LatticeWord (G.Atom dep (ι → Witt p))),
    Continued ζ ξ κ l → Unif (fun ω α => E α ω) → Unif (fun ω α => E' α ω) →
    ValLat.val (x.eval (atomValue ξ E (unitRows dep) σ)) = ValLat.val (x.eval (atomValue ξ E' (unitRows dep) σ))

end AbcNumberFields.DegreeFree.Words
