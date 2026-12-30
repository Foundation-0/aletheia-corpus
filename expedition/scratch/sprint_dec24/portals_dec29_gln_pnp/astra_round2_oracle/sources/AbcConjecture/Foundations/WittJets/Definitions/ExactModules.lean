module
public import AbcConjecture.Foundations.JetTheory.FrameCones.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve
public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone Hadamard JetTheory

section Modules
variable {p m : ℕ}

abbrev Sm (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (AA p m)

def Cof (N : Sm p m) : Prop := ∀ᶠ l in atTop, eA l ∈ N

def IsAdmissibleModule (N : Sm p m) : Prop := N.FG ∨ Cof N

def rlen (A B : Sm p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def mv (g : FinitaryGLZModPow p m) (N : Sm p m) : Sm p m := N.map g.1.toLinearMap

def ln (a : AA p m) (j : ℕ) : Sm p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def diag (g : FinitaryGLZModPow p m) {d : ℕ} (j : Fin d → ℕ) : Sm p m := ⨆ l : Fin d, ln (JetTheory.fr g l) (j l)

def far (g : FinitaryGLZModPow p m) (d : ℕ) : Sm p m := Submodule.span _ (JetTheory.fr g '' Set.Ici d)

def hyp (g : FinitaryGLZModPow p m) (l : ℕ) : Sm p m := Submodule.span _ (JetTheory.fr g '' {l}ᶜ)

def Split (g : FinitaryGLZModPow p m) (N : Sm p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = diag g j ∨ N = diag g j ⊔ far g d)

def LivesOffFrameVector (g : FinitaryGLZModPow p m) (l : ℕ) (N : Sm p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (Cof N ∧ JetTheory.fr g l ∈ N)

def slopeSubmodule (g : FinitaryGLZModPow p m) (s : ZMod (p ^ (m + 1))) : Sm p m :=
  Submodule.span _ {JetTheory.fr g 0 + s • JetTheory.fr g 1, (p : ZMod (p ^ (m + 1))) • JetTheory.fr g 1}

end Modules

inductive Cone {L : Type} [RkLat L] (gen : Set (Fil L)) : Fil L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def Normal {L : Type} [RkLat L] (y : Fil L) : Prop := y.law = gaussianReal 0 (nrm y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def labelsAtZeroOneInfty {M : FiniteLengthSystem.{0} (Kb p)} (a b c : M.F) (v : OnePoint (Kb p)) : M.F :=
  if v = ((0 : Kb p) : OnePoint (Kb p)) then a else if v = ((1 : Kb p) : OnePoint (Kb p)) then b else c

open Classical in
def nodes3 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (Kb p)) :=
  {((0 : Kb p) : OnePoint (Kb p)), ((1 : Kb p) : OnePoint (Kb p)), OnePoint.infty}

structure ExactModuleModularLaw (m : ℕ) {M : FiniteLengthSystem.{0} (Kb p)} (κ : ℝ) (ζ : Sm p m → M.F) : Prop where
  mass : M.mass = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', IsAdmissibleModule N → IsAdmissibleModule N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  gram_fg_fg : ∀ N N' : Sm p m, N.FG → N'.FG → ip (ζ N) (ζ N') = κ * rlen (N ⊓ N') ⊥
  gram_fg_cofinite : ∀ N C : Sm p m, N.FG → Cof C → ip (ζ N) (ζ C) = -(κ * rlen N C)
  gram_cc : ∀ C C' : Sm p m, Cof C → Cof C' → ip (ζ C) (ζ C') = κ * rlen ⊤ (C ⊔ C')

structure ExactModuleLaws (m : ℕ) {M : FiniteLengthSystem.{0} (Kb p)} (κ : ℝ) (ζ : Sm p m → M.F) : Prop extends ExactModuleModularLaw m κ ζ where
  flat : ∀ g, FlatCone {y | Cone (ζ '' {N | Split g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | Split g N}) y → Normal y
  base : ∀ g, hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1}))) =
    hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (slopeSubmodule g 0)) (ζ (.span _ {JetTheory.fr g 0 + JetTheory.fr g 1})) (ζ (.span _ {JetTheory.fr g 1})))
  base_fib : ∀ g (s : ZMod p),
    hInf p (nodes3 p) (labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1}))) (rat p s) =
      ζ (.span _ {JetTheory.fr g 0, JetTheory.fr g 1}) ⊞₂ ζ (slopeSubmodule g s.val)

structure ExactModuleSystem (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) where
  act : FiniteLengthSystem.Act (FinitaryGLZModPow p m) Ω
  ζ : Sm p m → Ω.F
  laws : ExactModuleLaws m κ ζ
  equi : ∀ g N, IsAdmissibleModule N → act.fil g (ζ N) = ζ (mv g N)
  rm : ∀ g l j, j ≤ m + 1 → ∃ (M : FiniteLengthSystem.{0} (Kb p)) (φ : Ω.toPP.Hom M.toPP) (h : FiniteLengthSystem.PreservesLength φ) (o : M.F),
    Fil.Opp (FiniteLengthSystem.mapFiltration₂ φ (h Unit) (ζ (ln (JetTheory.fr g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = ln (JetTheory.fr g l) j') ∨ LivesOffFrameVector g l N →
      Fil.Keeps (FiniteLengthSystem.mapFiltration₂ φ (h Unit) (ζ (ln (JetTheory.fr g l) j))) o (FiniteLengthSystem.mapFiltration₂ φ (h Unit) (ζ N))

variable [NeZero p] {W : ResData p} {n : ℕ}

structure Blocks (ζ : Heights.Comb W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)) where
  Ω : σ → FiniteLengthSystem.{0} (Kb p)
  X : ∀ β, ExactModuleSystem (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toPP.Hom W.M.toPP
  lg : ∀ β, FiniteLengthSystem.PreservesLength (φ β)
  orth : ∀ β β' N N', β ≠ β' → IsAdmissibleModule N → IsAdmissibleModule N' →
    ip (FiniteLengthSystem.mapFiltration₂ (φ β) (lg β Unit) ((X β).ζ N)) (FiniteLengthSystem.mapFiltration₂ (φ β') (lg β' Unit) ((X β').ζ N')) = 0
  lineZ : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    FiniteLengthSystem.mapFiltration₂ (φ β) (lg β Unit) ((X β).ζ (ln (eA 0 + red p (j β + 1) y • eA 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  lineX : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    FiniteLengthSystem.mapFiltration₂ (φ β) (lg β Unit) ((X β).ζ (ln (eA 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure Exact (ζ : Heights.Comb W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, Heights.IsZeta ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a,
    Unif (fun ω α => E α ω) → Normal (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)),
    (∀ β, j β < n) → Unif (fun ω α => E α ω) → Nonempty (Blocks ζ κ j E)

end AbcFoundations.WittJets
