import PCurvature.Hull.Words.Defs
import GaussianModel.Arakelov.Places.NormDescent
import PCurvature.Hull.Steps.Defs

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open Arakelov.Places (IsNearBoundedHeight)

variable [Ground] {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {m σ κ κ' γ α : Type} [Fintype σ] [DecidableEq σ]

variable (F) in
def fixing : Set GalQ := {g | ∀ x, g (algebraMap F Qbar x) = algebraMap F Qbar x}

variable (F) in
abbrev KF : SubField L := Arakelov.Places.numberField (fixing F)

variable (σ) in
structure Board where
  M : Width τ
  [linear : M.Linear]
  pos : 0 < M.scale
  leg : σ → Frame matrices M
  disjoint : Pairwise fun s s' => Disjoint (leg s).sites (leg s').sites
  width : Width τ
  frame : Frame matrices width
  equiv (i) : Fin (width i) ≃ (σ → Fin (M i))
  act_leg (s) {a} : Entries Adm a → (frame.act fun i => (onLeg s (a i)).submatrix (equiv i) (equiv i)) = (leg s).act a

attribute [instance] Board.linear

namespace Board
variable (B : Board σ)

def space (κ : Type) : Space B.width (fun i => κ × (σ → Fin (B.M i))) κ :=
  ⟨fun i => Prod.map id (B.equiv i).symm, .of_forall fun i => Function.injective_id.prodMap (B.equiv i).symm.injective⟩

abbrev op [Fintype κ] [Fintype κ'] (a : ∀ i, Matrix (κ' × (σ → Fin (B.M i))) (κ × (σ → Fin (B.M i))) F) : L.Map κ κ' :=
  B.frame.op (B.space κ) (B.space κ') fun i => (a i).map (algebraMap F Qbar)

abbrev shift (g : GalQ) : PartialFieldEmb (Pascal.field matrices) L := translate matrices (Real.log B.M.scale) g

def leaf (g : GalQ) (l : σ × Option F × ℝ) : L.Sub Unit := GaussianVarieties.Pascal.step (B.leg l.1).toActs (GaussianVarieties.Pascal.conj g (l.2.1.map (algebraMap F Qbar), l.2.2))

end Board

variable (F γ α) in
structure Params where
  share : γ → ℝ
  const : τ → α → 𝓞 F
  slight (a) : matrices.Size 0 fun i => algebraMap F Qbar (const i a)

abbrev each (κ : Type) [Finite κ] (u : L.Map Unit Unit) : L.Map κ κ := GaussianVarieties.Pascal.diag fun _ => u

def ofBlocks [Finite κ] [Finite κ'] (f : κ' → κ → L.Map Unit Unit) : L.Map κ κ' :=
  .comp (.ofMat (.pull (·, ()))) (.comp (.matrix f) (.ofMat (.pull Prod.fst)))

namespace Params
variable (P : Params F γ α)

def letter (B : Board σ) (g : GalQ) : Letter F σ γ α → L.Map Unit Unit
  | .rem s b n => (B.leg s).act fun i => Hull.rem (B.M i) (g (algebraMap F Qbar b)) (B.M.len (P.share n) i)
  | .band s k k' => (B.leg s).act fun i => (Hull.band (B.M i) (B.M.len (P.share k) i) (B.M.len (P.share k') i)).map (↑)
  | .const a => toMap (number fun i => algebraMap F Qbar (P.const i a))

def op [Finite κ] [Finite κ'] (W : Matrix κ' κ (Word F σ γ α)) (B : Board σ) (g : GalQ) : L.Map κ κ' :=
  ofBlocks fun k' k => FreeRing.lift (P.letter B g) (W k' k)

def hull [Finite m] (R : Recipe F m σ γ α) (a : ℝ) (B : Board σ) (g : GalQ) : L.Sub m :=
  (P.op R.out B g).image (Steps.graphStep (P.op R.test B g) (B.M.scale * a))

end Params

variable (F σ) in
structure Model where
  leaves : Finset (σ × Option F × ℝ)
  δ : ℝ
  pos : 0 < δ
  leaf : σ × Option F × ℝ → L.Sub Unit
  mem (l) : KF F (leaf l)

variable (F σ) in
def fine : Filter (Model F σ) := comap (fun A => (A.leaves, A.δ)) (atTop ×ˢ 𝓝 0)

structure Model.Carries (A : Model F σ) (B : Board σ) (g : GalQ) (u : L.Map Unit Unit) : Prop where
  bijective : Function.Bijective u
  cheap : IsNearBoundedHeight 0 (A.δ * B.M.scale) u.graph
  near : ∀ l ∈ A.leaves, dist (u.image (B.leaf g l)) (B.shift g (A.leaf l)) ≤ A.δ

variable (F) in
def Descends [Finite κ] (X : Board σ → GalQ → L.Sub κ) : Prop :=
  ∀ ε > 0, ∀ᶠ A in fine F σ, ∃ Y, KF F Y ∧ ∀ B g u, A.Carries B g u → dist ((each κ u).image (X B g)) (B.shift g Y) ≤ ε

end PCurvatureTheory.Hull
