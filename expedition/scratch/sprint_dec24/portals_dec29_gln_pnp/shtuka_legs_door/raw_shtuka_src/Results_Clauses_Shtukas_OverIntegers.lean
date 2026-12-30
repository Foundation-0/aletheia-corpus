import Results.Clauses.Shtukas.Defs
import GaussianModel.AllRanks.ShtukaField.FarPoints
import GaussianModel.AllRanks.RestrictionOfScalars.Adeles

noncomputable section

open scoped MatrixGroups
open Grand GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes

namespace MainClauses.ShtukasOverIntegers

variable {n : ℕ}

def lentFrame : GL (Fin n) MainClauses.ShtukasOverIntegers.Adele →* GL (Fin n) Grand.𝔸 :=
  Matrix.GeneralLinearGroup.map (Grand.𝔸.toAdele.symm.toRingHom : MainClauses.ShtukasOverIntegers.Adele →+* Grand.𝔸)

def lentDirection (α : Forms MainClauses.ShtukasOverIntegers.Qbar n) : Fin n → GaussianFoundations.Motives.Qbar :=
  fun i => α (Pi.single i 1)

section OverField

variable [Grand.HasField n]

def FramedDatum.IsOverFld (x : FramedDatum n) : Prop :=
  lentFrame x.g ∈ Grand.linearGL n ∧
    ∀ μ j (c : Grand.Fld n), ∀ ℓ ∈ (x.T.T μ).W j, dualMult (Grand.mult n) c ℓ ∈ (x.T.T μ).W j

variable (n) in
def RestrictedMaximalCompact : Subgroup (GL (Fin n) Grand.𝔸) :=
  Subgroup.map (Grand.resGL n) (maximalCompact (Grand.Fld n) (Grand.frank n))

variable (n) in
def ShtukaDatumClassOver :=
  Quot fun x y : {x : FramedDatum n // x.IsOverFld} =>
    FramedDatum.SameOrbit ((RestrictedMaximalCompact n).comap lentFrame) x.1 y.1

end OverField

section Phi

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def MultiplesModel (g : GL (Fin n) Grand.𝔸) (α : Fin n → GaussianFoundations.Motives.Qbar) (b a : PositiveReals) :
    Grand.FarModel L n := fun w l =>
  ((Grand.Far.levels W).frame (a.1 * w.1)).toActs.model (l.2 / w.1) (Grand.Far.vectors g l.1)
    (Grand.FarPoint.site ⟨g, α⟩) fun t => b.1 * l.1 (Grand.Far.address g t) / (a.1 * w.1)

def expDeg (g : GL (Fin n) Grand.𝔸) (b a : PositiveReals) : ℝ := Grand.Far.density g * b.1 / a.1

def PhiSimple (g : GL (Fin n) MainClauses.ShtukasOverIntegers.Adele) (α : Forms MainClauses.ShtukasOverIntegers.Qbar n) (b a : PositiveReals) (_hα : α ≠ 0)
    (_hba : b < a) : Grand.FarModel L n :=
  MultiplesModel W (lentFrame g) (lentDirection α) b a

end Phi

end MainClauses.ShtukasOverIntegers
