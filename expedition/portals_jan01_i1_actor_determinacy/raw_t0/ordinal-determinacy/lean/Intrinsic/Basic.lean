import Boundary.Final
import Boundary.SumLaw
import Comparison.Upper
import Comparison.Cross

namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}


def FixedHit (D I U Y F : Z) :=
  ∀ A ∈ D, IsFunc I (powers D Y) A → (∀ i ∈ I, ev A i ⊆ ev F i) →
    (AE U fun i => (ev A i).Nonempty) → ∃ y ∈ Y, AE U fun i => y ∈ ev A i

structure Witness (D I U Y F : Z) : Prop where
  internal : F ∈ D
  fn : IsFunc I (powers D Y) F
  cover : ∀ y ∈ Y, AE U fun i => y ∈ ev F i
  hit : FixedHit D I U Y F

def R (D I U Y : Z) := ∃ F, Witness D I U Y F

def Rows (D I J U H Q : Z) :=
  Family D I J Q ∧ ∀ E ∈ powers D (prod I J),
    E ∈ H ↔ AE U fun i => AE (ev Q i) fun t => pair i t ∈ E

def Columns (D I J V H P : Z) :=
  Family D J I P ∧ ∀ E ∈ powers D (prod I J),
    E ∈ H ↔ AE V fun t => AE (ev P t) fun i => pair i t ∈ E

def Second (D I J H V : Z) :=
  ∀ A ∈ powers D J, prod I A ∈ H ↔ A ∈ V

def First (D I J H U : Z) :=
  ∀ A ∈ powers D I, prod A J ∈ H ↔ A ∈ U

def JointDiag (D I J H Y : Z) :=
  ∀ E ∈ D, IsFunc Y H E →
    filterPairs (prod I J) (fun i t => ∀ y ∈ t, pair i t ∈ ev E y) ∈ H

def FirstDiag (D I J H X : Z) :=
  ∀ E ∈ D, IsFunc X H E →
    filterPairs (prod I J) (fun i t => ∀ x ∈ i, pair i t ∈ ev E x) ∈ H

end
end UniversalDet.Intrinsic
