import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Statement
import AbcConjecture.NumberFields.BinaryForm.Certificate.Defs

noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm AbcNumberFields.BinaryForm.Cert

def calcOneBound (B : ℕ → ℕ) : ℕ → ℕ := balanceBound (E.hgF (E.cqF B))

def formBoundOfCertificate (B : ℕ → ℕ) (q n : ℕ) : ℕ := formBound B (certificateShift q) (certificateDepth q) (certificateDegree q) q n

def upperBound (B : ℕ → ℕ) (n : ℕ) : ℕ := formBoundOfCertificate (calcOneBound B) 3 (n + 1)

def UpperBoundComputable : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * upperBound B n * (upperBound B n).factorial

end AbcNumberFields.DegreeFree.Form
