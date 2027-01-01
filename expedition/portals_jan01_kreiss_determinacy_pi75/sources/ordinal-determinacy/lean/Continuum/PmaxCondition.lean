import Continuum.IdealFilter

namespace CanonicalContinuum.Star.Pmax
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star CanonicalContinuum.Star.Iterate
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r S : Z}
abbrev Theory := Set (Form (Fin 1))
variable {Φ : Theory}

/-- The finite fragment in the condition definition is a separate parameter.
The predicate is the ideal and the distinguished parameter is a. -/
def Satisfies (Φ : Theory) (M I a : Z) :=
  ∀ φ ∈ Φ, Form.sat M (fun x => x ∈ I) φ (fun _ => a)

def Antichain (P R A : Z) :=
  A ⊆ P ∧ ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ P, relates R r p → relates R r q → p = q

def Martin (M L : Z) := ∀ P ∈ M, ∀ R ∈ M, Validation.Ordered P R → P.Nonempty →
  (∀ A ∈ M, Antichain P R A → Lists M omegaZ A) →
  ∀ D ∈ M, D ⊆ prod L P → Reflection.DenseRows L P R D →
  ∃ H ∈ M, Reflection.FilterOn P R H ∧ Reflection.HitAll L H D

def Amenable (M I : Z) := ∀ X ∈ M, X ∩ I ∈ M

def diagonal (L I F : Z) :=
  L.sep fun j => ∃ i ∈ j, ∃ X ∈ I, pair i X ∈ F ∧ j ∈ X

structure Normal (M L I : Z) : Prop where
  proper : L ∉ I
  domain : I ⊆ M ∧ ∀ x ∈ I, x ⊆ L
  initial : ∀ i ∈ L, i ∈ I
  down : ∀ X ∈ I, ∀ Y ∈ M, Y ⊆ X → Y ∈ I
  join : ∀ X ∈ I, ∀ Y ∈ I, X ∪ Y ∈ I
  diagonalUnion : ∀ F ∈ M, IsFunc L I F → diagonal L I F ∈ I

def relative (M L a x : Z) := Construct.sectionL M (insert a (insert x L)) ∅

def RealTest (M L a : Z) :=
  ∃ x ∈ M, x ⊆ omegaZ ∧ L ∈ relative M L a x ∧ First (relative M L a x) omegaZ L

structure Suitable (Φ : Theory) (M I a : Z) (α : Ord) : Prop where
  model : M.IsTransitive
  fragment : Satisfies Φ M I a
  omega : omegaZ ∈ M
  first : Next M Ω₀ α
  uncountable : Ordinal.omega0 < α
  ma : Martin M α.toZFSet
  trace : Amenable M I
  ideal : Normal M α.toZFSet I
  parameter : a ∈ M ∧ a ⊆ α.toZFSet
  real : RealTest M α.toZFSet a

theorem Suitable.stage (s : Suitable Φ M I a α) : Stage M I a :=
  ⟨s.model,s.ideal.domain.1,s.parameter.1⟩

theorem Suitable.relative_trans (s : Suitable Φ M I a α) (u : x ⊆ omegaZ) :
    (insert a (insert x Λ)).IsTransitive := by
  have l := s.uncountable
  intro y i z j
  apply mem_insert_iff.mpr
  apply Or.inr
  apply mem_insert_iff.mpr
  apply Or.inr
  rcases mem_insert_iff.mp i with rfl|t
  · exact s.parameter.2 j
  rcases mem_insert_iff.mp t with rfl|t
  · exact Limit.Packing.sub l.le (u j)
  exact (isOrdinal_toZFSet α).isTransitive _ t j

end
end CanonicalContinuum.Star.Pmax
