import Continuum.UniformDefinition
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

abbrev Rule := Z → Z → Z → Z → Prop

def Coded (q : Rule) :=
  ∀ {ι : Type} (i j k : ι), Expressible (fun M v => q M (v i) (v j) (v k))

def Closed (M : Z) (q : Rule) :=
  ∀ A ∈ M, ∀ X ∈ M, ∀ Y ∈ M, A.sep (q M X Y) ∈ M

theorem closed_of_zf {q : Rule} (m : ModelsZF M) (c : Coded q) : Closed M q := by
  intro A a X x Y y
  exact (c (some (0 : Fin 2)) (some 1) none).sep m a ![X,Y]
    (by intro i; fin_cases i; exact x; exact y)

theorem closed_code {q : Rule} (c : Coded q) :
    Expressible (fun M (_ : ι → Z) => Closed M q) := by
  have e : Expressible (fun M (_ : ι → Z) =>
      ∀ A ∈ M, ∀ X ∈ M, ∀ Y ∈ M, ∃ B ∈ M,
        (∀ i ∈ B, i ∈ A) ∧ ∀ i ∈ A, i ∈ B ↔ q M X Y i) := by
    firstOrder; apply c
  obtain ⟨φ,h⟩ := e
  refine ⟨φ,fun W m S v u => (h W m S v u).trans ?_⟩
  constructor
  · intro r A a X x Y y
    obtain ⟨B,b,l,t'⟩ := r A a X x Y y
    have eq : B = A.sep (q W X Y) := Intermediate.restrict_ext (fun _ i => l _ i) t'
    exact eq ▸ b
  intro r A a X x Y y
  exact ⟨_,r A a X x Y y,fun _ i => (mem_sep.mp i).1,
    fun _ i => mem_sep.trans (and_iff_right i)⟩

def equalAt : Rule := fun M F G x => ∃ y ∈ M, pair x y ∈ F ∧ pair x y ∈ G
def memberAt : Rule := fun M F G x =>
  ∃ y ∈ M, ∃ z ∈ M, pair x y ∈ F ∧ pair x z ∈ G ∧ y ∈ z
def exclude : Rule := fun _ B _ x => x ∉ B
def both : Rule := fun _ B C x => x ∈ B ∧ x ∈ C
def project : Rule := fun _ B R x => ∃ y ∈ B, pair x y ∈ R
def copy : Rule := fun M _ _ z => ∃ x ∈ M, z = pair x x
def duplicate : Rule := fun M y _ z => ∃ x ∈ M, z = pair x y
def snd : Rule := fun M _ _ z =>
  ∃ t ∈ M, ∃ x ∈ M, ∃ y ∈ M, z = pair t y ∧ t = pair x y
def carry : Rule := fun M F _ z =>
  ∃ t ∈ M, ∃ x ∈ M, ∃ y ∈ M, ∃ a ∈ M, z = pair t a ∧ t = pair x y ∧ pair x a ∈ F

def Operations (M : Z) :=
  Closed M equalAt ∧ Closed M memberAt ∧ Closed M exclude ∧ Closed M both ∧
  Closed M project ∧ Closed M copy ∧ Closed M duplicate ∧ Closed M snd ∧ Closed M carry

theorem operations_code : Expressible (fun M (_ : ι → Z) => Operations M) := by
  unfold Operations
  repeat' first | apply Expressible.conj | apply closed_code
  all_goals
    intro τ i j k
    simp only [equalAt,memberAt,exclude,both,project,copy,duplicate,snd,carry]
    firstOrder

theorem operations (m : ModelsZF M) : Operations M := by
  unfold Operations
  repeat' first | apply And.intro | apply closed_of_zf m
  all_goals
    intro τ i j k
    simp only [equalAt,memberAt,exclude,both,project,copy,duplicate,snd,carry]
    firstOrder
end
end CanonicalContinuum.Validation
