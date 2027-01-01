import Continuum.LocalCharacterization
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}

def Listed (V K I X : Z) :=
  (∀ x ∈ X, x ∈ K) ∧ ∃ f ∈ V, Approx.Surjects I X f

def Tests (V K L D U R : Z) :=
  ∃ C ∈ V,
    ((∀ Y ∈ C, Listed V K L Y) ∧
      ∀ X ∈ V, Listed V K L X → ∃ Y ∈ C, ∀ x ∈ X, x ∈ Y) ∧
    (∀ X ∈ V, Listed V K L X →
      (∀ A ∈ V, Small V L A → ∃ Y ∈ C, ∀ x ∈ A, x ∈ X ↔ x ∈ Y) → X ∈ C) ∧
    ∀ I ∈ C, ∀ J ∈ C, ∀ F ∈ V, ∀ G ∈ V, Sorted I D F → Sorted J D G →
      ∃ E ∈ U, Consumes I J D R F G E

theorem list_local : X ∈ listed V K I ↔ X ∈ V ∧ Listed V K I X := by
  rw [listed,mem_sep,in_space]
  exact ⟨fun h => ⟨h.1.2,fun _ i => h.1.1 i,h.2⟩,
    fun h => ⟨⟨fun _ i => h.2.1 _ i,h.1⟩,h.2.2⟩⟩

theorem tests_iff (v : V.IsTransitive) : Tests V K L D U R ↔ Test V K L D U R := by
  constructor
  · rintro ⟨C,h,⟨a,b⟩,c,e⟩
    refine ⟨C,h,⟨⟨h,fun _ i => list_local.mpr ⟨v _ h i,a _ i⟩,?_⟩,?_⟩,e⟩
    · intro X i
      obtain ⟨k',l⟩ := list_local.mp i
      obtain ⟨Y,w,s'⟩ := b X k' l
      exact ⟨Y,w,fun _ j => s' _ j⟩
    intro X i
    obtain ⟨k',l⟩ := list_local.mp i
    exact c X k' l
  rintro ⟨C,h,⟨⟨_,a,b⟩,c⟩,e⟩
  refine ⟨C,h,⟨fun _ i => (list_local.mp (a i)).2,?_⟩,
    (fun _ i l => c _ (list_local.mpr ⟨i,l⟩)),e⟩
  intro X i l
  obtain ⟨Y,w,s'⟩ := b X (list_local.mpr ⟨i,l⟩)
  exact ⟨Y,w,fun _ j => s' j⟩

set_option maxHeartbeats 650000 in
theorem tests_code {ι : Type} (a b c d e : ι) : Expressible (fun V v =>
    Tests V (v a) (v b) (v c) (v d) (v e)) := by
  unfold Tests Listed Small Approx.Surjects Sorted Consumes
  firstOrder
end
end CanonicalContinuum.Gap
