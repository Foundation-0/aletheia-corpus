import Continuum.OrdinalClubTable
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
local notation "F₀" => Long.lists M I Y
local notation "C₀" => trace M I

def Less (d : Bool) (Y C f g : Z) :=
  ∃ T ∈ C, ∀ i ∈ T, ∃ a ∈ Y, ∃ b ∈ Y, pair i a ∈ f ∧ pair i b ∈ g ∧
    (if d then a ∈ b else a ∈ b ∨ a = b)

def table (d : Bool) (F Y C : Z) := filterPairs (prod F F) (Less d Y C)

def Row (d : Bool) (F Y C P : Z) :=
  (∀ z ∈ P, ∃ f ∈ F, ∃ g ∈ F, z = pair f g) ∧
  ∀ f ∈ F, ∀ g ∈ F, pair f g ∈ P ↔ Less d Y C f g

theorem table_iff : pair f g ∈ table d F Y C ↔ (f ∈ F ∧ g ∈ F) ∧ Less d Y C f g := by
  rw [table,pair_filterPairs,pair_mem_prod]

theorem row_iff : Row d F Y C P ↔ P = table d F Y C := by
  have s : table d F Y C ⊆ prod F F := by unfold table filterPairs; exact sep_subset
  constructor
  · intro h
    ext z
    constructor
    · intro a
      obtain ⟨x,i,y,j,rfl⟩ := h.1 z a
      exact table_iff.mpr ⟨⟨i,j⟩,(h.2 x i y j).mp a⟩
    intro a
    obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (s a)
    exact (h.2 x i y j).mpr (table_iff.mp a).2
  rintro rfl
  exact ⟨fun _ i => mem_prod.mp (s i),fun _ i _ j => table_iff.trans (and_iff_right ⟨i,j⟩)⟩

theorem less_code (d : Bool) (y c f g : ι) :
    Expressible (fun _ v => Less d (v y) (v c) (v f) (v g)) := by
  cases d <;> simp only [Less, Bool.false_eq_true, ite_false, ite_true] <;> firstOrder

theorem row_code (d : Bool) (f y c p : ι) :
    Expressible (fun _ v => Row d (v f) (v y) (v c) (v p)) := by
  unfold Row
  apply Expressible.conj
  · firstOrder
  iterate 2 apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply less_code

theorem table_mem (m : ModelsZF M) (t : F ∈ M) (y : Y ∈ M) (k : C ∈ M) :
    table d F Y C ∈ M :=
  Long.filter_in (i := ![Y,C]) m (m.product t t)
    (less_code d (some (some (some 0))) (some (some (some 1))) (some none) none)
    (by intro i; fin_cases i; exact y; exact k) (by intros; rfl)

def Functions (M I Y F : Z) := ∀ f ∈ M, f ∈ F ↔ IsFunc I Y f

theorem functions_iff (m : ModelsZF M) (a : F ∈ M) :
    Functions M I Y F ↔ F = F₀ := by
  constructor
  · intro e
    ext f
    rw [Long.lists_iff]
    exact ⟨fun i => ⟨m.trans _ a i,(e f (m.trans _ a i)).mp i⟩,fun j => (e f j.1).mpr j.2⟩
  rintro rfl
  exact fun _ i => Long.lists_iff.trans (and_iff_right i)

def Hit (Y C f S : Z) :=
  (∃ T ∈ C, ∀ i ∈ T, ∃ x ∈ Y, pair i x ∈ f ∧ x ∈ S) ∨
   ∃ T ∈ C, ∀ i ∈ T, ∃ x ∈ Y, pair i x ∈ f ∧ x ∉ S

def Test (M I Y S : Z) :=
  ∀ f ∈ (Long.lists M I Y), Pass M (Long.lists M I Y) (table true (Long.lists M I Y) Y (trace M I)) (table false (Long.lists M I Y) Y (trace M I)) f → Hit Y (trace M I) f S

end
end CanonicalContinuum.Positions
