import Continuum.PositionCode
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

/-- Score estimates and the small-support reflection conclusion for
a single tower. Separate from absolute computation of the test. -/
def Criterion (V I Y : Z) :=
  ∃ (κ : Type 1) (v : Z → κ → UniversalDet.Ord),
    Scores (Long.lists V I Y)
      (table true (Long.lists V I Y) Y (trace V I))
      (table false (Long.lists V I Y) Y (trace V I)) v ∧
    ∀ S ∈ V, S ⊆ Y → (S ∈ Berkeley.sets V Y ↔
      ∀ f ∈ Long.lists V I Y, Constant v f → Hit Y (trace V I) f S)

theorem Criterion.full (h : Criterion M I Y) (m : ModelsZF M) (i : I ∈ M) (y : Y ∈ M) :
    result M I Y = Berkeley.sets M Y := by
  obtain ⟨κ,v,s,u⟩ := h
  have f := Long.lists_mem m i y
  have c := trace_mem m i
  have e (S) (a : S ∈ M) (b : S ⊆ Y) : Test M I Y S ↔ S ∈ Berkeley.sets M Y := by
    rw [u _ a b]
    exact forall_congr' fun _ => forall_congr' fun k =>
      imp_congr (s.exact m f (table_mem m f y c) (table_mem m f y c) k) Iff.rfl
  ext S
  rw [result_iff]
  exact ⟨fun z => (e _ z.1.2 z.1.1).mp z.2,fun z =>
    ⟨(Berkeley.mem_sets.mp z).1,
      (e _ (Berkeley.mem_sets.mp z).1.2 (Berkeley.mem_sets.mp z).1.1).mpr z⟩⟩

theorem Criterion.shared (h : Criterion V I Y)
    (m : ModelsZF V) (d : ModelsZF D) (i : I ∈ V) (y : Y ∈ V) (j : I ∈ D) (x : Y ∈ D)
    (p : trace V I = trace D I) (q : Long.lists V I Y = Long.lists D I Y) :
    Test V I Y S ↔ Test D I Y S := by
  obtain ⟨κ,v,s,_⟩ := h
  have f := Long.lists_mem m i y
  have c := trace_mem m i
  have g : Long.lists V I Y ∈ D := by rw [q]; exact Long.lists_mem d j x
  have a : trace V I ∈ D := by rw [p]; exact trace_mem d j
  unfold Test
  rw [← p,← q]
  exact forall_congr' fun _ => forall_congr' fun k => imp_congr
    ((s.exact m f (table_mem m f y c) (table_mem m f y c) k).trans
      (s.exact d g (table_mem d g x a) (table_mem d g x a) k).symm) Iff.rfl

theorem Criterion.restrict (h : Criterion V I Y) (l : ListsFrom D V ρ)
    (j : I ∈ D) (x : Y ∈ D) (b : I ⊆ ρ.toZFSet) (k : Berkeley.sets V Y ∈ D) :
    result D I Y = Berkeley.sets V Y := by
  have p (S : Z) := h.shared (S := S) l.outer.1 l.ground (l.sub j) (l.sub x) j x
    (Shared.trace_eq l j b) (Shared.functions l j b x)
  have e := h.full l.outer.1 (l.sub j) (l.sub x)
  ext S
  rw [result_iff]
  constructor
  · rintro ⟨⟨s,a⟩,t⟩
    rw [← e]
    exact result_iff.mpr ⟨⟨s,l.sub a⟩,(p S).mpr t⟩
  intro z
  have old := l.ground.trans _ k z
  rw [← e] at z
  exact ⟨⟨(result_iff.mp z).1.1,old⟩,(p S).mp (result_iff.mp z).2⟩

end
end CanonicalContinuum.Positions
