import V3Invariant.Prefixes
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

local notation "g₀" => realized I κ.toZFSet G
local notation "T₀" => tags M I κ.toZFSet
local notation "Y₀" => space M (prod I κ.toZFSet)
local notation "C₀" => classes M I κ.toZFSet W (realized I κ.toZFSet G)

local notation "R₀" => Rows M I κ.toZFSet W (realized I κ.toZFSet G)

/-- The graph of the literal sequence of classes. -/
def classAt (S X i : Z) := X.sep fun t=>pair i t ∈ S
def sequence (M I K W y : Z) :=
  graphOn K (classAt (Rows M I K W y) (space M (prod I K)))

local notation "z₀" => sequence M I κ.toZFSet W (realized I κ.toZFSet G)

theorem sequence_iff (d : Arena M I R κ) (f : FilterCode M I R W) :
    pair i X ∈ z₀ ↔ i ∈ Λ ∧ ∀ t,
      t ∈ X ↔ t ∈ assignments M I i ∧ Matches W i t (segment I i g₀) := by
  unfold sequence
  rw [mem_graphOn]
  constructor
  · rintro ⟨j,a,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ⟨a,?_⟩
    intro t
    rw [classAt,mem_sep]
    constructor
    · intro v
      have b := ((rows_iff d).mp v.2).2.1
      exact ⟨b,(same_rows d f a b).mp v.2⟩
    rintro ⟨b,h⟩
    exact ⟨d.assignment a b,(same_rows d f a b).mpr h⟩
  rintro ⟨a,h⟩
  refine ⟨_,a,congrArg (pair i) ?_⟩
  ext t
  rw [classAt,mem_sep,h]
  constructor
  · rintro ⟨b,w⟩
    exact ⟨d.assignment a b,(same_rows d f a b).mpr w⟩
  intro v
  have b := ((rows_iff d).mp v.2).2.1
  exact ⟨b,(same_rows d f a b).mp v.2⟩

theorem sequence_from (d : Arena M I R κ) : Generates M R₀ z₀ := by
  intro V m s h
  have b := s (d.base.model.power _ (d.base.model.product d.toBoard.all.1 d.levels))
  exact graph_mem m (s d.levels) (by unfold classAt; model)

theorem sequence_to (d : Arena M I R κ) : Generates M z₀ R₀ := by
  intro V m s h
  have a := s d.levels
  have b := s (d.base.model.power _ (d.base.model.product d.toBoard.all.1 d.levels))
  have e : R₀ = (T₀).sep (fun z=>∃ i ∈ Λ, ∃ t ∈ Y₀,
      z = pair i t ∧ ∃ X ∈ ⋃₀ (⋃₀ z₀), pair i X ∈ z₀ ∧ t ∈ X) := by
    ext z
    constructor
    · intro v
      obtain ⟨p,i,y,t,w,rfl,_⟩ := mem_sep.mp v
      have g : pair i (classAt R₀ Y₀ i) ∈ z₀ := mem_graphOn.mpr ⟨_,y,rfl⟩
      have l : classAt R₀ Y₀ i ∈ ⋃₀ (⋃₀ z₀) := by
        apply mem_sUnion_of_mem (mem_pair.mpr (.inr rfl) :
          classAt R₀ Y₀ i ∈ ({i,classAt R₀ Y₀ i} : Z))
        apply mem_sUnion_of_mem _ g
        exact mem_pair.mpr (.inr rfl)
      exact mem_sep.mpr ⟨p,i,y,t,w,rfl,_,l,g,mem_sep.mpr ⟨w,v⟩⟩
    intro v
    obtain ⟨_,i,_,t,_,rfl,X,_,g,k⟩ := mem_sep.mp v
    obtain ⟨j,_,l⟩ := mem_graphOn.mp g
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    exact (mem_sep.mp k).2
  rw [e]
  exact Boundary.Rel.sep m (s d.tags_mem) (by model)

theorem code_exact (d : Setting M I R κ) (g : Generic M P₀ S₀ G) :
    ∃ F ∈ M, Approx.Surjects Λ T₀ F ∧
      (∀ W, AllFilters V₀ I R W →
        Represents M V₀ Λ (representative M I Λ F G W)
          (sequence M I Λ W g₀) ∧
        (∀ J, Region V₀ I R J → (sequence M I Λ W g₀ ∈ intermediateModel M I R Λ J G ↔ J ∈ W))) ∧
      ∀ x ∈ V₀, x ⊆ Λ → ∃ W, AllFilters V₀ I R W ∧ Represents M V₀ Λ x (sequence M I Λ W g₀) := by
  obtain ⟨F,a,h,l,_,_⟩ := d.degrees g
  refine ⟨_,a,h,?_,?_⟩
  · intro W w
    obtain ⟨u,f⟩ := (d.same_filters g).mp w
    obtain ⟨i,t,c,r⟩ := d.via_code g a h u
    have y := c.trans ((rows_from_classes d.toArena g u f).trans (sequence_from d.toArena))
    have b := (sequence_to d.toArena).trans ((classes_from_rows d.toArena).trans r)
    refine ⟨⟨i,t,y,b⟩,?_⟩
    intro J j
    have q := (Intermediate.projected d.zfc d.toBoard ((d.same_regions g).mp j) g).1
    exact Iff.trans ⟨b _ q.zfc.1 q.sub,y _ q.zfc.1 q.sub⟩ ((l _ w).2.2 _ j)
  intro x i s
  obtain ⟨U,k,j,_,q,t⟩ := d.read_both g s i
  exact ⟨_,(d.same_filters g).mpr ⟨k,j⟩,i,s,
    q.trans ((rows_from_classes d.toArena g k j).trans (sequence_from d.toArena)),
    (sequence_to d.toArena).trans ((classes_from_rows d.toArena).trans t)⟩

end
end V3Invariant.Degrees
