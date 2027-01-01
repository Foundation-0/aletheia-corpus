import V3Invariant.Presentation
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

/-- Indexed members of the classes, with the exact paper convention:
index i records all coordinates strictly below i, including at limits. -/
def Rows (M I K W y : Z) :=
  (tags M I K).sep fun z=>∃ i ∈ K, ∃ t ∈ space M (prod I K),
    z = pair i t ∧ (∀ v ∈ t, v ∈ prod I i) ∧ Matches W i t y

local notation "R₀" => Rows M I κ.toZFSet W (realized I κ.toZFSet G)

theorem tag_of (d : Arena M I R κ) (a : i ∈ Λ) (b : t ∈ assignments M I i) :
    pair i t ∈ T₀ := by
  obtain ⟨s,h⟩ := in_space.mp b
  exact (tags_iff d.ordinal).mpr ⟨a,in_space.mpr ⟨fun _ j=>
    prod_sub (fun _ k=>k) (fun _ k=>mem_insert_iff.mpr (.inr k)) (s j),h⟩⟩

theorem rows_iff (d : Arena M I R κ) : pair i t ∈ Rows M I Λ W y ↔
    i ∈ Λ ∧ t ∈ assignments M I i ∧ Matches W i t y := by
  constructor
  · intro h
    obtain ⟨_,j,a,s,w,e,u,v⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨a,in_space.mpr ⟨fun _ j=>u _ j,(in_space.mp w).2⟩,v⟩
  rintro ⟨a,b,h⟩
  exact mem_sep.mpr ⟨tag_of d a b,i,a,t,d.assignment a b,rfl,fun _ j=>(in_space.mp b).1 j,h⟩

theorem same_rows (d : Arena M I R κ)
    (f : FilterCode M I R W) (a : i ∈ Λ) (b : t ∈ assignments M I i) :
    pair i t ∈ R₀ ↔
      Matches W i t (segment I i g₀) := by
  rw [rows_iff d,and_iff_right a,and_iff_right b]
  have h := f.agrees (segment_agrees I i g₀)
  exact ⟨fun j=>d.matches_trans f j h.symm,fun j=>d.matches_trans f j h⟩

theorem classes_from_rows (d : Arena M I R κ) : Generates M R₀ C₀ := by
  intro V m s r
  have l := s d.levels
  have p := s (d.base.model.power _ (d.base.model.product d.toBoard.all.1 d.levels))
  have e : C₀ = (T₀).sep (fun z=>∃ i ∈ Λ, ∃ t ∈ Y₀,
      z = pair i t ∧ pair (Coding.through i) t ∈ R₀) := by
    ext z
    constructor
    · intro h
      obtain ⟨i,a,t,b,rfl⟩ := mem_prod.mp (mem_sep.mp (classes_sub h)).1
      obtain ⟨_,c,w⟩ := (classes_iff d.ordinal).mp h
      exact mem_sep.mpr ⟨classes_sub h,_,a,_,b,rfl,(rows_iff d).mpr ⟨(d.through_level a).1,c,w⟩⟩
    intro h
    obtain ⟨_,i,a,t,_,rfl,y⟩ := mem_sep.mp h
    exact (classes_iff d.ordinal).mpr ⟨a,((rows_iff d).mp y).2⟩
  rw [e]
  exact Boundary.Rel.sep m (s d.tags_mem) (by unfold Coding.through; model; apply Tm.adjoin m <;> model)

theorem rows_from_classes (d : Arena M I R κ) (g : Generic M P₀ S₀ G)
    (w : W ∈ M) (f : FilterCode M I R W) : Generates M C₀ R₀ := by
  intro V m s r
  have l := s d.levels
  have k := s d.toBoard.all.1
  have b := s w
  have p := s (d.base.model.power _ (d.base.model.product d.toBoard.all.1 d.levels))
  have e : R₀ = (T₀).sep (fun z=>∃ i ∈ Λ, ∃ t ∈ Y₀,
      z = pair i t ∧ (∀ v ∈ t, v ∈ prod I i) ∧
      ∃ u ∈ Y₀, pair i u ∈ C₀ ∧ Matches W i t u) := by
    ext z
    constructor
    · intro h
      obtain ⟨o,i,a,t,v,rfl,y,q⟩ := mem_sep.mp h
      have c := (d.through_level a).1
      have x := d.segment_ground g c
      have j := f.agrees (segment_agrees I (Coding.through i) g₀)
      exact mem_sep.mpr ⟨o,i,a,t,v,rfl,y,_,d.assignment c x,(classes_iff d.ordinal).mpr ⟨a,x,j⟩,
        d.matches_trans f q (j.symm.restrict (fun _ h=>mem_insert_iff.mpr (.inr h)))⟩
    intro h
    obtain ⟨o,i,a,t,v,rfl,y,u,_,j,q⟩ := mem_sep.mp h
    have k := ((classes_iff d.ordinal).mp j).2.2
    exact mem_sep.mpr ⟨o,i,a,t,v,rfl,y,
      d.matches_trans f q (k.restrict (fun _ h=>mem_insert_iff.mpr (.inr h)))⟩
  rw [e]
  exact Boundary.Rel.sep m (s d.tags_mem) (by unfold Matches; model)

end
end V3Invariant.Degrees
