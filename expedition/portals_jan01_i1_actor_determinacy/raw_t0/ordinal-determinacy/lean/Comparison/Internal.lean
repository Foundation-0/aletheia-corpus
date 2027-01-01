import Comparison.Factors

/-! The internal measure is represented by a sequence taking values
in ν(I). Membership of a section in this one point of the first
ultrapower determines the full iterated ultrafilter. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


def sliceAt : Axis → Z → Z → Z → Z
  | .fst => row
  | .snd => column

def Sections (D I R f : Z) (axis : Axis) :=
  Rep D I (powers D I) f ∧ ∀ i ∈ I, pair i (sliceAt axis I R i) ∈ f

theorem section_rep (m : ModelsZF D) (hi : I ∈ D) (hr : R ∈ D) (axis : Axis) :
    ∃ f, Sections D I R f axis := by
  have h : Definable (α := Fin 1)
      (fun _ v x y => (match axis with | .fst => pair x y | .snd => pair y x) ∈ v 0) := by
    intro β g x y; cases axis <;> firstOrder
  obtain ⟨_,a,b,c⟩ := section_graph m hi hi (@h) (v := ![R]) (by intro i; fin_cases i; exact hr)
  refine ⟨_,⟨m.power _ hi,a,b⟩,?_⟩
  cases axis <;> exact c

theorem internal_point (h : Family D I F) (u : IsMeasure D I U) (m : ModelsZF D) (hi : I ∈ D) :
    Rep D I (measures D I) F ∧
    ∀ K g, Rep D I K g → ConstantClass U g (measures D I) → Belongs U F g := by
  refine ⟨⟨measures_internal m hi,h.1,h.2⟩,?_⟩
  rintro K g r ⟨S,s,k⟩
  refine ⟨_,s,?_⟩
  intro i a x b y c
  rw [(r.fn.2 _ ((u.parts s).2 a)).unique c (k _ a)]
  exact (pair_mem_prod.mp (h.2.1 b)).2

def level : Axis → Z → Z → Z → Z → Z
  | .fst => major
  | .snd => minor

theorem level_mem (m : ModelsZF D) (hi : I ∈ D) (h : Family D I F) (hr : R ∈ D) (axis : Axis) :
    level axis D I F R ∈ powers D I := by
  cases axis
  · exact major_mem m hi h hr
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ T ∈ v (some 0), pair (v none) T ∈ v (some 1) ∧ ∃ A ∈ T,
      ∀ x ∈ v (some 2), x ∈ A ↔ pair x (v none) ∈ v (some 3)) := by firstOrder
  exact mem_powers.mpr ⟨p.sep m hi ![measures D I,F,I,R]
    (by intro i; fin_cases i; exact measures_internal m hi; exact h.1; exact hi; exact hr),by unfold level minor; exact sep_subset⟩

theorem iterated (m : ModelsZF D) (hi : I ∈ D) (u : IsMeasure D I U) (h : Family D I F)
    (hr : R ∈ D) {axis : Axis} (s : Sections D I R f axis) :
    Belongs U f F ↔ level axis D I F R ∈ U := by
  have atT {i T} (t : pair i T ∈ F) : i ∈ level axis D I F R ↔ sliceAt axis I R i ∈ T := by
    cases axis
    · exact row_iff h t
    · exact column_iff h t
  constructor
  · rintro ⟨S,a,q⟩
    apply u.upward _ a _ (level_mem m hi h hr axis)
    intro i e
    have t := (u.parts a).2 e
    obtain ⟨T,b,_⟩ := h.2.2 _ t
    exact (atT b).mpr (q _ e _ (s.2 _ t) _ b)
  · intro e
    refine ⟨_,e,?_⟩
    intro i t x a T b
    have z := (u.parts e).2 t
    rw [(s.1.fn.2 _ z).unique a (s.2 i z)]
    exact (atT b).mp t

/-- §2.2 iterated ultrafilter equation on the full product.
For the second axis the outer variable occupies the second coordinate. -/
structure Internal (D I P U F : Z) (axis : Axis) : Prop where
  family : Family D I F
  point : Rep D I (measures D I) F
  member : ∀ K g, Rep D I K g → ConstantClass U g (measures D I) → Belongs U F g
  sections : ∀ R ∈ powers D (prod I I), ∃ f, Sections D I R f axis
  iterate : ∀ R ∈ powers D (prod I I), ∀ f, Sections D I R f axis → (R ∈ P ↔ Belongs U f F)
  embedding : Factor D I P U axis

theorem internal (m : ModelsZF D) (hi : I ∈ D) (u : IsMeasure D I U) (h : Family D I F)
    (q : IsMeasure D (prod I I) P) (axis : Axis)
    (law : ∀ R ∈ powers D (prod I I), R ∈ P ↔ level axis D I F R ∈ U) :
    Internal D I P U F axis := by
  obtain ⟨a,b⟩ := internal_point h u m hi
  refine ⟨h,a,b,fun _ hr => section_rep m hi (mem_powers.mp hr).1 _,
    fun _ hr _ s => (law _ hr).trans (iterated m hi u h (mem_powers.mp hr).1 s).symm,
    factor m hi u q ?_⟩
  intro A ha
  rw [law _ (rectangle m hi ha axis)]
  have eq : level axis D I F (rect axis I A) = A := by
    cases axis
    · exact major_rect h (mem_powers.mp ha).2
    · exact minor_rect h (mem_powers.mp ha).2
  rw [eq]
end Square

end
end UniversalDet.TA
