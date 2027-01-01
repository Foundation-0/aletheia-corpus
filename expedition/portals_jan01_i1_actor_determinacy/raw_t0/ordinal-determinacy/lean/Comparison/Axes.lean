import Comparison.Sum

/-! The two projections of the common measure. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


inductive Axis | fst | snd

def rect : Axis → Z → Z → Z
  | .fst, I, A => prod A I
  | .snd, I, A => prod I A

def coord : Axis → Z → Z → Z
  | .fst, x, _ => x
  | .snd, _, y => y

variable {a₀ : Axis}

theorem coord_mem (a : Axis) (hx : x ∈ I) (hy : y ∈ I) : coord a x y ∈ I := by
  cases a; exact hx; exact hy

theorem rectangle (m : ModelsZF D) (hi : I ∈ D) (ha : A ∈ powers D I) (a : Axis) :
    rect a I A ∈ powers D (prod I I) := by
  obtain ⟨r,s⟩ := mem_powers.mp ha
  cases a
  · refine mem_powers.mpr ⟨m.product r hi,?_⟩
    intro z e
    obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨s u,v⟩
  · refine mem_powers.mpr ⟨m.product hi r,?_⟩
    intro z e
    obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨u,s v⟩

theorem rect_iff (a : Axis) (hx : x ∈ I) (hy : y ∈ I) :
    pair x y ∈ rect a I A ↔ coord a x y ∈ A := by
  cases a
  · exact pair_mem_prod.trans (and_iff_left hy)
  · exact pair_mem_prod.trans (and_iff_right hx)

def Projects (D I P U : Z) (a : Axis) :=
  ∀ A ∈ powers D I, rect a I A ∈ P ↔ A ∈ U

theorem major_rect (h : Family D I F) (sub : A ⊆ I) :
    major D I F (rect .fst I A) = A := by
  ext x
  by_cases e : x ∈ I
  · obtain ⟨T,t,z⟩ := (isFunc_iff.mp h.2).2.2 _ e
    have u := measures_iff.mp t
    rw [row_iff h z]
    by_cases b : x ∈ A
    · have eq : row I (rect .fst I A) x = I := by ext y; simp [row,rect,b]
      exact iff_of_true (eq.symm ▸ u.unit) b
    · have eq : row I (rect .fst I A) x = ∅ := by ext y; simp [row,rect,b]
      exact iff_of_false (eq.symm ▸ u.proper) b
  exact iff_of_false (fun l => e (mem_sep.mp l).1) (fun l => e (sub l))

theorem minor_rect (h : Family D I G) (sub : A ⊆ I) :
    minor D I G (rect .snd I A) = A := by
  ext y
  by_cases e : y ∈ I
  · obtain ⟨T,t,z⟩ := (isFunc_iff.mp h.2).2.2 _ e
    have u := measures_iff.mp t
    rw [column_iff h z]
    by_cases b : y ∈ A
    · have eq : column I (rect .snd I A) y = I := by ext x; simp [column,rect,b]
      exact iff_of_true (eq.symm ▸ u.unit) b
    · have eq : column I (rect .snd I A) y = ∅ := by ext x; simp [column,rect,b]
      exact iff_of_false (eq.symm ▸ u.proper) b
  exact iff_of_false (fun l => e (mem_sep.mp l).1) (fun l => e (sub l))

def Pulls (I f : Z) (a : Axis) (p z : Z) :=
  ∃ x ∈ I, ∃ y ∈ I, p = pair x y ∧ pair (coord a x y) z ∈ f

def pull (I K f : Z) (a : Axis) := filterPairs (prod (prod I I) K) (Pulls I f a)

theorem pull_at (r : Rep D I K f) (a : Axis) (hx : x ∈ I) (hy : y ∈ I) :
    pair (pair x y) z ∈ pull I K f a ↔ pair (coord a x y) z ∈ f := by
  rw [pull,pair_filterPairs]
  constructor
  · rintro ⟨_,_,_,_,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact k
  exact fun k => ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,(pair_mem_prod.mp (r.fn.1 k)).2⟩,
    _,hx,_,hy,rfl,k⟩

theorem pull_rep (m : ModelsZF D) (hi : I ∈ D) (r : Rep D I K f) (a : Axis) :
    Rep D (prod I I) K (pull I K f a) := by
  have h : Definable (α := Fin 2) (fun _ v => Pulls (v 0) (v 1) a) := by
    intro β g p z; cases a <;> unfold Pulls coord <;> firstOrder
  refine ⟨r.bound,internal_pairs m (m.product (m.product hi hi) r.bound) (@h) (v := ![I,f])
    (by intro j; fin_cases j; exact hi; exact r.graph),⟨?_,?_⟩⟩
  · unfold pull filterPairs; exact sep_subset
  intro p e
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp e
  obtain ⟨z,t,q⟩ := r.fn.2 _ (coord_mem a hx hy)
  exact ⟨_,(pull_at r a hx hy).mpr t,fun _ w => q _ ((pull_at r a hx hy).mp w)⟩
end Square

end
end UniversalDet.TA
