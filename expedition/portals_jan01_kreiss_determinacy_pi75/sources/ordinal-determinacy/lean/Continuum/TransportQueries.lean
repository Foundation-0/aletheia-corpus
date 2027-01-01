import Continuum.Acquires
namespace CanonicalContinuum.Width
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
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve

def RangeOf (M I A D : Z) := ∀ X ∈ M, X ∈ D ↔
  Relation X A ∧ ∀ i ∈ A, ∃ f ∈ M, RowList I A X i f

theorem range_code (i a d : ι) : Expressible (fun M v => RangeOf M (v i) (v a) (v d)) := by
  unfold RangeOf Relation RowList; firstOrder

theorem range_iff (m : ModelsZF M) (u : D ∈ M) :
    RangeOf M I A D ↔ D = Thin M I A A := by
  constructor
  · intro h
    ext x
    rw [Thin,mem_sep,in_space,← relation_iff]
    exact ⟨fun p => ⟨⟨((h _ (m.trans _ u p)).mp p).1,m.trans _ u p⟩,
      ((h _ (m.trans _ u p)).mp p).2⟩,fun p => (h _ p.1.2).mpr ⟨p.1.1,p.2⟩⟩
  rintro rfl x p
  rw [Thin,mem_sep,in_space,← relation_iff,and_iff_left p]

theorem transport (m : ModelsZF M) (n : ModelsZF N)
    (e : Elementary (fun _ => False) M N f₁) (r : Readable Φ)
    (i' : I ∈ M) (a' : A ∈ M) (j' : J ∈ M)
    (h : H ∈ Thin M I A A) (q : Queries Φ M J (Thin M I A A) I H) :
    f₁ H ∈ Thin N (f₁ I) (f₁ A) (f₁ A) ∧
    Queries Φ N (f₁ J) (Thin N (f₁ I) (f₁ A) (f₁ A)) (f₁ I) (f₁ H) := by
  let D := Thin M I A A
  have d : D ∈ M := thin_mem m i' a' a'
  have t := m.trans _ d h
  have u : InModel M ![I,A,D] := by intro i; fin_cases i; exact i'; exact a'; exact d
  have eq : f₁ D = Thin N (f₁ I) (f₁ A) (f₁ A) := (range_iff n (e.maps d)).mp
    (((range_code 0 1 2).transfer e m.trans n.trans _ u).mp ((range_iff m d).mpr rfl))
  have w : InModel M ![J,D,I,H] := by intro i; fin_cases i; exact j'; exact d; exact i'; exact t
  rw [← eq]
  exact ⟨(e.mem t d).mp h,((queries_code r 0 1 2 3).transfer e m.trans n.trans _ w).mp q⟩

theorem big_down (u : M ⊆ V) (k : Λ ∈ M) (l : Omega.Big V κ) : Omega.Big M κ := by
  refine ⟨⟨k,?_⟩,l.uncountable,fun _ h _ i => l.reg _ h _ (u i)⟩
  exact fun _ h ⟨f,i,p⟩ => l.card.2 _ h ⟨f,u i,p⟩

theorem Full.lists (u : Full M V) (i : I ∈ M) (a : A ∈ M) (ne : A.Nonempty)
    (w : Lists V I A) : Lists M I A := by
  obtain ⟨F,h,p,c⟩ := w
  obtain ⟨g,m,t,b⟩ := Columns.total u.outer (u.sub i) (u.sub a) ne h p c
  exact ⟨g,u.graph i a m t,isFunc_unique t,b⟩
end
end CanonicalContinuum.Width
