import Continuum.TableCover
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

theorem up (m : ModelsZF M) (k' : Λ ∈ M) : (Order.succ κ).toZFSet ∈ M := by
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one]
  exact m.adjoin k' k'

theorem lists_iff (m : ModelsZF M) (k' : Λ ∈ M) (x' : X ∈ M) :
    Lists M Λ X ↔ Short M (Order.succ κ) X := by
  constructor
  · rintro ⟨F,v,u,c⟩
    exact short_of_partial m (small_ordinal m (up m k') (Order.lt_succ κ)) k' x' v
      (fun _ _ _ _ _ _ i j => u i j) c
  rintro ⟨α,l,F,v,fn,h⟩
  exact Lists.adjust ⟨F,v,isFunc_unique fn,h⟩ (sub (Order.lt_succ_iff.mp l)) (fun _ i => i)

theorem smaller_list (l : Short M κ X) : Lists M Λ X := by
  obtain ⟨α,t',F,f',fn,c⟩ := l
  exact Lists.adjust ⟨F,f',isFunc_unique fn,c⟩ (sub t'.le) (fun _ i => i)

theorem enlarge (l : Lists M I X) (v : M ⊆ V) : Lists V I X := by
  obtain ⟨F,b',f',c⟩ := l
  exact ⟨F,v b',f',c⟩

def listed (M K I : Z) := (space M K).sep fun A => ∃ f ∈ M, Approx.Surjects I A f

theorem listed_iff (m : ModelsZF M) (k' : I ∈ M) (p' : I.Nonempty) :
    A ∈ listed M K I ↔ (A ⊆ K ∧ A ∈ M) ∧ A.Nonempty ∧ Lists M I A := by
  rw [listed,mem_sep,in_space]
  apply and_congr_right
  intro l
  constructor
  · rintro ⟨f,u,fn,c⟩
    obtain ⟨i,i'⟩ := p'
    obtain ⟨y,a',_⟩ := (isFunc_iff.mp fn).2.2 _ i'
    exact ⟨⟨y,a'⟩,f,u,isFunc_unique fn,c⟩
  rintro ⟨ne,f,u,v,c⟩
  exact Columns.total m k' l.2 ne u v c

theorem listed_mem (m : ModelsZF M) (k' : K ∈ M) (i' : I ∈ M) : listed M K I ∈ M := by
  have e : Expressible (fun M (v : Option (Fin 1) → Z) =>
    ∃ f ∈ M, Approx.Surjects (v (some 0)) (v none) f) := by unfold Approx.Surjects; firstOrder
  exact e.sep m (m.power _ k') (fun _ => I) (fun _ => i')

def CofinalFamily (V K I D : Z) := D ∈ V ∧ D ⊆ listed V K I ∧
  ∀ X ∈ listed V K I, ∃ Y ∈ D, X ⊆ Y

theorem cofinal (m : ModelsZF M) (v : ModelsZF V) (s' : M ⊆ V)
    (c : Cover M V (Order.succ κ)) (k' : K ∈ M) (l : Λ ∈ M) (n : (Λ).Nonempty) :
    CofinalFamily V K Λ (listed M K Λ) := by
  refine ⟨s' (listed_mem m k' l),?_,?_⟩
  · intro A h
    obtain ⟨⟨j,i'⟩,ne,w⟩ := (listed_iff m l n).mp h
    exact (listed_iff v (s' l) n).mpr ⟨⟨j,s' i'⟩,ne,enlarge w s'⟩
  intro X h
  obtain ⟨⟨j,i'⟩,⟨y,u⟩,w⟩ := (listed_iff v (s' l) n).mp h
  obtain ⟨Y,b',d,f',r'⟩ := c _ k' _ i' j ((lists_iff v (s' l) i').mp w)
  exact ⟨Y,(listed_iff m l n).mpr ⟨⟨f',b'⟩,⟨y,d u⟩,(lists_iff m l b').mpr r'⟩,d⟩
end
end CanonicalContinuum.Gap
