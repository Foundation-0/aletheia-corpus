import Continuum.RowUnion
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

def table (A I B D F : Z) := filterPairs (prod (prod A I) B) fun p y =>
  ∃ a ∈ A, ∃ i ∈ I, ∃ f ∈ D, p = pair a i ∧ pair a f ∈ F ∧ pair i y ∈ f

theorem table_mem (v : ModelsZF V) (a' : A ∈ V) (k : I ∈ V) (b' : B ∈ V)
    (d : D ∈ V) (h : F ∈ V) :
    table A I B D F ∈ V := by
  let w := fun i : Fin 4 => some (some (some i))
  have u : Expressible (fun _ (r : Option (Option (Option (Fin 4))) → Z) =>
    ∃ a ∈ r (w 0), ∃ i ∈ r (w 1), ∃ f ∈ r (w 2), r (some none) = pair a i ∧
      pair a f ∈ r (w 3) ∧ pair i (r none) ∈ f) := by firstOrder
  have m : InModel V ![A,I,D,F] := by intro i; fin_cases i; exact a'; exact k; exact d; exact h
  have t' := v.product (v.product a' k) b'
  obtain ⟨φ,c⟩ := u
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

theorem lay (v : ModelsZFC V) (a' : A ∈ V) (k : I ∈ V) (b' : B ∈ V)
    (l : H ∈ Thin V I A B) :
    ∃ X ∈ V, X ⊆ prod (prod A I) B ∧ UniqueValues X ∧
      ∀ a y, pair a y ∈ H → ∃ i ∈ I, pair (pair a i) y ∈ X := by
  let D := space V (prod I B)
  let E := (prod A D).sep fun t =>
    ∃ a ∈ A, ∃ f ∈ D, t = pair a f ∧ RowList I B H a f
  obtain ⟨p,u⟩ := mem_sep.mp l
  obtain ⟨s',j⟩ := in_space.mp p
  have d : D ∈ V := v.1.power _ (v.1.product k b')
  have e : Expressible (fun _ (r : Option (Fin 5) → Z) =>
    ∃ a ∈ r (some 0), ∃ f ∈ r (some 1), r none = pair a f ∧
      RowList (r (some 2)) (r (some 3)) (r (some 4)) a f) := by
    unfold RowList; firstOrder
  have z : E ∈ V := e.sep v.1 (v.1.product a' d) ![A,D,I,B,H] (by
    intro i; fin_cases i; exact a'; exact d; exact k; exact b'; exact j)
  have co (a) (ha : a ∈ A) : ∃ f ∈ D, pair a f ∈ E := by
    obtain ⟨f,t,w⟩ := u _ ha
    have q : f ∈ D := in_space.mpr ⟨w.1.1,t⟩
    exact ⟨f,q,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,q⟩,a,ha,f,q,rfl,w⟩⟩
  obtain ⟨F,h,fn,q⟩ := Omega.select v a' d z co
  have read (a f) (w : pair a f ∈ F) : RowList I B H a f := by
    obtain ⟨_,_,_,_,_,y,r⟩ := mem_sep.mp (q w)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    exact r
  refine ⟨_,table_mem v.1 a' k b' d h,by unfold table filterPairs; exact sep_subset,?_,?_⟩
  · intro t x y i j
    obtain ⟨_,_,_,_,_,_,_,p₁,c₁,w₁⟩ := pair_filterPairs.mp i
    obtain ⟨_,_,_,_,_,_,_,p₂,c₂,w₂⟩ := pair_filterPairs.mp j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (p₁.symm.trans p₂)
    obtain rfl := isFunc_unique fn c₁ c₂
    exact isFunc_unique (read _ _ c₁).1 w₁ w₂
  intro a y i
  obtain ⟨ha,hy⟩ := pair_mem_prod.mp (s' i)
  obtain ⟨f,t,w⟩ := (isFunc_iff.mp fn).2.2 _ ha
  obtain ⟨r,g,m⟩ := (read _ _ w).2 _ hy i
  exact ⟨r,g,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ha,g⟩,hy⟩,
    a,ha,r,g,f,t,rfl,w,m⟩⟩
end
end CanonicalContinuum.Width
