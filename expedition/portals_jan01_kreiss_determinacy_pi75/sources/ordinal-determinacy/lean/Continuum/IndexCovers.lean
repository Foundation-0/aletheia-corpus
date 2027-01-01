import Continuum.AllRounds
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
abbrev Query := Z → Z → Z → Prop
def Readable (Q : Query) := ∀ {ι : Type} (i j : ι), Expressible (fun V v => Q V (v i) (v j))
variable {Φ : Query}

def menu (Φ : Query) (V J D : Z) := (space V D).sep fun E =>
  (∀ X ∈ D, ∃ Y ∈ E, ∀ t ∈ X, t ∈ Y) ∧
  ∃ p ∈ J, ∀ x ∈ D, x ∈ E ↔ Φ V p x

theorem menu_mem (v : ModelsZF V) (e : Readable Φ) (j' : J ∈ V) (d : D ∈ V) :
    menu Φ V J D ∈ V := by
  have t' : Expressible (fun V (r : Option (Fin 2) → Z) =>
    (∀ X ∈ r (some 0), ∃ Y ∈ r none, ∀ t ∈ X, t ∈ Y) ∧
    ∃ p ∈ r (some 1), ∀ x ∈ r (some 0), x ∈ r none ↔ Φ V p x) := by
    firstOrder; apply e
  exact t'.sep v (v.power _ d) ![D,J] (by intro i; fin_cases i; exact d; exact j')

theorem menu_size (v : ModelsZF V) (l : I ∈ V) (e : Readable Φ) (j' : J ∈ V)
    (d : D ∈ V) (s' : Lists V I J) : Lists V I (menu Φ V J D) := by
  let E := menu Φ V J D
  have u := menu_mem v e j' d
  let R := (prod J E).sep fun z => ∃ p ∈ J, ∃ Y ∈ E, z = pair p Y ∧ ∀ x ∈ D, x ∈ Y ↔ Φ V p x
  have t' : Expressible (fun V (r : Option (Fin 3) → Z) =>
    ∃ p ∈ r (some 0), ∃ Y ∈ r (some 1), r none = pair p Y ∧
      ∀ x ∈ r (some 2), x ∈ Y ↔ Φ V p x) := by firstOrder; apply e
  have w : R ∈ V := t'.sep v (v.product j' u) ![J,E,D] (by
    intro i; fin_cases i; exact j'; exact u; exact d)
  refine s'.chain ⟨R,w,?_,?_⟩ v l j' u
  · intro p X Y i j
    obtain ⟨_,_,_,_,q,h,a⟩ := mem_sep.mp i
    obtain ⟨_,_,_,_,r,k,b⟩ := mem_sep.mp j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    ext x
    exact ⟨fun t => (b _ ((in_space.mp (mem_sep.mp q).1).1 t)).mpr
      ((a _ ((in_space.mp (mem_sep.mp q).1).1 t)).mp t),
      fun t => (a _ ((in_space.mp (mem_sep.mp r).1).1 t)).mpr
        ((b _ ((in_space.mp (mem_sep.mp r).1).1 t)).mp t)⟩
  intro Y h
  obtain ⟨_,_,p,i,r⟩ := mem_sep.mp h
  exact ⟨p,i,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i,h⟩,p,i,Y,h,rfl,r⟩⟩

def Queries (Φ : Query) (V J D I H : Z) := ∀ p ∈ J,
  (∀ X ∈ D, ∃ Y ∈ D, Φ V p Y ∧ ∀ x ∈ X, x ∈ Y) →
    ∀ A ∈ V, Small V I A → ∃ Y ∈ D, Φ V p Y ∧ ∀ x ∈ A, x ∈ H ↔ x ∈ Y

theorem queries_code {ι : Type} (e : Readable Φ) (j d i h : ι) :
    Expressible (fun V r => Queries Φ V (r j) (r d) (r i) (r h)) := by
  unfold Queries Gap.Small Approx.Surjects; firstOrder <;> apply e
end
end CanonicalContinuum.Width
