import Foundations.Words
import Foundations.Paths

/-! The two labeled edges of the binary tree are definable by finite
formulas. No external choice of a tree is used as a model parameter. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet
variable {M P Q F L U V X Y : Z} {side : Bool}

def pool (M P : Z) := P.powerset ∩ M

theorem pooled : X ∈ pool M P ↔ X ⊆ P ∧ X ∈ M :=
  mem_inter.trans (and_congr mem_powerset Iff.rfl)

theorem Part.pooled (h : Part M P U) : U ∈ pool M P := Foundations.pooled.mpr ⟨h.sub,h.inside⟩

def Arm (b : Bool) (P p x : Z) := if b then below p x else conflict P p x

def Link (b : Bool) (P F w U X : Z) :=
  ∃ p ∈ P, (∃ i ∈ w, FirstAt P F U i p) ∧
    ∀ x ∈ P, x ∈ X ↔ x ∈ U ∧ Arm b P p x

theorem link_formula {ι : Type} (p f w u x : ι) (b : Bool) :
    Expressible (fun _ v => Link b (v p) (v f) (v w) (v u) (v x)) := by
  unfold Link FirstAt Divides Arm
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    unfold conflict below <;> firstOrder

def links (M P F : Z) (b : Bool) :=
  (prod (pool M P) (pool M P)).sep fun z =>
    ∃ U ∈ pool M P, ∃ X ∈ pool M P, z = pair U X ∧ Link b P F omegaZ U X

namespace Listing
variable (t : Listing M P F)
include t

theorem pool_mem : pool M P ∈ M := t.model.power _ t.carrier

theorem links_mem (b : Bool) : links M P F b ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ u ∈ v (some 0), ∃ x ∈ v (some 0), v none = pair u x ∧
      Link b (v (some 1)) (v (some 2)) (v (some 3)) u x) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · apply Expressible.ordered
    apply link_formula
  exact c.sep t.model (t.model.product t.pool_mem t.pool_mem) ![pool M P,P,F,omegaZ]
    (by intro i; fin_cases i; exact t.pool_mem; exact t.carrier; exact t.graph; exact t.model.omega_mem)

theorem links_iff (h : Part M P U) :
    pair U X ∈ links M P F side ↔ X = child P F U side := by
  have arm (x : Z) : x ∈ child P F U side ↔ x ∈ U ∧ Arm side P (pivot P F U) x := by
    cases side <;> exact mem_sep
  constructor
  · intro e
    obtain ⟨u,_,v,hv,eq,p,_,hp,k⟩ := (mem_sep.mp e).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rw [t.determined hp (t.chosen h)] at k
    ext x
    rw [arm]
    exact ⟨fun hx => (k _ ((pooled.mp hv).1 hx)).mp hx,fun hx => (k _ (h.sub hx.1)).mpr hx⟩
  rintro rfl
  have a := (t.next h side).pooled
  have hit := t.chosen h
  have hp : pivot P F U ∈ P := by
    obtain ⟨_,_,_,k,_⟩ := hit
    exact k
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h.pooled,a⟩,_,h.pooled,_,a,rfl,_,hp,hit,fun x _ => arm x⟩

end Listing

def states (M P Q : Z) := prod (pool M P) (pool M Q)

def edges (M P Q F L : Z) :=
  (prod (states M P Q) (states M P Q)).sep fun z =>
    ∃ a ∈ states M P Q, ∃ c ∈ states M P Q, z = pair a c ∧
    ∃ u ∈ pool M P, ∃ v ∈ pool M Q, ∃ x ∈ pool M P, ∃ y ∈ pool M Q,
      a = pair u v ∧ c = pair x y ∧
      ((pair u x ∈ links M P F true ∧ pair v y ∈ links M Q L true) ∨
       (pair u x ∈ links M P F false ∧ pair v y ∈ links M Q L false))

namespace Listing
variable (a : Listing M P F) (b : Listing M Q L)
include a b

theorem states_mem : states M P Q ∈ M := a.model.product a.pool_mem b.pool_mem

theorem edges_mem : edges M P Q F L ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 7) → Z) =>
    ∃ r ∈ v (some 0), ∃ s ∈ v (some 0), v none = pair r s ∧
    ∃ u ∈ v (some 1), ∃ w ∈ v (some 2), ∃ x ∈ v (some 1), ∃ y ∈ v (some 2),
      r = pair u w ∧ s = pair x y ∧
      ((pair u x ∈ v (some 3) ∧ pair w y ∈ v (some 4)) ∨
       (pair u x ∈ v (some 5) ∧ pair w y ∈ v (some 6)))) := by firstOrder
  exact c.sep a.model (a.model.product (a.states_mem b) (a.states_mem b))
    ![states M P Q,pool M P,pool M Q,links M P F true,links M Q L true,
      links M P F false,links M Q L false] (by
        intro i; fin_cases i
        · exact a.states_mem b
        · exact a.pool_mem
        · exact b.pool_mem
        · exact a.links_mem true
        · exact b.links_mem true
        · exact a.links_mem false
        · exact b.links_mem false)

theorem advance (hu : Part M P U) (hv : Part M Q V) (bit : Bool) :
    pair (pair U V) (pair (child P F U bit) (child Q L V bit)) ∈ edges M P Q F L := by
  have x := (a.next hu bit).pooled
  have y := (b.next hv bit).pooled
  have i : pair U V ∈ states M P Q := pair_mem_prod.mpr ⟨hu.pooled,hv.pooled⟩
  have j := pair_mem_prod.mpr ⟨x,y⟩
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,_,i,_,j,rfl,
    _,hu.pooled,_,hv.pooled,_,x,_,y,rfl,rfl,?_⟩
  have e := And.intro ((a.links_iff (side := bit) hu).mpr rfl) ((b.links_iff (side := bit) hv).mpr rfl)
  cases bit
  · exact .inr e
  exact .inl e

theorem decode (hu : Part M P U) (hv : Part M Q V)
    (e : pair (pair U V) X ∈ edges M P Q F L) :
    ∃ bit, X = pair (child P F U bit) (child Q L V bit) := by
  obtain ⟨_,_,_,_,h,_,_,_,_,_,_,_,_,eu,ex,k⟩ := (mem_sep.mp e).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eu
  subst X
  rcases k with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨true,congrArg₂ pair ((a.links_iff hu).mp p) ((b.links_iff hv).mp q)⟩
  exact ⟨false,congrArg₂ pair ((a.links_iff hu).mp p) ((b.links_iff hv).mp q)⟩
end Listing
end
end UniversalDet.Foundations
