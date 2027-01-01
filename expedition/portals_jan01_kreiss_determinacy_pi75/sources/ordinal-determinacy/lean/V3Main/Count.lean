import V3Main.ForceBound
import Continuum.Names
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy
namespace Bits
local notation "Δ" => δ.toZFSet
local notation "Ε" => ε.toZFSet

open CanonicalContinuum.Binary CanonicalContinuum.ChainCondition
open UniversalDet.Search.Code.Collapse
variable {Q T Y₁ : Z}
local notation "P₀" => Binary.conditions M w₀ Ε
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

def usable (w P R T x Y : Z) :=
  (∀ i ∈ w, ∀ q ∈ P, pair i q ∈ Y → pair x q ∈ T) ∧
  ∀ p ∈ P, pair x p ∈ T →
    ∃ i ∈ w, ∃ q ∈ P, pair i q ∈ Y ∧ ∃ r ∈ P, relates R r p ∧ relates R r q

/-- Use one extra symbol (the poset itself) for an empty row. In the
    nonempty case take a countable enumeration of a maximal antichain. -/
theorem get_row (w : Control M P R δ) (n : Next M Ω₀ δ) (u : T ∈ M) (a : x ∈ w₀) :
    ∃ Y ∈ sequences M (insert P P), usable w₀ P R T x Y := by
  have m := w.base.model
  have p := w.base.order.conditions
  let D := P.sep fun q => pair x q ∈ T
  have d : D ∈ M := by
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
    exact e.sep m p ![x,T] (by intro i; fin_cases i; exact m.trans _ m.omega_mem a; exact u)
  obtain ⟨α,l,F,f,g,_,b⟩ := w.maximal d sep_subset
  by_cases h : α.toZFSet.Nonempty
  · have i := low m w.length l
    obtain ⟨A,k,t,r⟩ := n.small _ l
    obtain ⟨H,e,func,onto⟩ := Columns.total m m.omega_mem i h k t r
    have z := m.compose_mem m.omega_mem i d e f
    have j := compose_function func g
    refine ⟨_,word.mpr ⟨z,widen (show D ⊆ insert P P from
      fun _ h => mem_insert_of_mem _ (mem_sep.mp h).1) j⟩,?_,?_⟩
    · intro y _ q _ h
      exact (mem_sep.mp (pair_mem_prod.mp (j.1 h)).2).2
    intro q bq hq
    obtain ⟨i,hi,r,v,t,o⟩ := b q (mem_sep.mpr ⟨bq,hq⟩)
    obtain ⟨x,hx,k⟩ := onto i hi
    exact ⟨x,hx,r,v,pair_mem_compose.mpr ⟨hx,(pair_mem_prod.mp (g.1 t)).2,i,hi,k,t⟩,o⟩
  refine ⟨_,flat_mem m (m.adjoin p p) (mem_insert _ _),?_,?_⟩
  · intro i _ y l k
    exact ((mem_irrefl P) (mem_singleton.mp (pair_mem_prod.mp k).2 ▸ l)).elim
  intro q bq hq
  obtain ⟨i,hi,_⟩ := b q (mem_sep.mpr ⟨bq,hq⟩)
  exact (h ⟨i,hi⟩).elim

def found (w G Y : Z) := ∃ i ∈ w, ∃ q ∈ G, pair i q ∈ Y

theorem get_bit (b : Base M P R) (g : Generic M P R G) (d : Down w₀ R T)
    (a : x ∈ w₀) (y : Y ∈ M) (h : usable w₀ P R T x Y) :
    found w₀ G Y ↔ x ∈ readBits w₀ G T := by
  constructor
  · rintro ⟨i,hi,q,hq,t⟩
    exact mem_sep.mpr ⟨a,q,hq,h.1 i hi q (g.cond _ hq) t⟩
  intro v
  obtain ⟨_,p,i,e⟩ := mem_sep.mp v
  let D := P.sep fun r => ∃ j ∈ w₀, ∃ q ∈ P, pair j q ∈ Y ∧ relates R r q
  have k : D ∈ M := by
    have l : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        ∃ j ∈ v (some 0), ∃ q ∈ v (some 1), pair j q ∈ v (some 2) ∧
          relates (v (some 3)) (v none) q) := by firstOrder
    exact l.sep b.model b.order.conditions ![w₀,P,Y,R] (by
      intro j; fin_cases j; exact b.model.omega_mem; exact b.order.conditions; exact y; exact b.order.order)
  obtain ⟨r,s,t⟩ := b.below g k i (by
    intro q m l
    obtain ⟨j,z,p,m',f,r,c,d',w⟩ := h.2 q m (d a l e)
    exact ⟨r,mem_sep.mpr ⟨c,j,z,p,m',f,w⟩,d'⟩)
  obtain ⟨_,j,u,q,n,f,l⟩ := mem_sep.mp t
  exact ⟨j,u,q,g.upward _ s _ n l,f⟩

def recorded (w G A F X : Z) :=
  ∀ i ∈ w, i ∈ X ↔ ∃ Y ∈ A, pair i Y ∈ F ∧ found w G Y

theorem record (m : ModelsZFC M) (w : Control M P R δ) (n : Next M Ω₀ δ)
    (g : Generic M P R G) (a : X ∈ space V₁ w₀) :
    ∃ F ∈ wordNames M P, recorded w₀ G (sequences M (insert P P)) F X := by
  have b := w.base
  have k := m.1.omega_mem
  have p := b.order.conditions
  obtain ⟨subx,h⟩ := in_space.mp a
  obtain ⟨T,t,d,rfl⟩ := (nice_iff b g k subx).mp h
  have u := (mem_inter.mp t).2
  let A := sequences M (insert P P)
  have s : A ∈ M := sequences_in m.1 (m.1.adjoin p p)
  let U := filterPairs (prod w₀ A) (usable w₀ P R T)
  have l : U ∈ M := by
    let j := fun i : Fin 4 => some (some (some i))
    have e : Expressible (fun _ (v : Forcing.Three (Fin 4) → Z) =>
        usable (v (j 0)) (v (j 1)) (v (j 2)) (v (j 3)) (v (some none)) (v none)) := by
      unfold usable; firstOrder
    have env : InModel M ![w₀,P,R,T] := by
      intro i; fin_cases i; exact k; exact p; exact b.order.order; exact u
    exact Long.filter_in m.1 (m.1.product k s) e env (fun _ _ _ => Iff.rfl)
  obtain ⟨F,f,v,q⟩ := Images.count_choice m.1 (dc_zfc m) s l (by
    intro i r
    obtain ⟨Y,y,o⟩ := get_row w n u r
    exact ⟨Y,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,y⟩,o⟩⟩)
  refine ⟨F,word.mpr ⟨f,v⟩,?_⟩
  intro i r
  have at_row (Y) (y : Y ∈ A) (o : pair i Y ∈ F) :=
    get_bit b g d r (m.1.trans _ s y) (pair_filterPairs.mp (q o)).2
  constructor
  · intro a
    obtain ⟨Y,z,_⟩ := v.2 i r
    have y := (pair_mem_prod.mp (v.1 z)).2
    exact ⟨Y,y,z,(at_row Y y z).mpr a⟩
  exact fun ⟨Y,y,z,q⟩ => (at_row Y y z).mp q

theorem count_names (m : ModelsZFC M) (w : Control M P R δ) (n : Next M Ω₀ δ)
    (g : Generic M P R G) : Lists V₁ (wordNames M P) (space V₁ w₀) := by
  have b := w.base
  have z := b.zf g
  have p := b.order.conditions
  let A := sequences M (insert P P)
  have s : A ∈ M := sequences_in m.1 (m.1.adjoin p p)
  let U := filterPairs (prod (wordNames M P) (space V₁ w₀)) (recorded w₀ G A)
  have l : U ∈ V₁ := by
    let j := fun i : Fin 3 => some (some (some i))
    have e : Expressible (fun _ (v : Forcing.Three (Fin 3) → Z) =>
        recorded (v (j 0)) (v (j 1)) (v (j 2)) (v (some none)) (v none)) := by
      unfold recorded found; firstOrder
    have env : InModel V₁ ![w₀,G,A] := by
      intro i; fin_cases i; exact z.omega_mem; exact b.generic_mem g; exact b.ground g s
    exact Long.filter_in z (z.product (b.ground g (sequences_in m.1 s)) (z.power _ z.omega_mem))
      e env (fun _ _ _ => Iff.rfl)
  refine ⟨U,l,?_,?_⟩
  · intro F x y r h
    obtain ⟨a,d⟩ := pair_filterPairs.mp r
    obtain ⟨t,o⟩ := pair_filterPairs.mp h
    ext i
    by_cases u : i ∈ w₀
    · exact (d _ u).trans (o _ u).symm
    exact ⟨fun p => (u ((in_space.mp (pair_mem_prod.mp a).2).1 p)).elim,
      fun p => (u ((in_space.mp (pair_mem_prod.mp t).2).1 p)).elim⟩
  intro X a
  obtain ⟨F,f,r⟩ := record m w n g a
  exact ⟨F,f,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨f,a⟩,r⟩⟩

end Bits
end
end V3Main
