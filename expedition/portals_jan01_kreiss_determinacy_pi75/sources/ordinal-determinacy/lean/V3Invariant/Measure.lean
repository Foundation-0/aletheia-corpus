import V3Invariant.Query
import Expanded.Named.Normalization
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA

def PushClause (D K X : Z) :=
  ∃ w ∈ D, Seed.Omega w ∧ ∃ S ∈ D, TA.Large D w K S ∧
    (∀ a ∈ S, TA.SmallSet D w K a) ∧
    (∀ a ∈ S, ∃ y ∈ X, (∀ z ∈ y, ∃ x ∈ a, x ∈ K ∧ z ∈ x) ∧
      ∀ x ∈ a, x ∈ K → ∀ z ∈ x, z ∈ y)

theorem push_clause_code (K X : ι) :
    Expressible (fun M v=> PushClause M (v K) (v X)) := by
  unfold PushClause TA.SmallSet
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (TA.large_code _ _ _)
  firstOrder

theorem push_clause (m : ModelsZF D) :
    PushClause D K X ↔ AE (quasi D K) (fun i => height K i ∈ X) := by
  constructor
  · rintro ⟨_,_,e,S,h,u,y,t⟩
    obtain rfl := Seed.omega_iff.mp e
    refine ⟨S,mem_sep.mpr ⟨mem_powers.mpr ⟨h,
      fun _ a=>small_iff.mpr ⟨m.trans _ h a,y _ a⟩⟩,u⟩,?_⟩
    intro i p
    obtain ⟨z,b,g,l⟩ := t i p
    have q : z = height K i := by
      ext w
      rw [height,mem_sUnion]
      constructor
      · intro a
        obtain ⟨x,r,f,c⟩ := g _ a
        exact ⟨_,mem_inter.mpr ⟨r,f⟩,c⟩
      rintro ⟨x,r,c⟩
      exact l _ (mem_inter.mp r).1 (mem_inter.mp r).2 _ c
    rwa [← q]
  rintro ⟨S,a,b⟩
  obtain ⟨t,u⟩ := mem_sep.mp a
  obtain ⟨h,l⟩ := mem_powers.mp t
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,h,u,
    fun _ i=>(small_iff.mp (l i)).2,fun _ i=>⟨_,b _ i,?_,?_⟩⟩
  · intro z c
    obtain ⟨x,r,q⟩ := mem_sUnion.mp c
    exact ⟨_,(mem_inter.mp r).1,(mem_inter.mp r).2,q⟩
  exact fun _ r q _ s=>mem_sUnion.mpr ⟨_,mem_inter.mpr ⟨r,q⟩,s⟩

def Restrict (D H K : Z) :=
  (powers H K).sep (PushClause D K)

theorem restrict_in (d : ModelsZF D) (a : A ∈ D) (k : K ∈ Fixed D A) :
    Restrict D (Fixed D A) K ∈ Fixed D A := by
  let Y := powers (Fixed D A) K
  have t : Y ∈ Fixed D A := (V3Reflection.fixedZFC d a).1.power _ k
  have v : InModel (Fixed D A) (![K,Y] : Fin 2 → Z) := by intro i; fin_cases i; exact k; exact t
  have c : Expressible (fun M (z : Option (Fin 2) → Z) =>
      z none ∈ z (some 1) ∧ PushClause M (z (some 0)) (z none)) :=
    Expressible.conj (by firstOrder) (push_clause_code _ _)
  have h : Restrict D (Fixed D A) K ∈ D :=
    (push_clause_code (some (0 : Fin 1)) none).sep d (Parameters.sub t)
      (fun _=>K) (fun _=>Parameters.sub k)
  have p : Def D (Long.Params {A}) (Restrict D (Fixed D A) K) :=
    Def.by_members d h c _ (fun i=>Parameters.definable d (v i)) (fun _ _=>mem_sep.symm)
  exact Parameters.introduce d (d.sing a) p
    (fun _ i=>(V3Reflection.fixedZFC d a).1.trans _ t (mem_sep.mp i).1)

theorem restrict_iff (d : ModelsZF D) (s : H ⊆ D) :
    X ∈ Restrict D H K ↔ X ∈ H ∧ X ∈ Boundary.push D K (quasi D K) (height K) := by
  rw [Restrict,mem_sep,mem_powers,push_clause d,Boundary.push,mem_sep,mem_powers]
  exact ⟨fun a=>⟨a.1.1,⟨s a.1.1,a.1.2⟩,a.2⟩,fun a=>⟨⟨a.1,a.2.1.2⟩,a.2.2⟩⟩

theorem trace (d : ModelsZF D) (m : ModelsZF H) (s : H ⊆ D)
    (k : K ∈ H) (l : OmegaOne D K) (u : IsMeasure D K U)
    (e : ∀ X, X ∈ V ↔ X ∈ H ∧ X ∈ U) (v : V ∈ H) :
    Cutoffs.FilterOn H K V ∧ CompleteBelow H K V := by
  have q : V ⊆ powers H K := fun _ h=>mem_powers.mpr ⟨((e _).mp h).1,
    (mem_powers.mp (u.onAlgebra ((e _).mp h).2)).2⟩
  refine ⟨⟨v,q,(e _).mpr ⟨k,u.unit⟩,fun h=>u.proper ((e _).mp h).2,?_,?_,?_⟩,?_⟩
  · intro X a Y b t
    obtain ⟨i,h⟩ := mem_powers.mp b
    exact (e _).mpr ⟨i,u.upward _ ((e _).mp a).2 _ (mem_powers.mpr ⟨s i,h⟩) t⟩
  · intro X a Y b
    obtain ⟨i,h⟩ := (e _).mp a
    obtain ⟨j,g⟩ := (e _).mp b
    exact (e _).mpr ⟨m.intersection i j,u.inter _ h _ g⟩
  · intro X a
    obtain ⟨i,h⟩ := mem_powers.mp a
    exact (u.decides _ (mem_powers.mpr ⟨s i,h⟩)).imp
      (fun z=>(e _).mpr ⟨i,z⟩) (fun z=>(e _).mpr ⟨m.difference k i,z⟩)
  intro I h F f t
  have i := m.trans _ k h
  have z := s i
  have r := s f
  let p := fun a x=> x ∈ ev F a
  have w : AE U (fun y=>∀ x ∈ I, p x y) :=
    AE.count d u (l.small _ h) (P:=p) (by unfold p; model)
      (fun _ b=>AE.of_mem ((e _).mp (value t b)).2)
  have a : K.sep (fun y=>∀ x ∈ I, p x y) ∈ H := Rel.sep m k (by unfold p; model)
  refine ⟨_,(e _).mpr ⟨a,w.closed d u (by unfold p; model)⟩,?_⟩
  intro x b Y j y g
  rw [← ev_eq (isFunc_unique t) j]
  exact (mem_sep.mp g).2 x b

theorem next_of_first (m : ModelsZF D) (l : OmegaOne D Λ) :
    Limit.Packing.Next D Ordinal.omega0 κ :=
  ⟨l.old,fun h=>l.large (TA.count_of_lists m l.old (fun _ a=>a) h),
    fun _ h=>TA.lists_of_count (l.small _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)) m⟩

theorem measurable (m : ModelsZF D) (dc : DC D) (w : Weak.Universal D)
    (a : A ∈ D) (l : OmegaOne D Λ) : Cutoffs.Measurable (Fixed D A) κ := by
  have z := V3Reflection.fixedZFC m a
  have k : Λ ∈ Fixed D A := Parameters.ord_mem m l.old l.ord
  have t := next_of_first m l
  have c := t.initial m m.omega_mem
  have q := quasi_ultra m dc w l.old
  have g := l.old
  have p := push_measure m q.measure l.old (f:=height Λ) (by unfold height; model)
    (AE.of_all q.measure (fun _ h=>l.height_map m dc h))
  have v := restrict_in m a k
  obtain ⟨b,r⟩ := trace m z.1 Parameters.sub k l p (fun _=>restrict_iff m Parameters.sub) v
  refine ⟨t.above m m.omega_mem,⟨k,?_⟩,_,b,?_,r⟩
  · rintro α j ⟨F,f,u⟩
    exact c.2 α j ⟨F,Parameters.sub f,u⟩
  intro x _ i
  have y := (restrict_iff m Parameters.sub).mp i
  have h := (mem_sep.mp y.2).2
  exact height_free m dc l (fun _ e=>e) q ⟨x,h.mono q.measure (fun _ _ e=>mem_singleton.mp e)⟩

end
end V3Invariant
