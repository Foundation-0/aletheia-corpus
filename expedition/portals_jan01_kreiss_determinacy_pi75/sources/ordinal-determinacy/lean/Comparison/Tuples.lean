import Comparison.Run

/-! The expanding-tuples game. Moves are nonempty graphs of a uniform
finite arity. The arity is recovered uniquely from any entry. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Tuples
variable {R S P n k j x y : Z}

structure Arena (D I Y U : Z) : Prop where
  zf : ModelsZF D
  dc : DC D
  index : I ∈ D
  domain : Y ∈ D
  letters : Y.Nonempty
  measure : IsMeasure D I U

def Arity (I Y P n R : Z) :=
  ∀ z ∈ R, ∃ i ∈ I, ∃ t ∈ P, z = pair i t ∧ IsFunc n Y t
def Projects (I P R A : Z) :=
  ∀ i ∈ I, i ∈ A ↔ ∃ t ∈ P, pair i t ∈ R
def projection (I P R : Z) := I.sep fun i => ∃ t ∈ P, pair i t ∈ R

def moves (D I Y U : Z) :=
  (powers D (prod I (Positions D Y))).sep fun R =>
    (∃ n ∈ omegaZ, Arity I Y (Positions D Y) n R) ∧ (∃ A ∈ U, Projects I (Positions D Y) R A)

variable (c : Arena D I Y U)
include c

theorem moves_mem : moves D I Y U ∈ D := by
  have p : Expressible (fun _ (v : Option (Fin 5) → Z) =>
    (∃ n ∈ v (some 0), Arity (v (some 1)) (v (some 2)) (v (some 3)) n (v none)) ∧
    (∃ A ∈ v (some 4), Projects (v (some 1)) (v (some 3)) (v none) A)) := by
    unfold Arity Projects; firstOrder
  have h := positions_in c.zf c.domain
  exact p.sep c.zf (c.zf.power _ (c.zf.product c.index h))
    ![omegaZ,I,Y,Positions D Y,U] (by
      intro i; fin_cases i; exact c.zf.omega_mem; exact c.index; exact c.domain; exact h
      exact c.measure.internal)

theorem projects_iff (a : A ∈ U) :
    Projects I P R A ↔ A = projection I P R := by
  constructor
  · intro h
    ext x
    rw [projection,mem_sep]
    exact ⟨fun e => ⟨(c.measure.parts a).2 e,(h x ((c.measure.parts a).2 e)).mp e⟩,
      fun e => (h x e.1).mpr e.2⟩
  · rintro rfl i hi
    exact mem_sep.trans (and_iff_right hi)

theorem mass (r : R ∈ moves D I Y U) : projection I (Positions D Y) R ∈ U := by
  obtain ⟨A,h,e⟩ := (mem_sep.mp r).2.2
  exact (projects_iff c h).mp e ▸ h

omit c in
theorem arity (r : R ∈ moves D I Y U) :
    ∃ n ∈ omegaZ, Arity I Y (Positions D Y) n R := (mem_sep.mp r).2.1

omit c in
theorem data (r : R ∈ moves D I Y U) : R ∈ D ∧ R ⊆ prod I (Positions D Y) :=
  mem_powers.mp (mem_sep.mp r).1

omit c in
theorem Arity.fn (h : Arity I Y P n R) (e : pair i t ∈ R) : IsFunc n Y t := by
  obtain ⟨_,_,_,_,p,a⟩ := h _ e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp p
  exact a

theorem entries (r : R ∈ moves D I Y U) :
    ∃ i ∈ I, ∃ t ∈ Positions D Y, pair i t ∈ R := by
  obtain ⟨i,h⟩ := c.measure.nonempty (mass c r)
  exact ⟨i,mem_sep.mp h⟩

theorem arity_unique (r : R ∈ moves D I Y U) (h : Arity I Y P n R) (v : Arity I Y P k R) :
    n = k := by
  obtain ⟨_,_,_,_,e⟩ := entries c r
  exact Iteration.equal_length (h.fn e) (v.fn e)

theorem project_mem (hr : R ∈ D) : projection I (Positions D Y) R ∈ D := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ t ∈ v (some 0), pair (v none) t ∈ v (some 1)) := by firstOrder
  exact h.sep c.zf c.index ![Positions D Y,R]
    (by intro i; fin_cases i; exact positions_in c.zf c.domain; exact hr)

theorem form (hr : R ∈ D) (hn : n ∈ omegaZ) (length : Arity I Y (Positions D Y) n R)
    (ha : A ∈ U) (hit : ∀ i ∈ A, ∃ t ∈ Positions D Y, pair i t ∈ R) :
    R ∈ moves D I Y U := by
  have sub : R ⊆ prod I (Positions D Y) := by
    intro z e
    obtain ⟨_,a,_,b,rfl,_⟩ := length _ e
    exact pair_mem_prod.mpr ⟨a,b⟩
  have pr := c.measure.upward A ha _ (mem_powers.mpr ⟨project_mem c hr,sep_subset⟩)
    (fun i hi => mem_sep.mpr ⟨(c.measure.parts ha).2 hi,hit i hi⟩)
  exact mem_sep.mpr ⟨mem_powers.mpr ⟨hr,sub⟩,⟨_,hn,length⟩,_,pr,(projects_iff c pr).mpr rfl⟩

theorem shrink (r : R ∈ moves D I Y U) (hs : S ∈ D) (sub : S ⊆ R)
    (keep : ∀ i ∈ projection I (Positions D Y) R, ∃ t ∈ Positions D Y, pair i t ∈ S) :
    S ∈ moves D I Y U := by
  obtain ⟨_,hn,a⟩ := arity r
  exact form c hs hn (fun z k => a z (sub k)) (mass c r) keep

def start (I : Z) := prod I {∅}

theorem opening : start I ∈ moves D I Y U := by
  have eq : posZ ([] : List (Letter Y)) = ∅ := by ext z; simp [posZ_mem_iff]
  have h : (∅ : Z) ∈ Positions D Y := eq ▸ position c.zf c.domain []
  apply form c (c.zf.product c.index (c.zf.sing c.zf.empty)) (natZ_in_omega 0) _ c.measure.unit
  · exact fun _ a => ⟨_,h,pair_mem_prod.mpr ⟨a,mem_singleton.mpr rfl⟩⟩
  intro z hz
  obtain ⟨i,hi,t,k,rfl⟩ := mem_prod.mp hz
  obtain rfl := mem_singleton.mp k
  exact ⟨_,hi,_,h,rfl,eq ▸ posZ_isFunc ([] : List (Letter Y))⟩

theorem common (x : Play (Letter (moves D I Y U))) (hx : playZ x ∈ D) :
    ∃ i ∈ I, ∀ n, ∃ t ∈ Positions D Y, pair i t ∈ (x n).val := by
  let p := fun n => projection I (Positions D Y) (x n).val
  let T := fun (_ : Z) (v : Fin 4 → Z) n A =>
    ∃ R ∈ v 0, pair n R ∈ v 1 ∧ Projects (v 2) (v 3) R A
  have code : Definable T := by intro β g a b; unfold T Projects; firstOrder
  let v := ![moves D I Y U,playZ x,I,Positions D Y]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact moves_mem c
    exact hx
    exact c.index
    exact positions_in c.zf c.domain
  have eq : seqZ p = filterPairs (prod omegaZ U) (T D v) := by
    ext z
    constructor
    · intro k
      obtain ⟨i,rfl⟩ := mem_range.mp k
      have a := mass c (x i).property
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,a⟩,
        _,(x i).property,(seqZ_apply _ _ _).mpr rfl,(projects_iff c a).mpr rfl⟩
    · intro h
      unfold filterPairs at h
      obtain ⟨u,n,A,rfl,R,_,k,t⟩ := mem_sep.mp h
      obtain ⟨i,rfl⟩ := omegaZ_cases (pair_mem_prod.mp u).1
      obtain rfl := (seqZ_apply _ _ _).mp k
      exact (seqZ_apply _ _ _).mpr ((projects_iff c (pair_mem_prod.mp u).2).mp t).symm
  have hp : seqZ p ∈ D := eq.symm ▸ internal_pairs c.zf
    (c.zf.product c.zf.omega_mem c.measure.internal) (@code) hv
  obtain ⟨i,h⟩ := c.measure.nonempty (c.measure.complete p hp (fun n => mass c (x n).property))
  exact ⟨_,(mem_sep.mp h).1,fun n => (mem_sep.mp ((mem_sep.mp h).2 n)).2⟩

end Tuples

end
end UniversalDet.TA
