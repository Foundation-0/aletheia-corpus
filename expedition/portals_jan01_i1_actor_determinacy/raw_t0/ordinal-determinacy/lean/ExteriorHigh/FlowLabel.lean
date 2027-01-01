import ExteriorHigh.FlowTrace
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}


def Select : Forcing.Binary (Fin 7) := fun M v l u =>
  ∃ d ∈ M, pair l d ∈ v 0 ∧ ∃ n ∈ v 1, IsFunc n (v 2) l ∧
    ∀ b ∈ v 3, b ∈ u ↔ (∀ p ∈ b, IsFunc n (v 4) p) ∧ Accept M (v 1) (v 5) (v 6) d b

theorem select_code : Forcing.Definable Select := by
  intro β v i y
  unfold Select
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply accept_code

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable (e : Envelope M X A s G)

def label (l : List (Letter X)) :=
  (TA.powers M (tuples M s.d.K l.length)).sep fun b => r.seed l ∈ r.push l b

theorem label_iff {b : Z} {l : List (Letter X)} :
    b ∈ r.label l ↔ b ∈ M ∧ b ⊆ tuples M s.d.K l.length ∧ r.seed l ∈ r.push l b := by
  rw [label,mem_sep,TA.mem_powers,and_assoc]

theorem sub_pos (m : ModelsZF M) (i : K ∈ M) (n : ℕ) : tuples M K n ⊆ Positions M K :=
  fun p u => (positions_spec m i p).mpr ⟨_,natZ_in_omega n,(book_iff.mp u).2⟩

theorem internal_sub (l : List (Letter X)) :
    r.label l ⊆ TA.powers M (Positions M s.d.K) := by
  intro b i
  obtain ⟨y,k,_⟩ := r.label_iff.mp i
  have a := r.base.outer.1
  have x := a.trans _ (a.trans _ r.base.domain r.initial.ready.world.mem) r.initial.ready.board.top
  exact TA.mem_powers.mpr ⟨y,fun _ q => sub_pos a x _ (k q)⟩

include e r
theorem in_source {b : Z} (k : b ∈ M) (p : b ⊆ Positions M s.d.K) : b ∈ s.d.Q :=
  r.initial.model.trans _ e.inner (e.closed r.base.outer.1 k p)

theorem test (l : List (Letter X)) {b : Z} (h : b ∈ TA.powers M (Positions M s.d.K)) :
    b ∈ r.label l ↔ (∀ p ∈ b, IsFunc (natZ l.length) s.d.K p) ∧
      Accept M omegaZ (natZ 0) P (r.c l).pack b := by
  obtain ⟨u,p⟩ := TA.mem_powers.mp h
  rw [r.accept_iff l (r.in_source e u p),r.label_iff]
  exact ⟨fun z => ⟨fun _ i => (book_iff.mp (z.2.1 i)).2,z.2.2⟩,
    fun z => ⟨u,fun _ i => (tuple_iff r.base.outer.1 (e.mem r.base.outer.1)).mpr (z.1 _ i),z.2⟩⟩

theorem mem (l : List (Letter X)) : r.label l ∈ M := by
  have m := r.base.outer.1
  have x := e.mem m
  have p := m.power _ (positions_in m x)
  have t : Expressible (fun W (v : Option (Fin 6) → Z) =>
      (∀ y ∈ v none, IsFunc (v (some 0)) (v (some 1)) y) ∧
        Accept W (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5)) (v none)) := by
    apply Expressible.conj (by firstOrder)
    apply accept_code
  have q := t.sep m p ![natZ l.length,s.d.K,omegaZ,natZ 0,P,(r.c l).pack] (by
    intro i;fin_cases i
    exact natZ_mem m _;exact x;exact m.omega_mem;exact natZ_mem m _;exact r.base.domain;exact r.packed l)
  convert q using 1
  ext b
  rw [mem_sep]
  exact ⟨fun i => ⟨r.internal_sub l i,(r.test e l (r.internal_sub l i)).mp i⟩,fun h =>
    (r.test e l h.1).mpr h.2⟩

theorem internal : labels r.label ∈ M := by
  obtain ⟨S,sm,h⟩ := r.log
  let B := TA.powers M (Positions M s.d.K)
  let D := TA.powers M B
  let v := ![S,omegaZ,X,B,s.d.K,natZ 0,P]
  have m := r.base.outer.1
  have x := m.trans _ r.base.domain r.letter
  have b : B ∈ M := m.power _ (positions_in m (e.mem m))
  have eq : labels r.label = Tower.relation Select M v (Positions M X) D := by
    ext z
    constructor
    · intro j
      obtain ⟨l,rfl⟩ := mem_range.mp j
      exact relation_iff.mpr ⟨Companion.position m x l,TA.mem_powers.mpr ⟨r.mem e l,r.internal_sub l⟩,
        _,r.packed l,(h l _).mpr rfl,_,natZ_in_omega _,posZ_isFunc l,fun _ i => r.test e l i⟩
    intro j
    obtain ⟨p,_,u,_,rfl,d,_,w,i,hi,f,k⟩ := (mem_sep.mp j).2
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    obtain ⟨l,rfl,rfl⟩ := posZ_onto f
    have a := (h l _).mp w
    subst d
    have ub : u ⊆ B := (TA.mem_powers.mp (pair_mem_prod.mp (mem_sep.mp j).1).2).2
    have c : r.label l = u := by
      ext y
      exact ⟨fun t => (k _ (r.internal_sub l t)).mpr ((r.test e l (r.internal_sub l t)).mp t),
        fun t => (r.test e l (ub t)).mpr ((k _ (ub t)).mp t)⟩
    exact mem_range.mpr ⟨l,congrArg (pair _) c⟩
  rw [eq]
  exact relation_mem m select_code (by
    intro i; fin_cases i
    exact sm;exact m.omega_mem;exact x;exact b;exact e.mem m;exact natZ_mem m _;exact r.base.domain)
    (positions_in m x) (m.power _ b)
end Walk

end
end UniversalDet.ExteriorHigh.Flow
