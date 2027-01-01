import SupportBase.TruthTables

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

open OrdinalDefinition
variable {Y J n i k M p : Z} {fixed : Bool} {r : Family D} {N : ℕ}

theorem tuple (m : ModelsZF D) (t : Area D J Y) (s : X ⊆ J)
    (o : Ops fixed r Y) (z : Seen fixed r Y ∅)
    (nats : ∀ j : ℕ, Seen fixed r Y (natZ j))
    (v : Fin N → Z) (hv : InModel X v) (k : ∀ j, Seen fixed r Y (v j)) :
    ∃ p ∈ D, Seen fixed r Y p ∧ IsFunc (natZ N) X p ∧ Fits Fin.val v p := by
  induction N with
  | zero =>
    refine ⟨_,m.empty,z,?_,fun i => i.elim0⟩
    rw [show natZ 0 = ∅ by simp [natZ]]
    exact ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩
  | succ n ih =>
    obtain ⟨p,hp,a,u,e⟩ := ih (v ∘ Fin.castSucc) (fun i => hv _) (fun i => k _)
    let x := v (Fin.last n)
    have h := hv (Fin.last n)
    have ne := OrdinalDefinition.extend u h
    have c := m.adjoin (m.ordered (natZ_mem m n) (m.trans _ t.internal (t.inputs (s h)))) hp
    refine ⟨_,c,get o.1 (nats n) (k (Fin.last n)) a a (t.map s c ne)
      ⟨fun _ _ => mem_insert_iff,?_⟩,ne,?_⟩
    · intro y hy e
      ext b
      exact ⟨fun l => mem_insert_iff.mpr ((e _ (m.trans _ hy l)).mp l),
        fun l => (e _ (m.trans _ c l)).mpr (mem_insert_iff.mp l)⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (e j)

theorem next_seen (m : ModelsZF D) (t : Area D J Y) (s : X ⊆ J)
    (o : Ops fixed r Y) (v : Seen fixed r Y X) (z : Seen fixed r Y F)
    (nats : ∀ j : ℕ, Seen fixed r Y (natZ j))
    (all : ∀ x ∈ X, Seen fixed r Y x) (hx : X ∈ D) (hf : F ∈ D)
    (a : x ∈ Y) (l : Construct.Definable X F x) : Seen fixed r Y x := by
  obtain ⟨sub,n,φ,w,hw,p⟩ := l
  obtain ⟨A,ha,u,b⟩ := build m hx hf φ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  have h := derived m t s o v z nats ha u
  obtain ⟨q,hq,e,f,j⟩ := tuple m t s o (by simpa [natZ] using nats 0) nats w hw
    (fun i => all _ (hw i))
  have d (y : Z) (k : y ∈ X) : y ∈ x ↔ Construct.Extract A q (natZ n) y :=
    (p _ k).trans (extract_iff m hx ha hq f j b y k).symm
  refine get o.2.2.2.2.2.2.2 v h e (nats n) a ⟨⟨sub,d⟩,?_⟩
  rintro y _ ⟨s',c⟩
  ext i
  exact ⟨fun k => (d _ (s' k)).mpr ((c _ (s' k)).mp k),
    fun k => (c _ (sub k)).mpr ((d _ (sub k)).mp k)⟩

end
end VerificationMaster.Support
