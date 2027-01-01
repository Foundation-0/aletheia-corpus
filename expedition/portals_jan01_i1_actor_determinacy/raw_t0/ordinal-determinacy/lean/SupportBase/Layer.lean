import SupportBase.Derived

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
theorem tuple_named (m : ModelsZF D) (z : Named D R ∅)
    (nats : ∀ j : ℕ, Named D R (natZ j))
    (v : Fin N → Z) (hv : InModel X v) (k : ∀ j, Named D R (v j)) :
    ∃ p ∈ D, Named D R p ∧ IsFunc (natZ N) X p ∧ Fits Fin.val v p := by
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
    have c := m.adjoin (m.ordered (natZ_mem m n) ((k (Fin.last n)).1)) hp
    refine ⟨_,c,inferOp m code_add (nats n) (k (Fin.last n)) a a c
      ⟨fun _ _ => mem_insert_iff,?_⟩,ne,?_⟩
    · intro y hy e
      ext b
      exact ⟨fun l => mem_insert_iff.mpr ((e _ (m.trans _ hy l)).mp l),
        fun l => (e _ (m.trans _ c l)).mpr (mem_insert_iff.mp l)⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (e j)

theorem next_named (m : ModelsZF D) (v : Named D R X) (z : Named D R F)
    (nats : ∀ j : ℕ, Named D R (natZ j))
    (all : ∀ x ∈ X, Named D R x) (hx : X ∈ D) (hf : F ∈ D)
    (a : x ∈ D) (l : Construct.Definable X F x) : Named D R x := by
  obtain ⟨sub,n,φ,w,hw,p⟩ := l
  obtain ⟨A,ha,u,b⟩ := build m hx hf φ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  have h := derived_named m v z nats ha u
  obtain ⟨q,hq,e,f,j⟩ := tuple_named m (by simpa [natZ] using nats 0) nats w hw
    (fun i => all _ (hw i))
  have d (y : Z) (k : y ∈ X) : y ∈ x ↔ Construct.Extract A q (natZ n) y :=
    (p _ k).trans (extract_iff m hx ha hq f j b y k).symm
  refine inferOp m Support.extract_code v h e (nats n) a ⟨⟨sub,d⟩,?_⟩
  rintro y _ ⟨s',c⟩
  ext i
  exact ⟨fun k => (d _ (s' k)).mpr ((c _ (s' k)).mp k),
    fun k => (c _ (sub k)).mpr ((d _ (sub k)).mp k)⟩

theorem on_layer (m : ModelsZF D) (h : Includes R) (v : Named D R X)
    (z : Named D R F) (a : α.toZFSet ∈ D) : Named D R (stage X F α) :=
  Names.apply_four (F := fun M x f i _ y => Layer M x f i y) m
    (fun i j k _ r => layer_code i j k r) v z (atom a (h _ (isOrdinal_toZFSet α))) v
    (stage_value m v.1 z.1 a).1 (fun _ k => layer_iff m v.1 z.1 a k)

theorem on_section (m : ModelsZF D) (h : Includes R) (v : Named D R X)
    (z : Named D R F) (init : ∀ y ∈ X, R y) (e : x ∈ sectionL D X F) : Named D R x := by
  obtain ⟨a,t,s⟩ := (mem_section m v.1 z.1).mp e
  clear e
  induction a using WellFoundedLT.induction generalizing x with
  | ind a ih =>
    have q := m.trans _ (stage_value m v.1 z.1 t).1 s
    rcases mem_stage.mp s with k|⟨b,l,k⟩
    · exact atom q (init _ k)
    have j := m.trans _ t (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    have p := on_layer m h v z j
    exact next_named m p z (number m h) (fun _ u => ih b l j u) p.1 z.1 q k

end Names
end
end VerificationMaster.Support
