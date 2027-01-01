import Foundations.HullTruth
import Foundations.Definable

/-! Build the parameter assignment in the sample and select from the
last column of a truth table. This gives Tarski–Vaught witnesses. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open OrdinalDefinition

def Add : Four (Fin 0) := fun M _ i x p q => addOp M i x p p q
def Read : Four (Fin 1) := fun _ v A p n x => x ∈ v 0 ∧ Construct.Extract A p n x

def Ready (M X H : Z) :=
  Tables M X (H ∩ space M X) ∧ Picks Add M (space M X) Fin.elim0 H ∧ Picks Read M (space M X) ![X] H

theorem ready (m : ModelsZFC M) (x : X ∈ M) :
    Require M (room (space M X)) (Ready M X) := by
  have a : Coded Add := fun _ i x p q => code_add i x p p q
  have b : Coded Read := by intro α v s p n x; unfold Read Construct.Extract; firstOrder
  exact (tables m x).and m ((ternary m (space_mem m.1 x) a (v' := Fin.elim0) (fun i => Fin.elim0 i)).and m
    (ternary m (space_mem m.1 x) b (v' := ![X]) (by intro n; fin_cases n; exact x)))

theorem number (w : omegaZ ⊆ H) (n : ℕ) : natZ n ∈ H ∩ space M X :=
  mem_inter.mpr ⟨w (natZ_in_omega _),mem_union.mpr (.inl (natZ_in_omega _))⟩

theorem assignment (m : ModelsZF M) (x : X ∈ M) (w : omegaZ ⊆ H)
    (h : Ready M X H) {n : ℕ} (v : Fin n → Z) (i : InModel (H ∩ X) v) :
    ∃ p ∈ H ∩ space M X, IsFunc (natZ n) X p ∧ Fits Fin.val v p := by
  induction n with
  | zero =>
    have e : (∅ : Z) ∈ H ∩ space M X := by simpa [natZ] using number (M := M) (X := X) w 0
    exact ⟨_,e,by simp [IsFunc,natZ],fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨p,t,u,k⟩ := ih (fun j => v j.castSucc) (fun j => i _)
    obtain ⟨s,b⟩ := mem_inter.mp (i (Fin.last n))
    have j := old m x (mem_inter.mp t).2
    have z := m.adjoin (m.ordered (natZ_mem m n) (m.trans _ x b)) j
    have f := OrdinalDefinition.extend u b
    obtain ⟨q,l,r⟩ := h.2.1 _ (number w n) _ (mem_inter.mpr ⟨s,letter b⟩) _ t
      ⟨_,pos z f,fun _ _ => mem_insert_iff⟩
    have a := old m x (mem_inter.mp l).2
    have eq : q = insert (pair (natZ n) (v (Fin.last n))) p := by
      ext y
      exact ⟨fun g => mem_insert_iff.mpr ((r _ (m.trans _ a g)).mp g),
        fun g => (r _ (m.trans _ z g)).mpr (mem_insert_iff.mp g)⟩
    subst q
    refine ⟨_,l,f,?_⟩
    intro j
    induction j using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (k j)

theorem witnesses (m : ModelsZF M) (x : X ∈ M) (w : omegaZ ⊆ H) (h : Ready M X H) :
    Comparison.Hull.Witnesses (H ∩ X) X (fun _ => False) := by
  rintro n φ v i ⟨y,b,e⟩
  obtain ⟨p,g,u,k⟩ := assignment m x w h v i
  obtain ⟨A,t,r⟩ := truth m x (fun _ j => old m x (mem_inter.mp j).2)
    (fun _ j => mem_inter.mpr ⟨w j,mem_union.mpr (.inl j)⟩) h.1 φ
    (fun a => Option.elim a n Fin.val) (n+1)
    (by rintro (_|a); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt a.isLt)
  have l := Construct.extract_iff m x (old m x (mem_inter.mp t).2)
    (old m x (mem_inter.mp g).2) u k r
  have eq : (fun _ : Z => False) = (· ∈ (∅ : Z)) := by funext z; simp
  rw [eq] at e ⊢
  obtain ⟨z,a,c,d⟩ := h.2.2 _ t _ g _ (number w n) ⟨_,letter b,b,(l _ b).mpr e⟩
  exact ⟨_,mem_inter.mpr ⟨(mem_inter.mp a).1,c⟩,(l _ c).mp d⟩

end
end UniversalDet.Foundations.Hull
