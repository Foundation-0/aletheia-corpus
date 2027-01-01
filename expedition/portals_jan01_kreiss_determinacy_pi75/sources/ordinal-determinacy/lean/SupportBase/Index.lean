import SupportBase.Completeness
import Coding.Inner

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}

theorem write {F : Operation} (m : ModelsZF D) (e : OrdinalDefinition.Code F)
    (p : Named D R a) (q : Named D R b) (r : Named D R c) (s : Named D R d)
    (hx : x ∈ D) (t : ∀ y ∈ D, y ∈ x ↔ F D a b c d y) : Named D R x := by
  apply Names.apply_four (F := fun M i j k l r => ∀ z ∈ M, z ∈ r ↔ F M i j k l z)
    m _ p q r s hx
  · intro y hy
    constructor
    · intro u
      ext z
      exact ⟨fun v => (t _ (m.trans _ hy v)).mpr ((u _ (m.trans _ hy v)).mp v),
        fun v => (u _ (m.trans _ hx v)).mpr ((t _ (m.trans _ hx v)).mp v)⟩
    · rintro rfl
      exact t
  intro ι i j k l r
  apply Expressible.univ
  apply Expressible.iff (Expressible.member _ _)
  apply e

theorem separate {F : Operation} (m : ModelsZF D) (e : OrdinalDefinition.Code F)
    (p : Named D R a) (q : Named D R b) (r : Named D R c) (s : Named D R d)
    (v : X ∈ D) (k : ∀ y ∈ D, F D a b c d y → y ∈ X) :
    ∃ Y, Named D R Y ∧ ∀ y ∈ D, y ∈ Y ↔ F D a b c d y := by
  have h : X.sep (F D a b c d) ∈ D :=
    (e (ι := Option (Fin 4)) (some 0) (some 1) (some 2) (some 3) none).sep m v ![a,b,c,d]
      (by intro i; fin_cases i; exact p.1; exact q.1; exact r.1; exact s.1)
  have f (y : Z) (hy : y ∈ D) : y ∈ X.sep (F D a b c d) ↔ F D a b c d y :=
    mem_sep.trans ⟨And.right,fun l => ⟨k _ hy l,l⟩⟩
  exact ⟨_,Names.write m e p q r s h f,f⟩

def access : Forcing.Binary (Fin 2) := fun M v x e =>
  RelL M (v 0) (v 1) e ∧ Eval M e x

theorem access_code : Forcing.Definable access :=
  fun f x y => Expressible.conj (rel_code (f 0) (f 1) y) (eval_code y x)

theorem Base.index (z : Base D H) (a : A ∈ H) (h : H = sectionL D ∅ A)
    (inside : H = sectionL H ∅ A) (bound : X ∈ D) (cover : ∀ y ∈ X, Local D H y) :
    ∃ I ∈ H, I.IsOrdinal ∧ ∃ G ∈ H, UniqueValues G ∧
      ∀ x ∈ X, ∃ i ∈ I, ∃ e ∈ D, pair i e ∈ G ∧ Eval D e x := by
  have m := z.m
  have k (e : Z) : e ∈ H ↔ RelL D ∅ A e := by
    rw [rel_iff m m.empty (z.sub a)]
    exact h ▸ mem_section m m.empty (z.sub a)
  obtain ⟨B,hb,f⟩ := Forcing.collection m bound access_code (v := ![∅,A])
    (by intro i; fin_cases i; exact m.empty; exact z.sub a)
  have bo := z.ord _ (m.rankOrdinal hb) (isOrdinal_toZFSet _)
  obtain ⟨I,i,o,T,t,d⟩ := enumerate z.h z.h.empty a (fun _ l => (notMem_empty _ l).elim)
    (fixed := true) (.inl ⟨rfl,rfl⟩) inside (z.h.rank_mem bo)
  let g := fun u => ev (ev T u) ∅
  have fn : Fn H g := by have m := z.h; have w := m.empty; unfold g; model
  refine ⟨_,i,o,_,graph_mem z.h i fn,?_,?_⟩
  · intro j x y hx hy
    exact (pair_graphOn.mp hx).2.trans (pair_graphOn.mp hy).2.symm
  intro x hx
  obtain ⟨e,p,q⟩ := z.complete (cover _ hx)
  obtain ⟨w,v,l,u⟩ := f x hx ⟨_,z.sub p,(k _).mp p,q⟩
  obtain ⟨j,jv,y,_,r,b⟩ := d w (rankIn_iff.mpr ⟨(k _).mpr l,rank_lt_of_mem v⟩)
  obtain rfl := r rfl
  exact ⟨_,jv,_,m.trans _ hb v,pair_graphOn.mpr ⟨jv,b.symm⟩,u⟩

end Names
end
end VerificationMaster.Support
