import SmallRange.Fixed

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Construct

def L (M A : Z) := sectionL M ∅ A

theorem L.model (m : ModelsZF M) (a : A ∈ M) : ModelsZF (L M A) :=
  Construct.model m m.empty a isTransitive_empty

theorem L.all (m : ModelsZF M) (a : A ∈ M) (b : x ∈ M) (o : x.IsOrdinal) :
    x ∈ L M A := by
  have h := Construct.ordinal m m.empty a isTransitive_empty (m.rankOrdinal b)
  rwa [o.toZFSet_rank_eq] at h

theorem L.param (m : ModelsZF M) (a : A ∈ M) (k : K ∈ M) (o : K.IsOrdinal) (s : A ⊆ K) :
    A ∈ L M A := by
  have e : K ∩ A = A := ZFSet.ext fun _ => mem_inter.trans ⟨And.right,fun x => ⟨s x,x⟩⟩
  have h := amenable m m.empty a isTransitive_empty (L.all m a k o)
  rw [e] at h
  exact h

theorem L.equal (m : ModelsZF M) (n : ModelsZF N) (a : A ∈ M) (b : A ∈ N)
    (e : ∀ α : Ord, α.toZFSet ∈ M ↔ α.toZFSet ∈ N) : L M A = L N A := by
  ext x
  rw [L,L,mem_section m m.empty a,mem_section n n.empty b]
  exact exists_congr fun α => and_congr (e _) Iff.rfl

theorem L.abs (m : ModelsZF M) (a : A ∈ M) (b : B ∈ L M A) :
    L (L M A) B = L M B :=
  L.equal (L.model m a) m b (Construct.subset _ _ _ b)
    (fun _ => ⟨fun t => Construct.subset _ _ _ t,
      fun t => L.all m a t (isOrdinal_toZFSet _)⟩)

def Built (M X A : Z) := ∀ x ∈ M, RelL M X A x

theorem built_iff : Built M ∅ A ↔ M = L M A := by
  constructor
  · intro h
    ext x
    exact ⟨fun t => mem_sep.mpr ⟨t,h _ t⟩,fun t => (mem_sep.mp t).1⟩
  intro h x i
  exact (mem_sep.mp (show x ∈ L M A from h ▸ i)).2

theorem built_code (x a : ι) : Expressible (fun M v => Built M (v x) (v a)) := by
  unfold Built
  apply Expressible.univ
  apply rel_code

namespace Frame
variable (w : Frame M I K U)
include w

theorem empty : w.up ∅ = ∅ := by
  ext x
  rw [w.member w.model.empty]
  refine ⟨?_,fun h => (notMem_empty _ h).elim⟩
  rintro ⟨F,f,_⟩
  obtain ⟨_,h⟩ := w.law.domain
  exact (notMem_empty _ (row_at f h)).elim

theorem built (a : A ∈ M) (h : M = L M A) :
    w.target = L w.target (w.up A) := by
  have k : Built w.target (w.up ∅) (w.up A) :=
    ((built_code (0 : Fin 2) 1).transfer w.elem w.model.trans w.trans ![∅,A]
      (by intro j; fin_cases j; exact w.model.empty; exact a)).mp (built_iff.mpr h)
  rw [w.empty] at k
  exact built_iff.mp k

theorem shared (a : A ∈ M) (h : M = L M A) (b : w.up A ∈ w.full.target) :
    w.target = L w.full.target (w.up A) := by
  have m := w.elem.maps a
  exact (w.built a h).trans (L.equal w.world.1 w.full.world.1 m b (fun α =>
    (w.height (isOrdinal_toZFSet α)).trans (w.full.height (isOrdinal_toZFSet α)).symm))
end Frame

end
end VerificationMaster.SmallRange
