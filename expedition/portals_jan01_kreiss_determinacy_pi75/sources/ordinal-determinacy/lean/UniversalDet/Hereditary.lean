import UniversalDet.IterationCheck
import UniversalDet.IterationRank
import UniversalDet.TransitiveBound

/-!
# First-order definitions by local computations on sets

A computation needs only the graph on lower ranks, and need only certify
the entries it actually uses. This works both for checked names and for
the action of an order automorphism on all raw names.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration

abbrev Rule := Z → Z → Z → Z → Z → Prop
def Trace (T : Rule) (M p x y : Z) :=
  ∃ f ∈ M, T M p f x y ∧ ∀ a ∈ M, ∀ b ∈ M, pair a b ∈ f → T M p f a b

def LocalRule (T : Rule) :=
  ∀ {α : Type} (p f x y : α),
    Expressible (fun W v => T W (v p) (v f) (v x) (v y))

theorem trace_code {T : Rule} (c : LocalRule T) {α : Type} (p x y : α) :
    Expressible (fun W v => Trace T W (v p) (v x) (v y)) := by
  unfold Trace
  apply Expressible.bound
  apply Expressible.conj
  · apply c
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl
  · apply Expressible.link
  · apply c

structure Recursive (T : Rule) (M p : Z) (F : Z → Z) : Prop where
  model : ModelsZF M
  parameter : p ∈ M
  expr : LocalRule T
  unique : ∀ x ∈ M, ∀ f ∈ M,
    (∀ a ∈ M, a.rank < x.rank → ∀ b ∈ M, pair a b ∈ f → b = F a) →
      ∀ y ∈ M, T M p f x y → y = F x
  build : ∀ x ∈ M, ∀ f ∈ M,
    (∀ a ∈ M, a.rank < x.rank → F a ∈ M ∧ ∀ b ∈ M, (pair a b ∈ f ↔ b = F a)) →
    F x ∈ M ∧ T M p f x (F x)

namespace Recursive
variable {M p x y : Z} {T : Rule} {F : Z → Z} (r : Recursive T M p F)
include r

theorem correct (hx : x ∈ M) (hy : y ∈ M) (t : Trace T M p x y) : y = F x := by
  obtain ⟨f,hf,v,h⟩ := t
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) generalizing y with
  | h x ih =>
    exact r.unique _ hx _ hf
      (fun a ha l b hb w => ih a l ha hb (h a ha b hb w)) _ hy v

theorem graph {L : Z} (hl : L ∈ M) (built : ∀ z ∈ L, F z ∈ M ∧ Trace T M p z (F z)) :
    graphOn L F ∈ M := by
  have h : Expressible (fun W (v : Option (Option (Fin 1)) → Z) =>
      ∃ y ∈ W, Trace T W (v (some (some 0))) (v (some none)) y ∧
        v none = pair (v (some none)) y) := by
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code r.expr
    · apply Expressible.ordered
  apply image_in r.model hl (fun _ => p) (fun _ => r.parameter) h (fun z => pair z (F z))
    (fun z hz => r.model.ordered (r.model.trans _ hl hz) (built _ hz).1)
  intro z hz w _
  constructor
  · rintro ⟨y,hy,ht,e⟩
    exact (congrArg (pair z) (r.correct (r.model.trans _ hl hz) hy ht).symm).trans e.symm
  · intro eq
    exact ⟨_,(built _ hz).1,(built _ hz).2,eq.symm⟩

theorem total (hx : x ∈ M) : F x ∈ M ∧ Trace T M p x (F x) := by
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    let L := rankIn M x.rank
    have hL := r.model.rank_mem (r.model.rankOrdinal hx)
    have g := r.graph hL fun z hz => ih z (rankIn_iff.mp hz).2 (rankIn_iff.mp hz).1
    have good (a : Z) (ha : a ∈ M) (lt : a.rank < x.rank) :
        F a ∈ M ∧ ∀ b ∈ M, (pair a b ∈ graphOn L F ↔ b = F a) := by
      refine ⟨(ih a lt ha).1,fun b _ => ?_⟩
      rw [pair_graphOn,and_iff_right (show a ∈ L from rankIn_iff.mpr ⟨ha,lt⟩)]
    obtain ⟨h,k⟩ := r.build x hx _ g good
    refine ⟨h,_,g,k,?_⟩
    intro a ha b _ e
    obtain ⟨l,rfl⟩ := pair_graphOn.mp e
    exact (r.build a ha _ g (fun z hz lt => good z hz (lt.trans (rankIn_iff.mp l).2))).2

theorem iff (hx : x ∈ M) (hy : y ∈ M) : Trace T M p x y ↔ y = F x :=
  ⟨r.correct hx hy,fun e => e.symm ▸ (r.total hx).2⟩
end Recursive
end
end UniversalDet.Forcing
