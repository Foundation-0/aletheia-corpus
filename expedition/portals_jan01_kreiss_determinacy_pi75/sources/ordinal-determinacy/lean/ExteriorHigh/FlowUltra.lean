import ExteriorHigh.FlowMeet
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

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable (e : Envelope M X A s G)
include r e

theorem subset_in {l : List (Letter X)} (h : B ∈ M) (p : B ⊆ tuples M s.d.K l.length) :
    B ∈ s.d.Q := r.in_source e h
    (fun _ k => sub_pos r.base.outer.1 (e.mem r.base.outer.1) _ (p k))

theorem many (χ : Ord) (c : s.a = χ.toZFSet) (x : Letter X) (l : List (Letter X)) :
    TA.CompleteBelow M χ.toZFSet (r.label l) := by
  intro i hi f a h
  have y := (r.pre l x).chosen
  have z := y.dom.trans _ y.bound (by rw [(r.params l).2.1,c]; exact hi)
  have ik : i ∈ (r.c l).s.d.K := (r.on l).cut.trans _ y.low z
  have fi := r.fixes l (a := i) (by rw [c];exact hi)
  rw [(r.params l).1,← fi] at ik
  have i' : i ∈ s.a := c.symm ▸ hi
  have ki := (r.elem l).mem (r.initial.model.trans _ r.initial.rank i') r.initial.ready.board.top
  have g := e.deep.model.1.trans _ e.support (ki.mpr ik)
  have d := r.closes e g fi (fun j t => r.fixes l (by
    rw [c];exact (isOrdinal_toZFSet χ).isTransitive _ hi t)) a h
  refine ⟨_,d,?_⟩
  intro j i' b k p hp
  obtain ⟨_,_,y,z⟩ := (mem_sep.mp hp).2 j i'
  exact (isFunc_unique h y k) ▸ z

theorem measure (l : List (Letter X)) : TA.IsMeasure M (tuples M s.d.K l.length) (r.label l) := by
  have m := r.base.outer.1
  have q := r.initial.model
  have u := r.model l
  have k := r.tuples_in e l.length
  have z := r.unit e l
  have t := q.trans _ e.inner k
  have j := r.elem l
  refine ⟨⟨fun _ i => (mem_sep.mp i).1,z,?_,?_,?_,?_,?_⟩,r.mem e l⟩
  · intro a
    have o := Copy.number j q u.trans 0
    simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero] at o
    have b := (r.label_iff.mp a).2.2
    rw [o] at b
    exact notMem_empty _ b
  · intro a av b bv sub
    obtain ⟨y,p,h⟩ := r.label_iff.mp av
    obtain ⟨w,d⟩ := TA.mem_powers.mp bv
    have code : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
    exact r.label_iff.mpr ⟨w,d,(code.transfer j q.trans u.trans ![a,b] (by
      intro i;fin_cases i;exact r.subset_in e y p;exact r.subset_in e w d)).mp
      (fun _ t => sub t) _ h⟩
  · intro a av b bv
    obtain ⟨y,p,h⟩ := r.label_iff.mp av
    obtain ⟨w,d,f⟩ := r.label_iff.mp bv
    have c := m.intersection y w
    have sub : a ∩ b ⊆ tuples M s.d.K l.length := fun _ k => p (mem_inter.mp k).1
    have code : Expressible (fun _ (v : Fin 3 → Z) => ∀ x ∈ v 0, x ∈ v 1 → x ∈ v 2) :=
      by firstOrder
    exact r.label_iff.mpr ⟨c,sub,(code.transfer j q.trans u.trans ![a,b,a ∩ b] (by
      intro i;fin_cases i;exact r.subset_in e y p;exact r.subset_in e w d;exact r.subset_in e c sub)).mp
      (fun _ i k => mem_inter.mpr ⟨i,k⟩) _ h f⟩
  · intro a av
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨y,p⟩ := TA.mem_powers.mp av
    have c := m.difference (e.sub m k) y
    have sub : tuples M s.d.K l.length \ a ⊆ tuples M s.d.K l.length := fun _ i =>
      (mem_sdiff.mp i).1
    have code : Expressible (fun _ (v : Fin 3 → Z) => ∀ x ∈ v 0, x ∉ v 1 → x ∈ v 2) :=
      by firstOrder
    exact r.label_iff.mpr ⟨c,sub,(code.transfer j q.trans u.trans
      ![tuples M s.d.K l.length,a,tuples M s.d.K l.length \ a] (by
        intro i;fin_cases i;exact t;exact r.subset_in e y p;exact r.subset_in e c sub)).mp
        (fun _ i k => mem_sdiff.mpr ⟨i,k⟩) _ (r.label_iff.mp z).2.2
        (fun b => h (r.label_iff.mpr ⟨y,p,b⟩))⟩
  intro f a b
  let g : Play (Letter (r.label l)) := fun n => ⟨_,b n⟩
  have h := r.closes e e.deep.model.1.omega_mem (Copy.omega j q u.trans) (fun i hi => by
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact Copy.number j q u.trans n) a (play_isFunc g)
  have eq : meetOf M (tuples M s.d.K l.length) omegaZ (seqZ f) =
      Measure.meet (tuples M s.d.K l.length) f := by
    ext x
    rw [meetOf,mem_sep,Measure.meet,mem_sep]
    refine and_congr_right fun _ => ⟨fun c n => ?_,?_⟩
    · obtain ⟨y,_,e,w⟩ := c _ (natZ_in_omega n)
      rwa [(seqZ_apply f n _).mp e]
    intro c i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨_,(r.label_iff.mp (b n)).1,(seqZ_apply f n _).mpr rfl,c n⟩
  exact eq ▸ h
end Walk

end
end UniversalDet.ExteriorHigh.Flow
