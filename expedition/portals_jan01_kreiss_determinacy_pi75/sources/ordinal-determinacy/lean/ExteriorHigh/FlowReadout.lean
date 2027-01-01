import ExteriorHigh.FlowProject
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


def Matches (X K n p q : Z) :=
  ∀ i ∈ n, ∃ x ∈ X, pair i x ∈ p ∧ ∃ v ∈ K, ∃ w ∈ K, Entry K q i v w x

def slice (X K B n p : Z) := B.sep fun q => IsFunc n K q ∧ Matches X K n p q

theorem slice_mem (m : ModelsZF M) (x : X ∈ M) (k : K ∈ M) (b : B ∈ M) (i : I ∈ M)
    (f : F ∈ M) : slice X K B I F ∈ M := by
  have t : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      IsFunc (v (some 0)) (v (some 1)) (v none) ∧
      Matches (v (some 2)) (v (some 1)) (v (some 0)) (v (some 3)) (v none)) := by
    unfold Matches Entry Auxiliary.Record
    firstOrder
  exact t.sep m b ![I,K,X,F] (by intro j; fin_cases j;exact i;exact k;exact x;exact f)

theorem slice_code : Expressible (fun _ (v : Fin 6 → Z) =>
    ∀ q ∈ v 0, IsFunc (v 1) (v 2) q → Matches (v 3) (v 2) (v 1) (v 4) q → q ∈ v 5) := by
  unfold Matches Entry Auxiliary.Record
  firstOrder

namespace Walk
variable {s : Frame} (r : Walk M P X s)

theorem visible (l : List (Letter X)) :
    r.push l X = X ∧ ∀ y ∈ X, r.push l y = y := by
  induction l using List.reverseRecOn with
  | nil => rw [empty];exact ⟨rfl,fun _ _ => rfl⟩
  | append_singleton l x ih =>
    have p := r.pre l x
    rw [append]
    exact ⟨(congrArg (r.t l x).j ih.1).trans p.fixed,fun y hy =>
      (congrArg (r.t l x).j (ih.2 y hy)).trans
        (p.action.move.step.fixes _ (p.chosen.dom.trans _ p.chosen.letter hy))⟩

theorem old (l : List (Letter X)) (i : ℕ) (hi : i < l.length) :
    ((r.c l).past i).x = l[i].val := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l y ih =>
    obtain ⟨q,b,_,e⟩ := r.next l y
    rw [e]
    rcases (show i ≤ l.length by simp at hi;omega).eq_or_lt with eq|lt
    · subst i
      rw [List.getElem_append_right le_rfl]
      conv_lhs => rw [← r.length l, State.last]
      simp [Round.past]
    rw [State.old _ _ _ _ (by rw [r.length];exact lt),List.getElem_append_left lt]
    exact ih lt

theorem matches_seed (l : List (Letter X)) :
    Matches (r.push l X) (r.push l s.d.K) (r.push l (natZ l.length))
      (r.push l (posZ l)) (r.seed l) := by
  have m := r.initial.model
  have j := r.elem l
  have q := r.model l
  have k := (r.on l).cut
  rw [Copy.number j m q.trans,(r.visible l).1,← (r.params l).1]
  intro i hi
  obtain ⟨i,h,rfl⟩ := natZ_cases hi
  have p := j.entry m.trans q.trans (posZ_internal m r.initial.visible l) (posZ_at l i h)
  rw [Copy.number j m q.trans,(r.visible l).2 _ l[i].property] at p
  have a := ((r.sound l).valid i (by rw [r.length];exact h)).entry
  have z := (pair_mem_prod.mp ((r.on l).len.1 a)).2
  have u := snd_in k.trans z
  refine ⟨_,l[i].property,p,_,fst_in k.trans z,_,fst_in k.trans u,_,z,a,_,u,?_,rfl⟩
  rw [← r.old l i h]

theorem slice_large (e : Envelope M X A s G) (l : List (Letter X)) :
    slice X s.d.K s.B (natZ l.length) (posZ l) ∈ r.label l := by
  have m := r.base.outer.1
  have q := r.initial.model
  have sub : s.d.Q ⊆ M := fun _ h => m.trans _ e.outer h
  have x := r.initial.visible
  have k := r.initial.ready.board.top
  have b := r.initial.board
  have p := posZ_internal q x l
  have i := natZ_mem q l.length
  have z := slice_mem q x k b i p
  have j := r.elem l
  have w := r.model l
  have a := slice_code.transfer j q.trans w.trans
    ![s.B,natZ l.length,s.d.K,X,posZ l,slice X s.d.K s.B (natZ l.length) (posZ l)] (by
      intro i; fin_cases i; exact b; exact natZ_mem q _; exact k; exact x; exact p; exact z)
  have t := r.typed l
  rw [← Copy.number j q w.trans] at t
  exact r.label_iff.mpr ⟨sub z,fun _ h => (tuple_iff m (sub k)).mpr (mem_sep.mp h).2.1,
    a.mp (by intro y u f g; change y ∈ slice X s.d.K s.B (natZ l.length) (posZ l); exact mem_sep.mpr ⟨u,f,g⟩) _ (r.good l) t (r.matches_seed l)⟩
end Walk

end
end UniversalDet.ExteriorHigh.Flow
