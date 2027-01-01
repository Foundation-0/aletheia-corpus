import ExteriorHigh.FlowLabel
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

def Common (W I F x : Z) := ∀ i ∈ I, ∃ Y ∈ W, pair i Y ∈ F ∧ x ∈ Y
def meetOf (W B I F : Z) := B.sep (Common W I F)

theorem meet_mem (m : ModelsZF M) (b : B ∈ M) (i : I ∈ M) (f : F ∈ M) :
    meetOf M B I F ∈ M := by
  have p : Expressible (fun W (v : Option (Fin 2) → Z) =>
      Common W (v (some 0)) (v (some 1)) (v none)) := by unfold Common; firstOrder
  exact p.sep m b ![I,F] (by intro j; fin_cases j; exact i;exact f)

theorem transfer_meet (m : ModelsZF Q) (q : ModelsZF R)
    (e : Elementary (fun _ => False) Q R j) (s : Q ⊆ M)
    (b : B ∈ Q) (i : I ∈ Q) (f : F ∈ Q) (u : meetOf M B I F ∈ Q)
    (v : j I = I) (y : a ∈ j B) (h : Common R I (j F) a) :
    a ∈ j (meetOf M B I F) := by
  have t : Expressible (fun W (v : Fin 4 → Z) => ∀ z ∈ v 0,
      Common W (v 1) (v 2) z → z ∈ v 3) := by unfold Common; firstOrder
  have p := t.transfer e m.trans q.trans ![B,I,F,meetOf M B I F] (by
    intro r;fin_cases r; exact b;exact i;exact f;exact u)
  rw [← v] at h
  exact p.mp (fun z l c => mem_sep.mpr ⟨l,fun k w => by
    obtain ⟨b,e,d⟩ := c k w
    exact ⟨b,s e,d⟩⟩) a y h

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable (e : Envelope M X A s G)
include r e

theorem tuples_in (n : ℕ) : tuples M s.d.K n ∈ G := by
  have k : tuples M s.d.K n = tuples G s.d.K n := by
    ext p
    rw [tuple_iff r.base.outer.1 (e.mem r.base.outer.1),tuple_iff e.deep.model.1 e.support]
  rw [k]
  exact tuples_mem e.deep.model.1 e.support n

theorem unit (l : List (Letter X)) : tuples M s.d.K l.length ∈ r.label l := by
  have m := r.base.outer.1
  have q := r.initial.model
  have u := q.trans _ e.inner (r.tuples_in e l.length)
  refine r.label_iff.mpr ⟨tuples_mem m (e.mem m) _,fun _ i => i,?_⟩
  have t : Expressible (fun W (v : Fin 3 → Z) => ∀ p ∈ W, IsFunc (v 0) (v 1) p → p ∈ v 2) :=
    by firstOrder
  have a := r.model l
  have j := r.elem l
  have z := t.transfer j q.trans a.trans ![natZ l.length,s.d.K,tuples M s.d.K l.length] (by
    intro i;fin_cases i;exact natZ_mem q _; exact r.initial.ready.board.top;exact u)
  have b := r.typed l
  rw [← Copy.number j q a.trans] at b
  exact z.mp (fun _ _ k => (tuple_iff m (e.mem m)).mpr k) _ (r.position l) b

theorem closes {l : List (Letter X)} (ig : I ∈ G) (fi : r.push l I = I)
    (fix : ∀ i ∈ I, r.push l i = i) (f : F ∈ M) (funct : IsFunc I (r.label l) F) :
    meetOf M (tuples M s.d.K l.length) I F ∈ r.label l := by
  have m := r.base.outer.1
  have q := r.initial.model
  have g := e.deep.model.1
  have y := r.tuples_in e l.length
  have c := g.power _ y
  change ambient G (tuples M s.d.K l.length) ∈ G at c
  rw [e.deep.power m (m.trans _ e.outer e.inner) y] at c
  have fg := e.deep.rich.subsets _ (g.product ig c) _ f (by
    intro z k
    obtain ⟨a,b,p,h,rfl⟩ := mem_prod.mp (funct.1 k)
    exact pair_mem_prod.mpr ⟨b,(mem_sep.mp h).1⟩)
  have k := meet_mem m (e.sub m y) (e.sub m ig) f
  have j := r.elem l
  refine r.label_iff.mpr ⟨k,sep_subset,transfer_meet q (r.model l) j
    (fun _ t => m.trans _ e.outer t) (q.trans _ e.inner y) (q.trans _ e.inner ig)
    (q.trans _ e.inner fg) (q.trans _ e.inner (e.deep.rich.subsets _ y _ k sep_subset))
    fi (r.label_iff.mp (r.unit e l)).2.2 ?_⟩
  intro i a
  obtain ⟨u,h,_⟩ := funct.2 _ a
  have b := j.entry q.trans (r.model l).trans (q.trans _ e.inner fg) h
  rw [fix i a] at b
  exact ⟨_,snd_in (r.model l).trans ((r.model l).trans _ (j.maps (q.trans _ e.inner fg)) b),
    b,(r.label_iff.mp (pair_mem_prod.mp (funct.1 h)).2).2.2⟩

end Walk

end
end UniversalDet.ExteriorHigh.Flow
