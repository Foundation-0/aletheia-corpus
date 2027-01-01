import ExteriorHigh.FlowRank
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

variable {g : ℕ → Z} {x : Play (Letter X)}

theorem typed (l : List (Letter X)) :
    IsFunc (natZ l.length) (r.push l s.d.K) (r.seed l) :=
  (r.params l).1 ▸ (r.on l).len

theorem good (l : List (Letter X)) :
    r.seed l ∈ r.push l s.B := (r.params l).2.2.2.1 ▸ (r.on l).pos

theorem mapped (l : List (Letter X)) {y : Letter X} {b : Z}
    (h : IsFunc (natZ l.length) (r.push l s.d.K) b) (hb : b ∈ r.dest l) :
    IsFunc (natZ l.length) (r.push (l ++ [y]) s.d.K) ((r.t l y).j b) := by
  have e := (r.pre l y).action.move.step.elem
  have m := r.model l
  have t := (r.pre l y).target.model.trans
  have k := (r.elem l).maps r.initial.ready.board.top
  have x : IsFunc ((r.t l y).j (natZ l.length)) ((r.t l y).j (r.push l s.d.K))
      ((r.t l y).j b) :=
    ((Expressible.mapping (0 : Fin 3) 1 2).transfer e m.trans t
      ![natZ l.length,r.push l s.d.K,b] (by
        intro i;fin_cases i;exact natZ_mem m _;exact k;exact hb)).mp h
  rw [Copy.number e m t] at x
  rw [append]
  exact x

theorem fall {l : List (Letter X)} (y : Letter X)
    (k : seqZ g ∈ s.d.Q) (f : F ∈ s.d.Q)
    (a : Ranking s.d.Q omegaZ s.d.K s.B (seqZ g) F)
    (hit : r.seed (l ++ [y]) ∈ r.push (l ++ [y]) (g (l.length+1)))
    {b : Z} (e : pair (r.seed l) b ∈ r.push l F) :
    ∃ u ∈ (r.t l y).j b, pair (r.seed (l ++ [y])) u ∈ r.push (l ++ [y]) F := by
  let z := l ++ [y]
  have len : z.length = l.length+1 := by simp [z]
  have m := r.initial.model
  have w := r.model z
  have j := r.elem z
  have g' := map_ranking m w _ j r.initial.ready.board.top r.initial.board k f a
  have o := (r.pre l y).action.move.step.elem
  have h := o.entry (r.model l).trans (r.pre l y).target.model.trans ((r.elem l).maps f) e
  have v := (o.mem (r.position l) ((r.elem l).maps r.initial.board)).mp (r.good l)
  have eq : r.push z = (r.t l y).j ∘ r.push l := r.append _ _
  have i : (r.t l y).j (r.seed l) ∈ r.push z s.B := by rw [eq];exact v
  have d : pair ((r.t l y).j (r.seed l)) ((r.t l y).j b) ∈ r.push z F := by rw [eq];exact h
  have jg := (seqZ_apply g (l.length+1) _).mpr rfl
  have t := j.entry m.trans w.trans k jg
  rw [Copy.number j m w.trans] at t
  have p := r.typed z
  rw [len] at p
  exact (g' _ i _ (snd_in w.trans (w.trans _ (j.maps f) d)) d).2 _ (r.good z)
    ⟨_,natZ_in_omega _,_,natZ_in_omega _,(succ_iff _ _).mpr rfl,
      r.mapped (y := y) l (r.typed l) (r.position l),p,fun _ a => r.seed_step l y a,
      _,j.maps (snd_in m.trans (m.trans _ k jg)),t,hit⟩

theorem descends (k : seqZ g ∈ s.d.Q) (f : F ∈ s.d.Q)
    (a : Ranking s.d.Q omegaZ s.d.K s.B (seqZ g) F)
    (start : ∃ b, pair s.p b ∈ F)
    (hit : ∀ n, r.seed (prefixAt x n) ∈ r.push (prefixAt x n) (g n)) :
    Descent (fun n => r.c (prefixAt x n)) (fun n => r.t (prefixAt x n) (x n))
      (fun n => r.push (prefixAt x n) F) := by
  constructor
  · simpa [prefixAt,r.start,init,r.empty] using start
  · intro n b e
    have j := r.elem (prefixAt x n)
    have w := r.model (prefixAt x n)
    have d := map_ranking r.initial.model w _ j r.initial.ready.board.top r.initial.board k f a
    exact Listing.ordinal_iff.mp (d _ (r.good _) _ (snd_in w.trans (w.trans _ (j.maps f) e)) e).1
  · intro n b e
    have z := hit (n+1)
    rw [Search.prefix_succ] at z ⊢
    exact r.fall (x n) k f a (by rw [Search.prefix_length]; exact z) e
  intro n
  rw [Search.prefix_succ,append,Function.comp_apply]

end Walk

end
end UniversalDet.ExteriorHigh.Flow
