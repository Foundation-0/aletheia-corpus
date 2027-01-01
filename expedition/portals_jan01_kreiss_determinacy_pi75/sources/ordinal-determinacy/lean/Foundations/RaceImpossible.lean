import Foundations.RaceSequence

/-! An execution with a section rank and the two rank ladders
would violate the full descent theorem. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}
open Band
variable {C Q R S T E K U V G F A B I J L H D a w : Z}
namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem interlace (v : playZ x ∈ M) (k : Supply C) (g : playZ r ∈ C)
    (a : ∃ A, High C x s.s A) :
    ∃ f b, Interlace C (fun n => (c n).s.d.Q) (fun n => (t n).r.d.Q)
      (fun n => (t n).left) (fun n => (t n).right) f b := by
  obtain ⟨f,u,e⟩ := h.high v k g a
  obtain ⟨b,l,m⟩ := h.low v k g u
  have w := h.logged k g
  refine ⟨f,b,fun n => (u n).mark (h.pre n).src.on.ready,
    fun n => (l n).mark (h.pre n).landed.ready,?_,?_,?_,?_,?_⟩
  · intro n
    have p := h.pre n
    exact ⟨(w n).left,(u n).contains p.first.1,(l n).contains p.middle.1,p.first.2.1⟩
  · intro n
    have p := h.pre n
    exact ⟨(w n).next,(l n).contains p.second.1,(u _).contains (h.target n),p.second.2⟩
  · exact fun n => ⟨(h.pre n).middle.2,h.gap n⟩
  · intro n
    rcases m n with d|⟨i,p,j,y,z⟩
    · exact .inl d
    have o := (w n).oddGraph
    rw [y.graph] at o
    have i' := h.pre i
    exact .inr ⟨i,p,_,(w i).reply,(l i).contains i'.ans.1,i'.below,j,o,y.move.shift,z⟩
  intro n
  have p := h.pre n
  obtain ⟨_,_,_,v'⟩ := h.next n
  refine ⟨_,(w n).low,(u n).contains p.chosen.low,p.first.2.2,_,
    (w n).evenGraph,?_,e n⟩
  rw [v']
  exact p.action.move.shift

theorem impossible (m : ModelsZFC M) (v : playZ x ∈ M)
    (q : s.s.d.Q ∈ M) (k : Supply C) (g : playZ r ∈ C) (b : Copy.Sample M C H T ρ)
    (a : ∃ A, High C x s.s A) : False := by
  obtain ⟨_,_,y⟩ := h.interlace v k g a
  apply y.descent.impossible m b k
  · change (c 0).s.d.Q ∈ M
    rwa [h.start]
  exact (h.pre 0).src.on.ready.world.closed

end Execution

def Failure {X : Z} (x : Play (Letter X)) (s : Frame) :=
  ∃ S U F G V, Ladder s.d.Q S s.d.K U ∧ F ∈ S ∧
    Section.Falls s.d.Q omegaZ (natZ 0) s.d.T X (playZ x) s.d.E root F ∧
    Ladder s.d.Q G S V ∧ s.F ∈ G

theorem exclude {x : Play (Letter X)} {s : State} (m : ModelsZFC M)
    (u : UnboundedSupercompacts M) (v : playZ x ∈ M) (q : s.s.d.Q ∈ M)
    (y : Runs M P s x) (f : Failure x s.s) : False := by
  obtain ⟨r,c,t,h⟩ := y
  obtain ⟨S,U,F,G,V,l,i,w,b,g⟩ := f
  have a := m.1.trans
  have z := m.1.ordered h.inside (m.1.ordered (m.1.ordered (a _ q l.top) (a _ q l.table))
    (m.1.ordered (a _ (a _ q l.top) i) (a _ q b.table)))
  obtain ⟨C,o,k,_,_,_,p⟩ := Race.sample m u z
  obtain ⟨r',o⟩ := k.parts o
  obtain ⟨e,d⟩ := k.parts o
  have l' : Upper C x s.s S U F G V :=
    ⟨⟨l,i,w,(k.parts e).1,(k.parts e).2,(k.parts d).1⟩,b,g,(k.parts d).2⟩
  have y' := (h.pre 0).src.on
  have j := (h.listed k r' 0).rank
  rw [h.start] at j y'
  exact h.impossible m v q k r' p (l'.high y' k j)

end
end UniversalDet.Foundations.Race
