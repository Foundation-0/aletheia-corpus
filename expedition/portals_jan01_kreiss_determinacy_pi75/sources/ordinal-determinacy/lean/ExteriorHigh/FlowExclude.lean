import ExteriorHigh.FlowDrop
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

def Buffer {X : Z} (x : Play (Letter X)) (s : Frame) (Z' : Z) :=
  ∃ S U F G V, Ladder s.d.Q S s.d.K U ∧ F ∈ S ∧
    Section.Falls s.d.Q omegaZ (natZ 0) s.d.T X (playZ x) s.d.E root F ∧
    Ladder s.d.Q G S V ∧ Z' ∈ G

theorem Execution.exclude {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
    {c : ℕ → State} {t : ℕ → Round} {f : ℕ → Z} (h : Execution M P s x r c t)
    (m : ModelsZFC M) (u : UnboundedSupercompacts M) (v : playZ x ∈ M)
    (q : s.s.d.Q ∈ M) (d : Descent c t f) (bf : Buffer x s.s (f 0)) : False := by
  rw [← h.start] at bf q
  obtain ⟨S,U,F,G,V,l,i,w,b,g⟩ := bf
  obtain ⟨a,ea⟩ := d.start
  have ai := snd_in b.deep.model.1.trans (b.deep.model.1.trans _ g ea)
  have tr := m.1.trans
  have gm := tr _ q b.top
  have z := m.1.ordered h.inside (m.1.ordered (m.1.ordered (tr _ q l.top) (tr _ q l.table))
    (m.1.ordered (m.1.ordered (tr _ (tr _ q l.top) i) (tr _ q b.table))
      (m.1.ordered (tr _ gm g) (tr _ gm ai))))
  obtain ⟨C,o,k,_,_,_,p⟩ := Race.sample m u z
  obtain ⟨r',o⟩ := k.parts o
  obtain ⟨e,y⟩ := k.parts o
  obtain ⟨a',f'⟩ := k.parts y
  have z' : Upper C x (replace (c 0).s (f 0) a) S U F G V :=
    ⟨⟨l,i,w,(k.parts e).1,(k.parts e).2,(k.parts a').1⟩,b,g,(k.parts a').2⟩
  obtain ⟨B,j⟩ := b.select ai (d.ordinal 0 _ ea)
  have o' := k.parts f'
  rw [h.start] at q
  exact h.impossible m v q k r' p d
    ⟨B,S,U,F,G,V,a,z',j,k.mark b z'.table o'.2 j,ai,o'.2,o'.1,ea⟩

end
end UniversalDet.ExteriorHigh.Flow
