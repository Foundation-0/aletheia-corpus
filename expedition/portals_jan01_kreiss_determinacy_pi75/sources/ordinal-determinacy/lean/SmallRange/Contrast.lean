import SmallRange.Labels

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

theorem Frame.contrast (w : Frame M I K U) (f : Rep M I K F)
    (g : Rep M I K G) (n : ¬ Same U F G) :
    ∃ H, Rep M I K H ∧ ¬ (Below U H F ↔ Below U H G) := by
  have m := w.model
  have hf := f.read w
  have hg := g.read w
  let a : Fin 2 → Z := ![F,G]
  let p : Form (Option (Fin 2)) :=
    .neg (.conj (.imp (.mem none (some 0)) (.mem none (some 1)))
      (.imp (.mem none (some 1)) (.mem none (some 0))))
  obtain ⟨H,h,l⟩ := w.witness a (by intro i; fin_cases i; exact f; exact g) p
  have e (i z : Z) : Holds M p (bindVar z (read a i)) ↔
      ¬ (z ∈ ev F i ↔ z ∈ ev G i) := by
    simp only [Holds,p,Form.sat,Form.sat_imp,bindVar,read,a,iff_iff_implies_and_implies]
    exact ⟨id,id⟩
  have k : AE U fun i => ¬ (ev H i ∈ ev F i ↔ ev H i ∈ ev G i) := by
    apply (AE.other n m w.law (by model)).mono w.law
    intro i d ne
    apply (e i _).mp
    apply l i d
    by_contra no
    apply ne
    ext z
    by_cases u : z ∈ M
    · by_contra fail
      exact no ⟨z,u,(e i z).mpr fail⟩
    exact iff_of_false (fun b => u (m.trans _ (f.at d) b))
      (fun b => u (m.trans _ (g.at d) b))
  have r := h.read w
  refine ⟨H,h,fun t => ?_⟩
  by_cases d : Below U H F
  · obtain ⟨_,_,v,i,j⟩ := (k.and w.law (AE.and d w.law (t.mp d))).get w.law
    exact v (iff_of_true i j)
  have o := AE.other d m w.law (by model)
  have q := AE.other (mt t.mpr d) m w.law (by model)
  obtain ⟨_,_,v,i,j⟩ := (k.and w.law (o.and w.law q)).get w.law
  exact v (iff_of_false i j)

theorem Node.eq (w : Frame M I K U) (f : Node M I K U F x)
    (g : Node M I K U G y) : x = y ↔ Same U F G := by
  refine ⟨?_,f.agree w g⟩
  rintro rfl
  induction x using ZFSet.inductionOn generalizing F G with
  | _ x ih =>
    by_contra n
    obtain ⟨H,h,r⟩ := w.contrast (f.rep w) (g.rep w) n
    apply r
    constructor
    · intro a
      obtain ⟨y,t,B,b,q⟩ := f.down w h a
      obtain ⟨C,c,d⟩ := g.child w t
      exact d.left w ((q.trans w (ih _ t b c)).symm w)
    intro a
    obtain ⟨y,t,B,b,q⟩ := g.down w h a
    obtain ⟨C,c,d⟩ := f.child w t
    exact d.left w ((q.trans w (ih _ t b c)).symm w)

theorem Node.mem (w : Frame M I K U) (f : Node M I K U F x)
    (g : Node M I K U G y) : x ∈ y ↔ Below U F G := by
  constructor
  · intro a
    obtain ⟨H,h,l⟩ := g.child w a
    exact l.left w ((h.eq w f).mp rfl)
  intro a
  obtain ⟨z,t,H,h,l⟩ := g.down w (f.rep w) a
  exact (f.agree w h l).symm ▸ t

end
end VerificationMaster.SmallRange
