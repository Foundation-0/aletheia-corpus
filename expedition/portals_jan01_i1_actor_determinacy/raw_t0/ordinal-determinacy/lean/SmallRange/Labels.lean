import SmallRange.Rows

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

def Node (M I K U F y : Z) :=
  ∃ X ∈ M, X.IsTransitive ∧ F ∈ rows M I K X ∧
    ∃ D j, Lift.Collapse M (rows M I K X) (edges U (rows M I K X)) D j ∧ j F = y

theorem Node.rep (w : Frame M I K U) (h : Node M I K U F y) : Rep M I K F := by
  obtain ⟨_,x,_,t,_⟩ := h
  exact row_rep w.model x t

theorem Node.old (w : Frame M I K U) (h : Node M I K U F y) : y ∈ M := by
  obtain ⟨_,_,_,t,_,_,q,rfl⟩ := h
  exact w.model.trans _ q.target (q.maps t)

theorem Frame.label (w : Frame M I K U) (f : Rep M I K F) : ∃ y, Node M I K U F y := by
  let X := rankIn M (im I (ev F)).rank
  have m := w.model
  have h : X ∈ M := m.rank_mem (m.rankOrdinal (f.image w))
  have r : F ∈ rows M I K X := as_row f fun i t =>
    rankIn_iff.mpr ⟨f.at t,rank_lt_of_mem (im_iff.mpr ⟨i,t,rfl⟩)⟩
  have a := rows_mem m w.dom w.index h
  obtain ⟨D,j,t⟩ := Lift.collapse w.zfc a (edges_mem m w.law.internal a) (w.founded _)
  exact ⟨_,_,h,rankIn_trans m.trans _,r,D,j,t,rfl⟩

theorem Same.refl (w : Frame M I K U) (F : Z) : Same U F F :=
  .of_all w.law fun _ _ => rfl

theorem Same.symm (w : Frame M I K U) (h : Same U F G) : Same U G F :=
  AE.mono h w.law fun _ _ e => e.symm

theorem Same.trans (w : Frame M I K U) {H : Z} (a : Same U F G) (b : Same U G H) :
    Same U F H :=
  (AE.and a w.law b).mono w.law fun _ _ e => e.1.trans e.2

theorem Below.left (w : Frame M I K U) {H : Z} (a : Below U F H) (b : Same U F G) :
    Below U G H :=
  (AE.and a w.law b).mono w.law fun _ _ e => e.2 ▸ e.1

theorem Below.right (w : Frame M I K U) {H : Z} (a : Below U H F) (b : Same U F G) :
    Below U H G :=
  (AE.and a w.law b).mono w.law fun _ _ e => e.2 ▸ e.1

theorem Frame.pad (w : Frame M I K U) (f : Rep M I K F) (h : X ∈ M)
    (a : x ∈ X) (l : AE U fun i => ev F i ∈ X) :
    ∃ G ∈ rows M I K X, Same U F G := by
  have m := w.model
  have t := f.read w
  have b := m.trans _ h a
  let q := fun i => if ev F i ∈ X then ev F i else x
  have r : Fn M q := by unfold q; model
  have u := w.factors f r (by intro i _ j _ e; unfold q; rw [e])
  refine ⟨_,as_row u ?_,l.mono w.law ?_⟩
  · intro i e
    rw [ev_graph e]
    unfold q
    split <;> assumption
  intro i e d
  rw [ev_graph e]
  exact (ite_eq_left d).symm

theorem Node.child (_w : Frame M I K U) (n : Node M I K U F y) (l : x ∈ y) :
    ∃ G, Node M I K U G x ∧ Below U G F := by
  obtain ⟨X,h,t,f,D,j,q,rfl⟩ := n
  obtain ⟨G,g,b,e⟩ := (q.members _ f _).mp l
  exact ⟨_,⟨_,h,t,g,D,j,q,e⟩,(edge f g).mp b⟩

theorem Node.down (w : Frame M I K U) (n : Node M I K U F y)
    (g : Rep M I K G) (l : Below U G F) :
    ∃ x ∈ y, ∃ H, Node M I K U H x ∧ Same U G H := by
  obtain ⟨X,h,t,f,D,j,q,rfl⟩ := n
  obtain ⟨i,a⟩ := w.law.domain
  obtain ⟨H,r,s⟩ := w.pad g h (row_at f a)
    (AE.mono l w.law (fun _ e b => t _ (row_at f e) b))
  exact ⟨_,(q.members _ f _).mpr ⟨_,r,(edge f r).mpr (l.left w s),rfl⟩,
    _,⟨_,h,t,r,D,j,q,rfl⟩,s⟩

theorem Node.agree (w : Frame M I K U) (f : Node M I K U F x)
    (g : Node M I K U G y) (a : Same U F G) : x = y := by
  induction x using ZFSet.inductionOn generalizing y F G with
  | _ x ih =>
    ext z
    constructor
    · intro q
      obtain ⟨B,b,r⟩ := f.child w q
      obtain ⟨t,u,C,c,e⟩ := g.down w (b.rep w) (r.right w a)
      exact (ih _ q b c e).symm ▸ u
    intro q
    obtain ⟨B,b,r⟩ := g.child w q
    obtain ⟨t,u,C,c,e⟩ := f.down w (b.rep w) (r.right w (a.symm w))
    exact (ih _ u c b (e.symm w)) ▸ u

end
end VerificationMaster.SmallRange
