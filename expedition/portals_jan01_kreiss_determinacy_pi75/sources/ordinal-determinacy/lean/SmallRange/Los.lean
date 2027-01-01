import SmallRange.Contrast

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

namespace Frame
variable (w : Frame M I K U)
include w

def valueOf (F : Z) := if h : Rep M I K F then (w.label h).choose else ∅

theorem node (f : Rep M I K F) : Node M I K U F (w.valueOf F) := by
  rw [valueOf,dite_eq_left f]
  exact (w.label f).choose_spec

def target (_w : Frame M I K U) := M.sep fun x => ∃ F, Node M I K U F x

theorem in_target (h : Node M I K U F x) : x ∈ w.target :=
  mem_sep.mpr ⟨h.old w,_,h⟩

theorem target_iff : x ∈ w.target ↔ ∃ F, Rep M I K F ∧ w.valueOf F = x := by
  constructor
  · intro t
    obtain ⟨F,n⟩ := (mem_sep.mp t).2
    exact ⟨_,n.rep w,(w.node (n.rep w)).agree w n (Same.refl w _)⟩
  rintro ⟨F,f,rfl⟩
  exact w.in_target (w.node f)

theorem trans : w.target.IsTransitive := by
  intro x t y h
  obtain ⟨_,r⟩ := (mem_sep.mp t).2
  obtain ⟨_,q,_⟩ := r.child w h
  exact w.in_target q

theorem point (p : Form ι) (a : ι → Z) (h : ∀ i, Rep M I K (a i)) :
    Pred M (fun i => Holds M p (read a i)) :=
  holds_rel p (fun j (v : Unit → Z) => ev (a j) (v ())) (fun i => (h i).read w)

theorem los [fi : Fintype ι] (p : Form ι) (a : ι → Z) (h : ∀ i, Rep M I K (a i)) :
    Holds w.target p (w.valueOf ∘ a) ↔ AE U (fun i => Holds M p (read a i)) := by
  induction p generalizing fi with
  | eq i j => exact (w.node (h i)).eq w (w.node (h j))
  | mem i j => exact (w.node (h i)).mem w (w.node (h j))
  | pred i =>
    refine ⟨fun a => False.elim a,fun t => ?_⟩
    obtain ⟨_,_,s⟩ := t.get w.law
    exact s
  | neg p ih =>
    exact (not_congr (ih a h)).trans ⟨fun n => AE.other n w.model w.law (w.point p a h),
      fun q t => t.not_both w.law q⟩
  | conj p q l r =>
    exact (and_congr (l a h) (r a h)).trans ⟨fun t => t.1.and w.law t.2,
      fun t => ⟨t.mono w.law fun _ _ k => k.1,t.mono w.law fun _ _ k => k.2⟩⟩
  | @ex ι p ih =>
    let ext := fun F (l : Option ι) => Option.elim l F a
    have step (F) (f : Rep M I K F) :
        Holds w.target p (bindVar (w.valueOf F) (w.valueOf ∘ a)) ↔
          AE U fun i => Holds M p (bindVar (ev F i) (read a i)) := by
      have e : w.valueOf ∘ ext F = bindVar (w.valueOf F) (w.valueOf ∘ a) :=
        funext fun i => by cases i <;> rfl
      have t (i : Z) : read (ext F) i = bindVar (ev F i) (read a i) :=
        funext fun k => by cases k <;> rfl
      rw [← e,ih (ext F) (by rintro (_|k); exact f; exact h k)]
      exact AE.congr w.law (fun i _ => by rw [t])
    constructor
    · rintro ⟨x,hx,t⟩
      obtain ⟨F,f,rfl⟩ := w.target_iff.mp hx
      exact ((step _ f).mp t).mono w.law fun i d y => ⟨_,f.at d,y⟩
    intro t
    obtain ⟨F,f,c⟩ := w.witness a h p
    exact ⟨_,w.in_target (w.node f),(step _ f).mpr (t.mono w.law c)⟩

def up (x : Z) := w.valueOf (con I x)

theorem elem : Elementary (fun _ => False) M w.target w.up := by
  constructor
  · exact fun _ e => w.in_target (w.node (w.constant e))
  intro n p a t
  change Holds M p a ↔ Holds w.target p (w.valueOf ∘ fun k => con I (a k))
  rw [w.los _ _ (fun k => w.constant (t k)),←AE.const w.law (P := Holds M p a)]
  apply AE.congr w.law
  intro i d
  have e : read (fun k => con I (a k)) i = a := funext fun _ => at_con d
  rw [e]
end Frame

end
end VerificationMaster.SmallRange
