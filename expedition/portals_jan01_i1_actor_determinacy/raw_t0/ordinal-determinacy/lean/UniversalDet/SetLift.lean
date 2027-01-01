import UniversalDet.SeedAccess

/-! The set-forcing lift with parameters for the carrier and order.
The small forcing at the first lift need not be definable without them. -/
namespace UniversalDet.Forcing
open ZFSet Iteration
noncomputable section
variable {M N P R g h : Z} {j l : Z → Z}

theorem down_generic (sub : M ⊆ N) (gen : Generic N P R g) : Generic M P R g :=
  ⟨gen.nonempty,gen.cond,gen.upward,gen.directed,fun D hd => gen.meet D (sub hd)⟩

structure SetLift (M N P R g h : Z) (j : Z → Z) : Prop where
  elem : Elementary (fun _ => False) M N j
  src : Base M P R
  tgt : Base N (j P) (j R)
  generic : Generic M P R g
  larger : Generic N (j P) (j R) h
  hits : ∀ x ∈ g, j x ∈ h

namespace SetLift
variable (d : SetLift M N P R g h j)
include d

theorem transfer {α : Type} [Fintype α] (φ : Form α) {v : α → Z} (hv : InModel M v) :
    Holds (extension M g) φ (val g ∘ v) ↔ Holds (extension N h) φ (val h ∘ j ∘ v) := by
  have step (ψ : Form α) (a : Holds (extension M g) ψ (val g ∘ v)) :
      Holds (extension N h) ψ (val h ∘ j ∘ v) := by
    obtain ⟨p,hp,hf⟩ := (d.src.truth d.generic ψ v hv).mp a
    refine d.tgt.sound d.larger (d.hits p hp) ψ _ (fun i => d.elem.maps (hv i)) ?_
    have h1 := hv.cons d.src.order.order
    have h2 := h1.cons d.src.order.conditions
    have h3 := h2.cons (d.src.point (d.generic.cond p hp))
    have k := (finite_transfer d.elem (forcesForm ψ) h3).mp ((holds_forces ψ v).mpr hf)
    have eq {β : Type} (x : Z) (w : β → Z) : j ∘ bindVar x w = bindVar (j x) (j ∘ w) := by
      funext i; cases i <;> rfl
    rw [eq,eq,eq] at k
    exact (holds_forces ψ (j ∘ v)).mp k
  exact ⟨step φ,fun a => by by_contra e; exact step (.neg φ) e a⟩

theorem lift : ∃ l : Z → Z, Elementary (fun _ => False) (extension M g) (extension N h) l ∧
    ∀ t ∈ M, l (val g t) = val h (j t) := by
  classical
  let ev := eval_extension M g
  let name (x : Z) := if hx : x ∈ extension M g then ((ev x).mp hx).choose else ∅
  have hn : ∀ x ∈ extension M g, name x ∈ M ∧ val g (name x) = x := by
    intro x hx
    simp only [name,dite_eq_left hx]
    exact ((ev x).mp hx).choose_spec
  refine ⟨val h ∘ j ∘ name,⟨?_,?_⟩,?_⟩
  · intro x hx
    exact (eval_extension _ _ _).mpr ⟨_,d.elem.maps (hn _ hx).1,rfl⟩
  · intro n φ v hv
    have hs : InModel M (name ∘ v) := fun i => (hn _ (hv i)).1
    have eq : val g ∘ (name ∘ v) = v := funext fun i => (hn _ (hv i)).2
    have ht := d.transfer φ hs
    rwa [eq] at ht
  · intro t ht
    have hv := (ev _).mpr ⟨t,ht,rfl⟩
    let v : Fin 2 → Z := ![name (val g t),t]
    have w : InModel M v := by
      intro i; fin_cases i; exact (hn _ hv).1; exact ht
    have eq : val g (name (val g t)) = val g t ↔ val h (j (name (val g t))) = val h (j t) :=
      by simpa [Holds,Form.sat,v] using d.transfer (.eq 0 1) w
    exact eq.mp (hn _ hv).2

theorem ordinals (com : ∀ t ∈ M, l (val g t) = val h (j t))
    {α : Ord} (ha : α.toZFSet ∈ M) : l α.toZFSet = j α.toZFSet := by
  obtain ⟨p,hp⟩ := d.generic.nonempty
  have k := d.src.point (d.generic.cond p hp)
  have e := com _ (checks_ord d.src.model k ha).1
  rwa [val_check hp,map_check d.elem d.src.model d.tgt.model.trans k ha,
    val_check (d.hits p hp)] at e

end SetLift

theorem same_order (e : Elementary (fun _ => False) M N id)
    (m : Base M P R) (n : Base N P R) (hg : Generic N P R g) :
    Elementary (fun _ => False) (extension M g) (extension N g) id := by
  have sub : M ⊆ N := fun _ k => e.maps k
  have d : SetLift M N P R g g id := ⟨e,m,n,down_generic sub hg,hg,fun _ k => k⟩
  constructor
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp hx
    exact (eval_extension _ _ _).mpr ⟨t,sub ht,rfl⟩
  · intro k φ v hv
    choose f h eq using fun i => (eval_extension M g _).mp (hv i)
    have z := d.transfer φ (show InModel M f from h)
    change Holds (extension M g) φ (val g ∘ f) ↔ Holds (extension N g) φ (val g ∘ f) at z
    rwa [show val g ∘ f = v from funext eq] at z

end
end UniversalDet.Forcing
