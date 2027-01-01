import UniversalDet.WeakTransfer

/-! A single answer tape. At a designated turn the entry is exactly
the arbitrary member returned by the referee. At all other turns the
tape records the unchanged state together with the opposing move.
This code contains no independent state oracle. -/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D M W X A P R G U B t p q τ H : Z} {b : Seat}

namespace Program
variable (w : Program D X)
abbrev Tape := Play (Letter (prod w.state X))

def record (x : Play (Letter X)) (r : Play (Letter w.state)) : w.Tape :=
  fun n => ⟨_,pair_mem_prod.mpr ⟨(r (n+1)).property,(x n).property⟩⟩

def current (y : w.Tape) : Play (Letter w.state)
  | 0 => w.start
  | n+1 => ⟨_,(mem_prod.mp (y n).property).choose_spec.1⟩

theorem current_record (x : Play (Letter X)) (r : Play (Letter w.state)) (h0 : r 0 = w.start) :
    w.current (w.record x r) = r := by
  funext n
  cases n with
  | zero => exact h0.symm
  | succ n =>
    obtain ⟨_,_,k⟩ := (mem_prod.mp (w.record x r n).property).choose_spec.2
    exact Subtype.ext (pair_inj.mp k).1.symm

def Correct (b : Seat) (x : Play (Letter X)) (y : w.Tape) :=
  ∀ n, (y n).val = pair (w.current y (n+1)).val (x n).val ∧
    (turn n = b → (y n).val ∈ w.ask (prefixAt x n) (w.current y n)) ∧
    (turn n ≠ b → w.current y (n+1) = w.current y n)

theorem correct_iff (x : Play (Letter X)) (y : w.Tape) :
    w.Correct b x y ↔ y = w.record x (w.current y) ∧ w.Transcript b x (w.current y) := by
  constructor
  · intro h
    refine ⟨funext fun n => Subtype.ext (h n).1,rfl,?_⟩
    intro n
    rw [← (h n).1]
    exact (h n).2
  · rintro ⟨eq,h⟩ n
    have k : (y n).val = pair (w.current y (n+1)).val (x n).val :=
      congrArg Subtype.val (congrFun eq n)
    rw [k]
    exact ⟨rfl,h.2 n⟩

theorem record_mem (m : ModelsZF D) (hx : X ∈ D) (x : Play (Letter X))
    (r : Play (Letter w.state)) (px : playZ x ∈ D) (pr : playZ r ∈ D) :
    playZ (w.record x r) ∈ D := by
  let S := prod w.state X
  have s : S ∈ D := m.product w.states hx
  let T := fun (v : Option (Fin 6) → Z) =>
    ∃ i ∈ v (some 0), ∃ j ∈ v (some 0), ∃ q ∈ v (some 1), ∃ a ∈ v (some 2),
      ∃ z ∈ v (some 3), v none = pair i z ∧ Succ i j ∧ pair j q ∈ v (some 4) ∧
        pair i a ∈ v (some 5) ∧ z = pair q a
  have e : Expressible (fun _ v => T v) := by unfold T Succ; firstOrder
  let v := ![omegaZ,w.state,X,S,playZ r,playZ x]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact m.omega_mem
    exact w.states
    exact hx
    exact s
    exact pr
    exact px
  have eq : playZ (w.record x r) = (prod omegaZ S).sep (fun y => T (bindVar y v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro k
      refine ⟨(play_isFunc _).1 k,?_⟩
      obtain ⟨n,rfl⟩ := mem_range.mp k
      exact ⟨_,natZ_in_omega n,_,natZ_in_omega (n+1),_,(r (n+1)).property,_,(x n).property,
        _,(w.record x r n).property,rfl,(succ_iff _ _).mpr rfl,
        (seqZ_apply _ _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl,rfl⟩
    · rintro ⟨_,i,hi,j,_,q,_,a,_,z,_,rfl,k,l,h,rfl⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (succ_iff _ _).mp k
      obtain rfl := (seqZ_apply _ _ _).mp l
      obtain rfl := (seqZ_apply _ _ _).mp h
      exact (seqZ_apply _ _ _).mpr rfl
  rw [eq]
  exact e.sep m (m.product m.omega_mem s) v hv

theorem current_mem (m : ModelsZF D) (hx : X ∈ D) (y : w.Tape) (py : playZ y ∈ D) :
    playZ (w.current y) ∈ D := by
  let T := fun (v : Option (Fin 7) → Z) =>
    ∃ i ∈ v (some 0), ∃ a ∈ v (some 1), v none = pair i a ∧
    ((i = v (some 2) ∧ a = v (some 3)) ∨
      ∃ j ∈ v (some 0), ∃ z ∈ v (some 4), ∃ x ∈ v (some 5),
        Succ j i ∧ pair j z ∈ v (some 6) ∧ z = pair a x)
  have e : Expressible (fun _ v => T v) := by unfold T Succ; firstOrder
  let v := ![omegaZ,w.state,natZ 0,w.start.val,prod w.state X,X,playZ y]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact m.omega_mem
    exact w.states
    exact natZ_mem m _
    exact m.trans _ w.states w.start.property
    exact m.product w.states hx
    exact hx
    exact py
  have read (n : ℕ) : ∃ x ∈ X, (y n).val = pair (w.current y (n+1)).val x :=
    (mem_prod.mp (y n).property).choose_spec.2
  have eq : playZ (w.current y) =
      (prod omegaZ w.state).sep (fun z => T (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      refine ⟨(play_isFunc _).1 h,?_⟩
      obtain ⟨n,rfl⟩ := mem_range.mp h
      refine ⟨_,natZ_in_omega n,_,(w.current y n).property,rfl,?_⟩
      cases n with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ n =>
        obtain ⟨x,k,l⟩ := read n
        exact .inr ⟨_,natZ_in_omega n,_,(y n).property,x,k,(succ_iff _ _).mpr rfl,
          (seqZ_apply _ _ _).mpr rfl,l⟩
    · rintro ⟨_,i,_,a,_,rfl,⟨hi,ha⟩|⟨j,hj,z,_,x,_,k,l,h⟩⟩
      · change i = natZ 0 at hi
        change a = w.start.val at ha
        rw [hi,ha]
        exact (seqZ_apply _ 0 _).mpr rfl
      · obtain ⟨n,rfl⟩ := omegaZ_cases hj
        obtain rfl := (succ_iff _ _).mp k
        obtain rfl := (seqZ_apply _ _ _).mp l
        obtain ⟨_,_,w'⟩ := read n
        exact (seqZ_apply _ _ _).mpr (pair_inj.mp (w'.symm.trans h)).1
  rw [eq]
  exact e.sep m (m.product m.omega_mem w.states) v hv

theorem wins_iff (m : ModelsZF D) (hx : X ∈ D) :
    w.Wins b A ↔ ∀ x : Play (Letter X), playZ x ∈ D → ∀ y : w.Tape, playZ y ∈ D →
      w.Correct b x y → Outcome b (playZ x) A := by
  constructor
  · intro h x px y py a
    exact h x px _ (w.current_mem m hx y py) ((w.correct_iff x y).mp a).2
  · intro h x px r pr a
    apply h x px _ (w.record_mem m hx x r px pr)
    exact (w.correct_iff _ _).mpr (by rw [w.current_record x r a.1]; exact ⟨rfl,a⟩)

end Program

end
end UniversalDet.Weak
