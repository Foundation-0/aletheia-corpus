import Comparison.Run

/-! A play confined to subalphabets of states and letters. No
determinization or simultaneous selection of referee answers. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Tape
variable {w : Weak.Program D X} {seat : Seat}

def Allows (w : Weak.Program D X) (l r z : Z) :=
  pair (pair l r) z ∈ w.rule

def Respects (w : Weak.Program D X) (seat : Seat) (y : Stream B C) :=
  ∀ i, (turn i = seat → Allows w (posZ (prefixAt (visible y) i))
    (state w.start.val y i) (y i).val) ∧
    (turn i ≠ seat → state w.start.val y (i+1) = state w.start.val y i)

theorem finish (m : ModelsZF D) (hx : X ∈ D) (hb : B ∈ D) (hc : C ∈ D)
    (win : w.Wins seat A) (s : B ⊆ w.state) (t : C ⊆ X)
    (y : Stream B C) (hy : playZ y ∈ D) (h : Respects w seat y) :
    Weak.Outcome seat (playZ (visible y)) A := by
  have sub : prod B C ⊆ prod w.state X := by
    intro z hz
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_prod.mp hz
    exact pair_mem_prod.mpr ⟨s hb,t hc⟩
  let u : w.Tape := fun n => incl sub (y n)
  let x : Play (Letter X) := fun n => incl t (visible y n)
  have eq (i : ℕ) : (w.current u i).val = state w.start.val y i := by
    cases i with
    | zero => rfl
    | succ i =>
      obtain ⟨_,_,k⟩ := (mem_prod.mp (u i).property).choose_spec.2
      exact (pair_inj.mp (k.symm.trans (entry y w.start.val i))).1
  apply (w.wins_iff m hx).mp win x (visible_mem m hb hc y hy) u hy
  intro i
  constructor
  · rw [eq]
    exact entry y w.start.val i
  constructor
  · intro a
    unfold Weak.Program.ask Weak.request
    apply mem_sep.mpr
    refine ⟨(u i).property,?_⟩
    have px : prefixAt x i = (prefixAt (visible y) i).map (incl t) := by
      simp [prefixAt,List.map_ofFn,x,Function.comp_def]
    rw [px,same_pos,eq]
    exact (h i).1 a
  · intro a
    exact Subtype.ext ((eq _).trans (((h i).2 a).trans (eq _).symm))

def Available (w : Weak.Program D X) (B C : Z) :=
  ∀ (l : List (Letter C)) (r : Z), r ∈ B →
    ∃ z ∈ prod B C, Allows w (posZ l) r z

def respond : Rule 4 := fun W v n _ l r z =>
  (n ∈ v 0 → ∃ k ∈ W, k = pair l r ∧ pair k z ∈ v 1) ∧
  (n ∉ v 0 → ∃ x ∈ v 2, z = pair r x ∧ pair l x ∈ v 3)

theorem play_against (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ D) (hc : C ∈ D) (win : w.Wins seat A) (s : B ⊆ w.state) (t : C ⊆ X)
    (q : w.start.val ∈ B) (av : Available w B C)
    (f : Strategy (Letter C)) (hf : strategyZ f ∈ D) :
    ∃ x : Play (Letter C), playZ x ∈ D ∧ Follows (other seat) f x ∧
      Weak.Outcome seat (playZ x) A := by
  have code : Coded respond := by intro β g n p l r z; unfold respond; firstOrder
  let v := ![Weak.Device.rounds seat D,w.rule,C,strategyZ f]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact Weak.Device.rounds_mem m seat
    exact w.instructions
    exact hc
    exact hf
  obtain ⟨y,hy,h⟩ := run m dc hb hc q ⟨_,(f []).property⟩ (@code) hv
  have k (i : ℕ) :
      (turn i = seat → Allows w (posZ (prefixAt (visible y) i)) (state w.start.val y i) (y i).val) ∧
      (turn i ≠ seat → state w.start.val y (i+1) = state w.start.val y i ∧
        visible y i = f (prefixAt (visible y) i)) := by
    let l := prefixAt (visible y) i
    have r := state_mem q y i
    have ex : ∃ z ∈ prod B C, step respond D v w.start.val y i z := by
      by_cases e : turn i = seat
      · obtain ⟨z,hz,k⟩ := av l _ r
        exact ⟨z,hz,fun _ => ⟨_,m.ordered (posZ_internal m hc l) (m.trans _ hb r),rfl,k⟩,
          fun a => (a ((Weak.Device.round_iff m i).mpr e)).elim⟩
      · exact ⟨_,pair_mem_prod.mpr ⟨r,(f l).property⟩,
          fun a => (e ((Weak.Device.round_iff m i).mp a)).elim,
          fun _ => ⟨_,(f l).property,rfl,(strategyZ_at _ _ _).mpr rfl⟩⟩
    obtain ⟨u,b⟩ := h i ex
    constructor
    · intro a
      obtain ⟨_,_,rfl,z⟩ := u ((Weak.Device.round_iff m i).mpr a)
      exact z
    · intro a
      obtain ⟨x,_,e,t⟩ := b (fun z => a ((Weak.Device.round_iff m i).mp z))
      obtain ⟨p,j⟩ := pair_inj.mp ((entry y w.start.val i).symm.trans e)
      exact ⟨p,Subtype.ext (j.trans ((strategyZ_at f l _).mp t).symm)⟩
  refine ⟨_,visible_mem m hb hc y hy,?_,finish m hx hb hc win s t y hy
    (fun i => ⟨(k i).1,fun a => ((k i).2 a).1⟩)⟩
  intro i hi
  exact ((k i).2 (by rw [hi]; cases seat <;> decide)).2

theorem exhaust (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (hb : B ∈ D)
    (hc : C ∈ CountableIn D X) (ne : C.Nonempty) (win : w.Wins seat A)
    (s : B ⊆ w.state) (q : w.start.val ∈ B) (av : Available w B C) :
    ∃ x ∈ D, Onto omegaZ C x ∧ Weak.Outcome seat x A := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨g,hg,k,v⟩ := (mem_sep.mp hc).2.resolve_left (fun a => a ⟨_,hz,rfl⟩)
  obtain ⟨e,rfl⟩ := isFunc_iff_play.mp k
  obtain ⟨c,t⟩ := countable_parts hc
  obtain ⟨x,hx,l,u⟩ := play_against m dc hx hb c win s t q av _ (ClubGame.enum_mem m c e hg)
  exact ⟨_,hx,ClubGame.enumerates l ⟨k,v⟩,u⟩

end Tape

end
end UniversalDet.TA
