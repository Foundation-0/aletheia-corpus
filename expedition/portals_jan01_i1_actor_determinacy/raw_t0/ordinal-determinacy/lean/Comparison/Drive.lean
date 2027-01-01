import Comparison.Schedule

/-! Play an opening and then one scheduled constraint on each
extension turn. If no allowed extension meets that constraint, any
legal extension is available. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

def Comply (C G T R S : Z) :=
  pair R S ∈ G ∧ ((∃ x ∈ C, pair R x ∈ T) → pair R S ∈ T)

def Order (ω zero L C A G J F n l S : Z) :=
  (n = zero ∧ S = A) ∨ ∃ j ∈ n, ∃ i ∈ ω, ∃ R ∈ C, ∃ T ∈ J,
    Succ j n ∧ pair i j ∈ L ∧ pair j R ∈ l ∧ pair i T ∈ F ∧ Comply C G T R S

def drive : Rule 10 := fun W v n _ l r z =>
  (n ∈ v 0 → ∃ u ∈ W, u = pair l r ∧ pair u z ∈ v 1) ∧
  (n ∉ v 0 → ∃ S ∈ v 5, z = pair r S ∧
    Order (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) n l S)

theorem drive_code : Coded drive := by
  intro β g n p l r z
  unfold drive Order Comply Succ; firstOrder

def Directed (C A G J F : Z) (x : Play (Letter C)) :=
  (x 0).val = A ∧ ∀ n, turn n ≠ .first → ∀ T ∈ J, pair (natZ (n/2)) T ∈ F →
    Comply C G T (x n).val (x (n+1)).val

theorem odd_round {n : ℕ} (h : turn n ≠ .first) : pair (natZ (n/2)) (natZ n) ∈ rounds .second := by
  have e : turn n = .second := by cases t : turn n <;> simp_all
  exact (rounds_at _ _ _).mpr (congrArg natZ (turn_index e).symm)

theorem resolve_order {x : Play (Letter C)} (fn : IsFunc omegaZ J F)
    (acts : ∀ n, turn n ≠ .second →
      Order omegaZ (natZ 0) (rounds .second) C A G J F (natZ n)
        (posZ (prefixAt x n)) (x n).val) : Directed C A G J F x := by
  constructor
  · rcases acts 0 (by decide) with a|⟨j,k,_⟩
    · exact a.2
    · obtain ⟨i,lt,_⟩ := natZ_cases k
      omega
  · intro n odd T _ h
    have even := (next_turn n).mpr odd
    rcases acts (n+1) (by rw [even]; decide) with a|⟨j,k,i,hi,R,_,t,_,s,b,p,q,u⟩
    · have := natZ_inj.mp a.1
      omega
    obtain rfl := prior x k s p
    obtain ⟨r,_,rfl⟩ := natZ_cases k
    obtain rfl := Nat.succ.inj (natZ_inj.mp ((succ_iff _ _).mp s))
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    have e := natZ_inj.mp ((rounds_at _ _ _).mp b)
    simp only [playerIndex] at e
    have f : i = r/2 := by omega
    rw [f] at q
    obtain rfl := (isFunc_iff.mp fn).2.1 q h
    exact u

structure Setup (D B C A G J F : Z) : Prop where
  zf : ModelsZF D
  dc : DC D
  states : B ∈ D
  letters : C ∈ D
  start : A ∈ C
  legal : G ∈ D
  jobs : J ∈ D
  sched : F ∈ D
  fn : IsFunc omegaZ J F
  advance : ∀ R ∈ C, ∃ S ∈ C, pair R S ∈ G
  within : ∀ T ∈ J, T ⊆ G

theorem Setup.order (d : Setup D B C A G J F) (x : Play (Letter C)) (n : ℕ)
    (hn : turn n ≠ .second) :
    ∃ S ∈ C, Order omegaZ (natZ 0) (rounds .second) C A G J F (natZ n)
      (posZ (prefixAt x n)) S := by
  cases n with
  | zero => exact ⟨_,d.start,.inl ⟨rfl,rfl⟩⟩
  | succ n =>
    have odd : turn n ≠ .first := (next_turn n).mp (by cases k : turn (n+1) <;> simp_all)
    obtain ⟨T,ht,h⟩ := (isFunc_iff.mp d.fn).2.2 _ (natZ_in_omega (n/2))
    have k : ∃ S ∈ C, Comply C G T (x n).val S := by
      by_cases e : ∃ S ∈ C, pair (x n).val S ∈ T
      · obtain ⟨_,a,b⟩ := e
        exact ⟨_,a,d.within T ht b,fun _ => b⟩
      obtain ⟨_,a,b⟩ := d.advance _ (x n).property
      exact ⟨_,a,b,fun t => (e t).elim⟩
    obtain ⟨S,hS,r⟩ := k
    exact ⟨_,hS,.inr ⟨_,natZ_lt.mpr (Nat.lt_succ_self n),_,natZ_in_omega (n/2),
      _,(x n).property,_,ht,(succ_iff _ _).mpr rfl,odd_round odd,
      history_at _ (Nat.lt_succ_self n),h,r⟩⟩

theorem Setup.play (d : Setup D B C A G J F) (q : w.start.val ∈ B)
    (av : Available w B C) :
    ∃ y : Tape.Stream B C, playZ y ∈ D ∧ Respects w .second y ∧ Directed C A G J F (visible y) := by
  have m := d.zf
  let v := ![Weak.Device.rounds .second D,w.rule,omegaZ,natZ 0,rounds .second,C,A,G,J,F]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact Weak.Device.rounds_mem m _
    exact w.instructions
    exact m.omega_mem
    exact natZ_mem m _
    exact rounds_mem m _
    exact d.letters
    exact m.trans _ d.letters d.start
    exact d.legal
    exact d.jobs
    exact d.sched
  obtain ⟨y,hy,h⟩ := run m d.dc d.states d.letters q ⟨_,d.start⟩ (@drive_code) hv
  have step' (i : ℕ) : step drive D v w.start.val y i (y i).val := by
    apply h i
    have r := state_mem q y i
    by_cases e : turn i = .second
    · obtain ⟨z,hz,k⟩ := av (prefixAt (visible y) i) _ r
      exact ⟨z,hz,fun _ => ⟨_,m.ordered (posZ_internal m d.letters (prefixAt (visible y) i))
        (m.trans _ d.states r),rfl,k⟩,fun t => (t ((Weak.Device.round_iff m i).mpr e)).elim⟩
    · obtain ⟨_,a,b⟩ := d.order (visible y) i e
      exact ⟨_,pair_mem_prod.mpr ⟨r,a⟩,fun t => (e ((Weak.Device.round_iff m i).mp t)).elim,
        fun _ => ⟨_,a,rfl,b⟩⟩
  refine ⟨_,hy,?_,resolve_order d.fn ?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨_,_,rfl,k⟩ := (step' i).1 ((Weak.Device.round_iff m i).mpr h)
      exact k
    · intro h
      obtain ⟨_,_,k,_⟩ := (step' i).2 (fun a => h ((Weak.Device.round_iff m i).mp a))
      exact (pair_inj.mp ((entry y w.start.val i).symm.trans k)).1
  · intro i h
    obtain ⟨_,_,k,t⟩ := (step' i).2 (fun a => h ((Weak.Device.round_iff m i).mp a))
    obtain rfl := (pair_inj.mp ((entry y w.start.val i).symm.trans k)).2
    exact t

end Tuples

end
end UniversalDet.TA
