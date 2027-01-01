import Literature.Minimal
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


def event (D K F i n : Z) :=
  comparisonSet D K (ev (ev F (insert n n)) i) (ev (ev F n) i)

theorem eval_event {p : Play (Letter X)} (n : ℕ) :
    event D K (playZ p) i (natZ n) =
      comparisonSet D K (ev (p (n+1)).val i) (ev (p n).val i) := by
  have e (l : ℕ) : ev (playZ p) (natZ l) = (p l).val :=
    ev_eq (isFunc_iff.mp (play_isFunc p)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  rw [event,← natZ_step,e,e]

theorem no_path (m : ModelsZF D) (dc : DC D) (o : K.IsOrdinal) (u : IsMeasure D K U)
    (y : ∀ F ∈ Y, Family D K K F) : NoPath D Y (steps D K U Y) := by
  intro p old w
  have k := dom u
  have q := quasi_mem m (m.power _ k)
  have r : traces D K ∈ D := countable_in m (m.power _ k)
  have z := AE.count m u (omega_small m (X := omegaZ) (fun _ a => a))
    (P := fun n i => event D K (playZ p) i n ∈ quasi D (powers D K)) (by
      unfold event comparisonSet earlier Least Hits
      uniform) (by
        intro n hn
        obtain ⟨n,rfl⟩ := omegaZ_cases hn
        simp only [eval_event]
        exact (step_iff.mp (w n)).2.2)
  obtain ⟨i,a,t⟩ := z.get u
  have l := m.trans _ k a
  have g : Fn D (event D K (playZ p) i) := by
    unfold event comparisonSet earlier Least Hits
    uniform
  have b := im_count m (omega_small m (X := omegaZ) (fun _ a => a)) g
  have e : im omegaZ (event D K (playZ p) i) ∈ traces D (traces D K) := by
    apply small_mono b
    intro A h
    obtain ⟨j,j',rfl⟩ := im_iff.mp h
    exact (mem_sep.mp (t _ j')).1
  obtain ⟨s,c,d⟩ := quasi_tests m dc (m.power _ k) _ e
  have ls (n : ℕ) := least_exists m o ((y _ (p n).property).atIndex a) c
  obtain ⟨b,hb⟩ := ls 0
  obtain ⟨x,⟨n,x'⟩,min⟩ := ZFSet.mem_wf.has_min
    {x | ∃ n : ℕ, Least K (ev (p n).val i) s x} ⟨_,0,hb⟩
  obtain ⟨y,v⟩ := ls (n+1)
  have l := d _ (im_iff.mpr ⟨_,natZ_in_omega n,rfl⟩) (t _ (natZ_in_omega n))
  rw [eval_event] at l
  exact min _ ⟨_,v⟩ ((earlier_iff o v x').mp (mem_sep.mp l).2)

theorem minimal (m : ModelsZF D) (dc : DC D) (o : K.IsOrdinal) (u : IsMeasure D K U)
    (v : IsMeasure D K V) :
    ∃ F, Represents D K U V F ∧ ∀ G, Represents D K U V G → ¬ Drops D K U F G := by
  by_contra! bad
  have t (x) (b : x ∈ choices D K U V) :
      ∃ y ∈ choices D K U V, pair x y ∈ steps D K U (choices D K U V) := by
    obtain ⟨y,e,l⟩ := bad x (choice_iff.mp b)
    exact ⟨_,choice_iff.mpr e,step_iff.mpr ⟨b,choice_iff.mpr e,l⟩⟩
  have y := choices_old m u v
  obtain ⟨a,b⟩ := exists_choice m u v
  obtain ⟨p,r,_,w⟩ := dc _ y _ (steps_old m u y) t ⟨a,b⟩
  exact no_path m dc o u (Y := choices D K U V) (fun _ e => (choice_iff.mp e).1) p r w

end ComparisonStep

end
end UniversalDet.Literature
