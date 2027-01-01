import Goldberg.Number

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

theorem ContinuousAt.smaller (h : ContinuousAt D A₀ f)
    (b : ∀ x ∈ Cantor D, B₀ x → A₀ x) : ContinuousAt D B₀ f :=
  ⟨h.1,fun _ j t => h.2.1 _ j (b _ j t),
    fun j t l q => h.2.2 j (b _ j t) l (q.map fun _ e => ⟨e.1,b _ e.1 e.2⟩)⟩

theorem ContinuousAt.up (m : ModelsZF D) (h : ContinuousAt D A₀ f) :
    ContinuousAt D (indexed D A₀) (fun x => f (arg D x)) :=
  (h.shift m).smaller (fun _ _ e => e.1)

theorem nat_const (m : ModelsZF D) (n : ℕ) : NaturalAt D A₀ (fun _ => natZ n) :=
  ⟨Tm.const (natZ_mem m n),fun _ _ _ => natZ_in_omega n,fun _ _ _ _ => Soon.all fun _ => rfl⟩

theorem NaturalAt.succ (m : ModelsZF D) (h : NaturalAt D A₀ f) :
    NaturalAt D A₀ (fun x => insert (f x) (f x)) := by
  have b := h.1
  have z := m.empty
  unfold NaturalAt
  dsimp only
  refine ⟨by unfold Fn; dsimp only; uniform,?_,?_⟩
  · intro x j t
    obtain ⟨n,e⟩ := omegaZ_cases (h.2.1 _ j t)
    rw [← e,← natZ_step]
    exact natZ_in_omega _
  intro x s j t l q
  exact (h.2.2 j t l q).map fun _ e => by rw [e]

theorem ContinuousAt.column (m : ModelsZF D) (h : ContinuousAt D A₀ f) (i : NaturalAt D A₀ g) :
    ContinuousAt D A₀ (fun x => col D (g x) (f x)) := by
  have a := h.1
  have b := i.1
  have w := m.omega_mem
  have t := table_mem m
  refine ⟨by unfold col num; model,?_,?_⟩
  · intro x k u
    obtain ⟨n,e⟩ := omegaZ_cases (i.2.1 _ k u)
    dsimp only
    rw [← e]
    exact col_mem m n (h.2.1 _ k u)
  intro x s j r l q k v
  have c := h.2.2 j r l q _ (num_mem m (i.2.1 _ j r) v)
  exact (c.both (i.2.2 j r l q)).map fun _ e => by simp only [col,mem_sep,e.2,e.1]

theorem read_digit (m : ModelsZF D) (a : Positive D A₀) (h : ContinuousAt D A₀ f)
    (i : NaturalAt D A₀ g) : DecideOn D A₀ fun x => g x ∈ f x := by
  have b := h.1
  have c := i.1
  have e {x : Z} {s : ℕ → Z} (j : x ∈ Cantor D) (r : A₀ x) (l : RealLim s x)
      (q : Soon (fun n => s n ∈ Cantor D ∧ A₀ (s n))) :
      Soon fun n => g (s n) ∈ f (s n) ↔ g x ∈ f x :=
    ((h.2.2 j r l q _ (i.2.1 _ j r)).both (i.2.2 j r l q)).map fun _ v => by rw [v.2,v.1]
  constructor
  · apply local_test m a (by model)
    intro x s j r l q
    obtain ⟨_,u,v⟩ := (q.both (e j r l (q.map fun _ t => ⟨t.1,t.2.1⟩))).some
    exact v.mp u.2.2
  apply local_test m a (by model)
  intro x s j r l q
  obtain ⟨_,u,v⟩ := (q.both (e j r l (q.map fun _ t => ⟨t.1,t.2.1⟩))).some
  exact v.not.mp u.2.2

end
end VerificationMaster.Goldberg
