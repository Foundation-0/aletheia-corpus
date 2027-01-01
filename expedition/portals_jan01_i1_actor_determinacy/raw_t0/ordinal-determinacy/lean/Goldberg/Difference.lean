import Goldberg.Columns

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

theorem wrong_bit (m : ModelsZF D) (h : DecideOn D A₀ p₀) (l : DecideOn D A₀ q₀) :
    On D A₀ fun x => ¬ (p₀ x ↔ q₀ x) := by
  apply On.iff (On.or m (On.and m h.1 l.2) (On.and m h.2 l.1))
  intro x _ _
  tauto

theorem unequal (m : ModelsZF D) (a : Positive D A₀) (h : ContinuousAt D A₀ f)
    (v : ContinuousAt D A₀ g) : On D A₀ fun x => f x ≠ g x := by
  have p := nonzero_index m a
  apply On.iff (some_number m (p₂ := fun x i => ¬ (i ∈ f x ↔ i ∈ g x))
    (wrong_bit m (read_digit m p (h.up m) (index_nat m))
      (read_digit m p (v.up m) (index_nat m))))
  intro x j r
  constructor
  · rintro ⟨i,_,q⟩ e
    exact q (by rw [e])
  intro e
  by_contra! z
  apply e
  ext i
  by_cases k : i ∈ omegaZ
  · exact z _ k
  exact iff_of_false (fun t => k ((mem_powers.mp (h.2.1 _ j r)).2 t))
    (fun t => k ((mem_powers.mp (v.2.1 _ j r)).2 t))

def Cross (D : Z) (p : Z → Z → Prop) := Project D p ∧ Project D fun x y => ¬ p x y

theorem Cross.pull (m : ModelsZF D) (h : Cross D p₂) (a : Positive D A₀)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun x => p₂ (f x) (g x) :=
  ⟨Project.restrict m a h.1 u v,Project.restrict m a h.2 u v⟩

theorem ContinuousAt.col_k (m : ModelsZF D) (h : ContinuousAt D A₀ f) (k : ℕ) :
    ContinuousAt D A₀ fun x => col D (natZ k) (f x) :=
  h.column m (nat_const m k)

theorem ContinuousAt.kid (m : ModelsZF D) (h : ContinuousAt D A₀ f)
    (u : ContinuousAt D A₀ g) {k : Z → Z} (i : NaturalAt D A₀ k) :
    ContinuousAt D A₀ fun x => Goldberg.kid D (f x) (k x ∈ g x) := by
  have r := h.col_k m 1
  have t := h.col_k m 2
  have b := u.1
  have c := i.1
  have y := r.1
  have z := t.1
  unfold ContinuousAt Goldberg.kid
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have a := h.1
    have e := col_fn m (natZ_mem m 1)
    have l := col_fn m (natZ_mem m 2)
    generalize col D (natZ 1) = α at e ⊢
    generalize col D (natZ 2) = β at l ⊢
    model
  · intro x j d
    split
    · exact r.2.1 _ j d
    exact t.2.1 _ j d
  intro x s j d l q n v
  have L := u.2.2 j d l q _ (i.2.1 _ j d)
  have V := i.2.2 j d l q
  have R := r.2.2 j d l q n v
  have T := t.2.2 j d l q n v
  refine ((L.both V).both (R.both T)).map ?_
  rintro w ⟨⟨e,a⟩,p,t⟩
  dsimp only at e p t ⊢
  rw [a,e]
  split <;> assumption

end
end VerificationMaster.Goldberg
