import Continuum.ShiftRule

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet
open UniversalDet.Stages (Series Data Background Table Over over_iff)
variable {S : Series} {φ : Form (Fin 1)} {P R Y t : Z}

theorem gap (h : Boundary i) : ¬ Boundary (i+1) ∧ ¬ Boundary (i+1+1) := by
  have a : i+1 < i+1+1 := lt_succ _
  have b : i+1+1 < i+1+1+1 := lt_succ _
  exact ⟨fun v => (boundary_le h v (lt_succ _)).not_gt (a.trans b),
    fun v => (boundary_le h v ((lt_succ _).trans a)).not_gt b⟩

theorem Ready.start (u : Ready φ M S i t (S i)) (e : Boundary i) :
    Chosen M S t i := by
  obtain ⟨H,c,r,s⟩ := u.history
  rcases (select_iff c.model c.height).mp s with ⟨_,_,q⟩|⟨_,_,q⟩|⟨j,h⟩
  · exact q
  · exact q
  rcases h with ⟨_,_,q⟩|⟨eq,_⟩|⟨_,_,q⟩
  · exact q
  · rw [Ordinal.toZFSet_injective eq] at e
    exact ((gap (i := 3*j) ⟨j,rfl⟩).2 e).elim
  exact q

theorem Ready.middle (u : Ready φ M S (3*j+1) t (S (3*j+1))) :
    (S (3*j+1)).γ = (S (3*j)).δ ∧ Chosen M S t (3*j+1) := by
  obtain ⟨H,c,r,s⟩ := u.history
  have k := (select_first c r rfl).mp s
  exact ⟨Ordinal.toZFSet_injective k.1,k.2⟩

theorem Ready.bit (u : Ready φ M S (3*j+1+1) t (S (3*j+1+1))) :
    (S (3*j+1+1)).γ = (S (3*j)).γ ∧
    (S (3*j+1+1)).δ = flag (Diagram.Bit M ι₁) (S (3*j+1)).δ := by
  obtain ⟨H,c,r,s⟩ := u.history
  have k := (select_second c r rfl).mp s
  exact ⟨Ordinal.toZFSet_injective k.1,Ordinal.toZFSet_injective k.2⟩

theorem Ready.next (u : Ready φ M S (3*(j+1)) t (S (3*(j+1)))) :
    (S (3*(j+1))).γ = (S (3*j+1)).δ := by
  obtain ⟨H,c,r,s⟩ := u.history
  exact Ordinal.toZFSet_injective ((select_third c r (next_block _).symm).mp s).1

def Before (φ : Form (Fin 1)) (M : Z) (S : Series) (i : Ord) (t : Z) :=
  ∀ j < i, Ready φ M S j t (S j)

theorem Before.pair (u : Before φ M S i t) (h : 3*j+1 < i) :
    Pair M S t (3*j) :=
  ⟨(u _ ((lt_succ _).trans h)).start ⟨_,rfl⟩,(u _ h).middle.2,(u _ h).middle.1⟩

theorem Before.triple (u : Before φ M S i t) (h : 3*j+1+1 < i) :
    Triple M S t (3*j) (Diagram.Bit M ι₁) :=
  ⟨u.pair ((lt_succ _).trans h),(u _ h).bit.1,(u _ h).bit.2⟩

theorem Before.le (u : Before φ M S i t) (l : j ≤ k) (h : k < i)
    (b : Boundary j ∨ Boundary k) : (S j).γ ≤ (S k).γ := by
  rcases l.eq_or_lt with rfl|w
  · exact le_rfl
  exact (u _ h).above j w b

end
end CanonicalContinuum.Flat.Shift
