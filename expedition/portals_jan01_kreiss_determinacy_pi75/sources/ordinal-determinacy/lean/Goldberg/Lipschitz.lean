import Goldberg.Moves

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Stronger.Cone Boundary.ChoiceGame Companion
open Literature.Game
variable {σ : Strat} {α β : Seat} {f g : PlayNat} {n : ℕ}

def Lip (D F : Z) :=
  IsFunc (Cantor D) (Cantor D) F ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∀ i ∈ omegaZ,
    Prefix x y i → Prefix (ev F x) (ev F y) i

def Delayed (D F : Z) := ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∀ i ∈ omegaZ,
    Prefix x y i → (i ∈ ev F x ↔ i ∈ ev F y)

theorem graph_at {k' : ℕ} (m : ModelsZF D) (s : strategyZ σ ∈ D)
    (a : x ∈ Cantor D) (b : y ∈ Cantor D) (h : Prefix x y (natZ n))
    (l : playerIndex α k' < 2*n + lead α) :
    natZ k' ∈ ev (graph D α σ) x ↔ natZ k' ∈ ev (graph D α σ) y := by
  rw [(results m s α).2 _ a, (results m s α).2 _ b,output,output,
    side_nat,side_nat,at_play,at_play,match_digit m a b s α h _ l]

theorem graph_lip (m : ModelsZF D) (s : strategyZ σ ∈ D) (α : Seat) :
    Lip D (graph D α σ) := by
  refine ⟨(results m s α).1,?_⟩
  intro x a y b i h e j q
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  obtain ⟨k,l,rfl⟩ := natZ_cases q
  apply graph_at m s a b e
  cases α <;> simp only [playerIndex,lead] <;> omega

theorem graph_delay (m : ModelsZF D) (s : strategyZ σ ∈ D) :
    Delayed D (graph D .first σ) := by
  intro x a y b i h e
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  apply graph_at m s a b e
  simp [playerIndex,lead]

theorem dichotomy (m : ModelsZF D) (ad : AD D) {E : Z → Z → Prop} (e : Pred₂ D E) :
    (∃ F ∈ D, Lip D F ∧ Delayed D F ∧ ∀ y ∈ Cantor D, E (ev F y) y) ∨
    (∃ F ∈ D, Lip D F ∧ ∀ x ∈ Cantor D, ¬ E x (ev F x)) := by
  obtain ⟨R,d,_,v⟩ := Pullback.coded m (cantor_mem m) (cantor_mem m) e
  have p : Pred D (fun z => pair (side .first z) (side .second z) ∈ R) := by
    have l := side_fn m .first
    have r := side_fn m .second
    repeat' first | apply l.use | apply r.use | modelStep
  rcases determines m ad p with ⟨τ,b,g⟩|⟨τ,b,g⟩
  · left
    refine ⟨_,old m b .first,graph_lip m b .first,graph_delay m b,?_⟩
    intro y t
    obtain ⟨x,h,f⟩ := plays m t b .first
    have v := ((v _ _).mp (g _ ((follows m x).mpr h))).2.2
    rw [written m t (r := .second) f] at v
    rw [(results m b .first).2 _ t]
    exact v
  right
  refine ⟨_,old m b .second,graph_lip m b .second,?_⟩
  intro y t
  obtain ⟨x,h,f⟩ := plays m t b .second
  have v : ¬ E (side .first (playZ (Run D y .second τ))) (side .second (playZ (Run D y .second τ))) :=
    fun e' => g _ ((follows m x).mpr h) ((v _ _).mpr ⟨side_real m _ x,side_real m _ x,e'⟩)
  rw [written m t (r := .first) f] at v
  rw [(results m b .second).2 _ t]
  exact v

end
end VerificationMaster.Goldberg
