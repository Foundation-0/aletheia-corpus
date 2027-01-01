import Literature.LimitReal
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

def maps (D I L : Z) := (powers D (prod I L)).sep (IsFunc I L)
theorem maps_old (m : ModelsZF D) (i : I ∈ D) (l : L ∈ D) : maps D I L ∈ D :=
  Rel.sep m (m.power _ (m.product i l)) (by uniform)
theorem maps_iff : F ∈ maps D I L ↔ F ∈ D ∧ IsFunc I L F := by
  rw [maps,mem_sep,mem_powers]
  exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,v.2.1⟩,v.2⟩⟩

theorem pair_at (f : IsFunc I L F) (a : i ∈ I) : pair i (ev F i) ∈ F := by
  obtain ⟨y,_,e⟩ := (isFunc_iff.mp f).2.2 _ a
  rwa [ev_eq (isFunc_iff.mp f).2.1 e]

theorem entry_ev (h : Hull H Y) (g : F ∈ H) (b : i ∈ H) (f : IsFunc I L F) (a : i ∈ I) :
    ev F i ∈ H := h.entry g b (isFunc_iff.mp f).2.1 (pair_at f a)

def Matches (P F G I L A : Z) :=
  ∀ x ∈ A, ∃ i ∈ I, pair x i ∈ P ∧ ∃ j ∈ L, pair x j ∈ F ∧ pair i j ∈ G

def optionsAt (D U P I L F : Z) := (pos D U P).sep fun A =>
    ∃ G ∈ maps D I L, Matches P F G I L A

theorem read_iff (p : IsFunc (Cantor D) I P) (f : IsFunc (Cantor D) L F) (g : IsFunc I L G)
    (a : A ⊆ Cantor D) : Matches P F G I L A ↔ ∀ x ∈ A, ev F x = ev G (ev P x) := by
  constructor
  · intro t x z
    obtain ⟨_,_,e,_,_,b,c⟩ := t _ z
    rw [ev_eq (isFunc_iff.mp p).2.1 e,ev_eq (isFunc_iff.mp f).2.1 b,ev_eq (isFunc_iff.mp g).2.1 c]
  intro t x z
  exact ⟨_,value p (a z),pair_at p (a z),_,value f (a z),pair_at f (a z),by
    rw [t _ z]; exact pair_at g (value p (a z))⟩

theorem options_mem (m : ModelsZF D) (u : IsMeasure D I U) (p : P ∈ D)
    (f : F ∈ D) (l : L ∈ D) : optionsAt D U P I L F ∈ powers D (pos D U P) := by
  have k := dom u
  have g := maps_old m k l
  refine mem_powers.mpr ⟨Rel.sep m (pos_old m u.internal p) ?_,sep_subset⟩
  unfold Matches
  model

end Fusion

end
end UniversalDet.Literature
