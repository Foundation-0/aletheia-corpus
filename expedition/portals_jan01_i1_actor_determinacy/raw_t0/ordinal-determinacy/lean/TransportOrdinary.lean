import SieveInventory
import TransportExterior

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


theorem ordinary_iff (m : ModelsZF W) (hx : X ∈ W) (ne : X.Nonempty) (t : Seat) :
    Sieve.ordinary (Sieve.inside W) X A (side t) ↔ Companion.Wins W X A t := by
  classical
  refine ⟨?_,ordinary_of m hx t⟩
  rintro ⟨σ,g,out,h⟩
  have e : Sieve.history (Sieve.inside W) X (side t) = Sieve.inside (onTurn W X t) :=
    funext fun _ => propext (onTurn_iff m hx t).symm
  rw [e] at g
  obtain ⟨hs,f⟩ := maps_iff.mp (show Sieve.maps (Sieve.inside W) σ (onTurn W X t) X from ⟨g,out⟩)
  have hw : σ ∈ W := hs
  obtain ⟨y,hy⟩ := ne
  have yW := m.trans _ hx hy
  have old := onTurn_mem m hx t
  let q (i : Z) := if i ∈ onTurn W X t then ev σ i else y
  have k (l : List (Letter X)) : q (posZ l) ∈ X := by
    unfold q
    split
    · exact value f (by assumption)
    · exact hy
  let s : Strategy (Letter X) := fun l => ⟨_,k l⟩
  have eq : strategyZ s = graphOn (Companion.Positions W X) q := by
    ext p
    rw [strategyZ,mem_range,mem_graphOn]
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨_,Companion.position m hx l,rfl⟩
    · rintro ⟨i,a,rfl⟩
      obtain ⟨l,rfl⟩ := Companion.as_list a
      exact ⟨l,rfl⟩
  refine ⟨s,by change strategyZ s ∈ W; rw [eq]; exact graph_mem m (Companion.positions_in m hx) (by unfold q; model),?_⟩
  intro z hz p
  have r : Sieve.awarded (side t) A (playZ z) := by
    apply h _ ((play_iff m).mpr ⟨hz,z,rfl⟩)
    intro i a u l turnAt v
    obtain ⟨n,rfl,rfl⟩ := seq_pair l
    obtain rfl := (restrict_play m hx z n).mp v
    have hn := (turn_iff t n).mp turnAt
    have u := (pos_turn_iff m hx t (prefixAt z n)).mpr (by simpa [prefixAt] using hn)
    have b : (z n).val = q (posZ (prefixAt z n)) := congrArg Subtype.val (p n hn)
    rw [b,show q (posZ (prefixAt z n)) = _ from ite_eq_left u]
    exact at_iff.mpr (entry f u)
  cases t <;> exact (outcome_iff _).mp r

theorem ad_iff (m : ModelsZF W) : Sieve.AD (Sieve.inside W) ↔ Boundary.AD W := by
  constructor
  · intro a A p
    have ne : omegaZ.Nonempty := ⟨_,natZ_in_omega 0⟩
    obtain ⟨s,g⟩ := a _ _ (omega_iff.mpr ⟨m.omega_mem,rfl⟩) ((game_iff m).mpr ⟨m.omega_mem,ne,p⟩)
    obtain ⟨t,rfl⟩ := side_cases s
    have k := (ordinary_iff m m.omega_mem ne t).mp g
    cases t
    · exact Or.inl k
    · exact Or.inr k
  · intro a n A h p
    obtain ⟨_,rfl⟩ := omega_iff.mp h
    exact ordinaryWinner m m.omega_mem (a A ((game_iff m).mp p).2.2)


end
end SieveTransport
