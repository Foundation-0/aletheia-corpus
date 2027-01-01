import SieveInventory
import TransportSpace

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary
variable {κ η ζ : Ord}

theorem function_eq (h : IsFunc X Y f) : f = graphOn X (ev f) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,j,_,rfl⟩ := mem_prod.mp (h.1 hp)
    exact pair_graphOn.mpr ⟨hi,(ev_eq (isFunc_iff.mp h).2.1 hp).symm⟩
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_graphOn.mp hp
    exact entry h hi

theorem fullRank (h : Sieve.cumulative ambient κ.toZFSet X) : X = vonNeumann κ := by
  obtain ⟨_,_,G,g,hG,rows⟩ := h
  have data (a b : Z) (e : Sieve.atGraph G a b) : Sieve.leOrd a κ.toZFSet := by
    obtain ⟨p,hp,v⟩ := e
    obtain ⟨i,j,hi,q⟩ := g.2.1 _ hp
    exact (pair_inj.mp ((pair_iff.mp q).symm.trans (pair_iff.mp v))).1 ▸ hi
  have key (i : Ord) (t : Z) (e : Sieve.atGraph G i.toZFSet t) : t = vonNeumann i := by
    induction i using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop))
      generalizing t with
    | h i ih =>
      ext z
      rw [rows _ _ e z,mem_vonNeumann]
      constructor
      · rintro ⟨_,j,Y,hj,r,s⟩
        obtain ⟨l,hl,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
        rw [ih l hl Y r] at s
        exact lt_of_le_of_lt (rank_le_iff.mpr (fun y hy => mem_vonNeumann.mp (s _ hy))) hl
      · intro hz
        have j := Ordinal.toZFSet_mem_toZFSet_iff.mpr hz
        have l : i ≤ κ := by
          rcases data _ _ e with u|u
          · exact (Ordinal.toZFSet_injective u).le
          · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp u).le
        obtain ⟨Y,u,_⟩ := g.2.2 z.rank.toZFSet
          (Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hz.trans_le l)))
        refine ⟨trivial,_,Y,j,u,?_⟩
        rw [ih z.rank hz Y u]
        exact fun y hy => mem_vonNeumann.mpr (rank_lt_of_mem hy)
  exact key κ _ hG

theorem fullJump {A : Z} (h : Sieve.jump ambient (Sieve.inside A)
    κ.toZFSet η.toZFSet ζ.toZFSet) :
    ∃ j : Z → Z, Elementary (· ∈ A) (vonNeumann η) (vonNeumann ζ) j ∧ MovesPast j κ η := by
  obtain ⟨X,Y,F,t,hx,hy,e,f,g,l⟩ := h
  obtain rfl := fullRank hx
  obtain rfl := fullRank hy
  let q := ev F
  have eq : F = graphOn (vonNeumann η) q := function_eq (maps_iff.mp e.1).2
  rw [eq] at e f g
  refine ⟨q,elementary_graph e,fun a ha => ?_,?_⟩
  · exact (pair_graphOn.mp (at_iff.mp (f _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)))).2.symm
  · exact (pair_graphOn.mp (at_iff.mp g)).2 ▸ l

open UniversalDet.Standard
theorem fromVP (h : Sieve.Vopenka ambient κ.toZFSet) : Vopenka κ.cof := by
  obtain ⟨s,X,hx,all⟩ := h
  have a := inacc s
  have eq := reg s.2.1
  obtain rfl := fullRank hx
  apply structure_iff.mp
  apply (proposition7 a).mpr
  intro A hA
  rw [eq] at hA
  obtain ⟨k,hk,_,every⟩ := all A trivial (fun _ h => hA h)
  obtain ⟨δ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  have step (η : Ord) (u : δ < η) (v : η < κ) :
      ∃ ζ < κ, ∃ q, Elementary (· ∈ A) (vonNeumann η) (vonNeumann ζ) q ∧ MovesPast q δ η := by
    obtain ⟨b,hb,t⟩ := every _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr v)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr u)
    obtain ⟨ζ,z,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact ⟨ζ,z,fullJump t⟩
  obtain ⟨η,r,u,lim⟩ := Limit.limit_above a (l.trans_eq eq.symm)
  obtain ⟨ζ,_,q,e,j⟩ := step η u (r.trans_eq eq)
  have pe := pure_map (actual_embedding.mpr e)
  have move : MovesPast q δ δ := by
    have o := Iteration.maps_ordinal pe (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
      (ord_mem u) (isOrdinal_toZFSet _)
    exact ⟨j.1,o.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr u) j.2⟩
  have c : δ.card.ord = δ := RankMap.initial pe lim u move
  refine ⟨δ.card,(predicate_iff a).mpr ?_⟩
  rw [c,eq]
  exact ⟨l,c,step⟩

theorem hypothesis (h : Sieve.initial ambient) : ∃ Ω, Vopenka Ω := by
  obtain ⟨_,a,u⟩ := h
  obtain ⟨κ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp u.1.1.1.1).2
  exact ⟨_,fromVP u⟩

theorem main : Sieve.A ambient := by
  intro h
  obtain ⟨Ω,v⟩ := hypothesis h
  exact headlineA v

end
end SieveTransport
