import SieveInventory
import TransportLabels

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Descriptive Foundations ExteriorHigh
variable {K : Z} {χ : Ord}

theorem seq_pair {g : ℕ → Z} (p : Sieve.atGraph (seqZ g) i B) :
    ∃ n, i = natZ n ∧ B = g n := by
  obtain ⟨n,h⟩ := mem_range.mp (at_iff.mp p)
  exact ⟨n,(pair_inj.mp h).1.symm,(pair_inj.mp h).2.symm⟩

theorem wf_iff (m : ModelsZF W) (hx : X ∈ W) (hk : K ∈ W)
    (μ : List (Letter X) → Z) (x : Play (Letter X)) :
    Sieve.towerWF (Sieve.inside W) K (labels μ) (playZ x) ↔
      WellFoundedTower W K (fun i => μ (prefixAt x i)) := by
  constructor
  · intro h g hg k
    have old (n : ℕ) : g n ∈ W := by
      have t := m.trans _ hg ((seqZ_apply g n _).mpr rfl)
      exact m.trans _ (m.union _ t) (mem_sUnion_of_mem (by simp : g n ∈ ({natZ n,g n} : Z))
        (by simp [pair] : ({natZ n,g n} : Z) ∈ pair (natZ n) (g n)))
    have s := (seq_iff m (Sieve.inside W)).mpr ⟨hg,g,rfl,old⟩
    have p : ∀ i B, Sieve.atGraph (seqZ g) i B →
        ∃ a U, Sieve.restricts (Sieve.inside W) (playZ x) i a ∧
          Sieve.atGraph (labels μ) a U ∧ B ∈ U := by
      intro i B u
      obtain ⟨n,rfl,rfl⟩ := seq_pair u
      exact ⟨_,_,(restrict_play m hx x n).mpr rfl,label_iff.mpr rfl,k n⟩
    obtain ⟨y,u,t⟩ := h _ s p
    obtain ⟨hy,v,rfl⟩ := (play_iff m).mp u
    refine ⟨v,hy,fun n => ?_⟩
    obtain ⟨a,ha,r⟩ := t _ _ (at_iff.mpr ((seqZ_apply g n _).mpr rfl))
    exact (restrict_play m hk v n).mp r ▸ ha
  · intro h f u p
    obtain ⟨hf,g,rfl,_⟩ := (seq_iff m _).mp u
    have e (n : ℕ) : g n ∈ μ (prefixAt x n) := by
      obtain ⟨a,U,r,k,t⟩ := p _ _ (at_iff.mpr ((seqZ_apply g n _).mpr rfl))
      obtain rfl := (restrict_play m hx x n).mp r
      exact label_iff.mp k ▸ t
    obtain ⟨v,hv,l⟩ := h g hf e
    refine ⟨_,(play_iff m).mpr ⟨hv,v,rfl⟩,?_⟩
    intro i B t
    obtain ⟨n,rfl,rfl⟩ := seq_pair t
    exact ⟨_,l n,(restrict_play m hk v n).mpr rfl⟩

theorem homogeneous (m : ModelsZF W) (hx : X ∈ W) (hc : χ.toZFSet ∈ W)
    (h : Homogeneous W X A χ) : Sieve.homogeneous (Sieve.inside W) X A χ.toZFSet := by
  obtain ⟨K,μ,s,w,t,ht,e,p⟩ := h
  have hk := s.support
  refine ⟨K,_,_,hk,tree_in m hx hk ht,label_graph m hx hc s,?_,?_⟩
  · intro i U a
    obtain ⟨l,rfl,rfl⟩ := label_cases a
    obtain ⟨B,b,r⟩ := e l
    exact ⟨B,b,fun _ u => at_iff.mpr (r _ u)⟩
  · intro y u
    obtain ⟨hy,x,rfl⟩ := (play_iff m).mp u
    exact ⟨(path_iff m hx hk t x).trans (p x hy),(wf_iff m hx hk μ x).trans (w x hy)⟩

open Limit.Packing
theorem high (m : ModelsZF W) (hx : X ∈ W) (h : ArbitrarilyHigh W X A) :
    Sieve.properClass (Sieve.inside W) (fun k => Sieve.cardinal (Sieve.inside W) k ∧
      Sieve.homogeneous (Sieve.inside W) X A k) := by
  intro a t
  obtain ⟨ha,o⟩ := ord_iff.mp t
  obtain ⟨α,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
  have y : (max α Ordinal.omega0).toZFSet ∈ W := by
    rcases le_total α Ordinal.omega0 with e|e
    · rw [max_eq_right e]; exact m.omega_mem
    · rw [max_eq_left e]; exact ha
  obtain ⟨κ,l⟩ := next_exists m y
  have c := l.initial m y
  have k := l.above m y
  exact ⟨_,(card c).1,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt k),card c,
    homogeneous m hx c.1 (h _ c ((le_max_right _ _).trans k.le))⟩


end
end SieveTransport
