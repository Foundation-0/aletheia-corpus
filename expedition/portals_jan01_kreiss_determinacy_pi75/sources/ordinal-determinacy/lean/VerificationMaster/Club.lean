import VerificationMaster.FromSmall
import TransportCardinal

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

theorem small_iff (m : ModelsZF M) (hx : X ∈ M) :
    Sieve.countable (Sieve.inside M) x ∧ Sieve.sub x X ↔ x ∈ CountableIn M X :=
  ((ct_iff m hx).mpr (rfl : CountableIn M X = _)).2 x |>.symm

theorem graph_at {v : ℕ → Z} (a : Sieve.atGraph (seqZ v) x y) :
    ∃ n, x = natZ n ∧ v n = y := by
  obtain ⟨n,h⟩ := mem_range.mp (at_iff.mp a)
  exact ⟨n,(pair_inj.mp h).1.symm,(pair_inj.mp h).2⟩

theorem seq_union {v : ℕ → Z} :
    Sieve.collect (⋃₀ (ZFSet.range v)) (fun x =>
      ∃ i s, Sieve.atGraph (seqZ v) i s ∧ x ∈ s) := by
  intro x
  rw [mem_sUnion]
  constructor
  · rintro ⟨s,h,a⟩
    obtain ⟨i,rfl⟩ := mem_range.mp h
    exact ⟨_,_,at_iff.mpr ((seqZ_apply _ i _).mpr rfl),a⟩
  rintro ⟨i,s,h,a⟩
  obtain ⟨n,_,rfl⟩ := graph_at h
  exact ⟨_,mem_range.mpr ⟨n,rfl⟩,a⟩

theorem club_iff (m : ModelsZF M) (hx : X ∈ M) :
    Sieve.club (Sieve.inside M) X C ↔ ClosedUnbounded M X C := by
  constructor
  · rintro ⟨h,s,u,k⟩
    refine ⟨h,fun _ p => (small_iff m hx).mp (s _ p).symm,?_,?_⟩
    · intro a t
      obtain ⟨b,p⟩ := (small_iff m hx).mpr t
      obtain ⟨y,w,z⟩ := u _ p b
      exact ⟨_,w,z⟩
    intro v a b inc
    have l : Monotone v := monotone_nat_of_le_succ inc
    obtain ⟨z,hz,eq⟩ := k _ ((seq_iff m _).mpr ⟨a,v,rfl,b⟩) (by
      intro i j s t lt u w
      obtain ⟨i,rfl,rfl⟩ := graph_at u
      obtain ⟨j,rfl,rfl⟩ := graph_at w
      exact l (natZ_lt.mp lt).le)
    rwa [show ⋃₀ (ZFSet.range v) = z from ZFSet.ext fun x => (seq_union x).trans (eq x).symm]
  intro h
  refine ⟨h.member,fun _ p => ((small_iff m hx).mpr (h.domain p)).symm,?_,?_⟩
  · intro a s t
    obtain ⟨y,b,c⟩ := h.cofinal a ((small_iff m hx).mp ⟨t,s⟩)
    exact ⟨_,b,c⟩
  intro F p k
  obtain ⟨a,v,rfl,b⟩ := (seq_iff m _).mp p
  refine ⟨_,h.closed _ a b ?_,seq_union⟩
  intro n
  exact k _ _ _ _ (natZ_lt.mpr (Nat.lt_succ_self n)) (at_iff.mpr ((seqZ_apply _ _ _).mpr rfl))
    (at_iff.mpr ((seqZ_apply _ _ _).mpr rfl))

end
end VerificationMaster.GH
