import SieveInventory
import TransportReverse

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


variable {D : Z}

theorem determined_iff (m : ModelsZF W) (hx : X ∈ W) (ne : X.Nonempty) :
    Sieve.determined (Sieve.inside W) X A ↔ WinnerIn W X A := by
  refine ⟨?_,ordinaryWinner m hx⟩
  rintro ⟨s,e⟩
  obtain ⟨t,rfl⟩ := side_cases s
  have k := (ordinary_iff m hx ne t).mp e
  cases t
  · exact Or.inl k
  · exact Or.inr k

theorem universal_iff (m : ModelsZF W) :
    Sieve.ordinalGames (Sieve.inside W) (Sieve.OD (Sieve.inside W)) ↔ UniversalOD W := by
  constructor
  · intro h l t p A g a
    have n : l.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr p⟩
    exact (determined_iff m t n).mp (h _ A (ord_iff.mpr ⟨t,isOrdinal_toZFSet _⟩)
      ((game_iff m).mpr ⟨t,n,g⟩) (od_iff.mpr a))
  · intro h X A o g a
    obtain ⟨_,v⟩ := ord_iff.mp o
    obtain ⟨l,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp v
    obtain ⟨t,⟨x,e⟩,p⟩ := (game_iff m).mp g
    obtain ⟨i,k,_⟩ := Ordinal.mem_toZFSet_iff.mp e
    exact ordinaryWinner m t (h l t (lt_of_le_of_lt bot_le k) _ p (od_iff.mp a))

/-- Arbitrary finite occurrences of a single sequence among ordinal parameters.
    This is the argument list of Unified.SequenceGames. -/
def ordinalTuple (W A : Z) :=
  A ∈ W ∧ ∃ s : ℕ → Z, seqZ s ∈ W ∧ (∀ j, s j ∈ W ∧ (s j).IsOrdinal) ∧
    ∃ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z), InModel W v ∧
      (∀ i, (v i).IsOrdinal ∨ v i = seqZ s) ∧
      ∀ x ∈ W, Holds W p (bindVar x v) ↔ x = A

theorem odseq_iff (m : ModelsZF W) :
    Sieve.ODseq (Sieve.inside W) A ↔ ordinalTuple W A := by
  classical
  constructor
  · rintro ⟨q,a,k,o,t,u,p,e⟩
    obtain ⟨hs,s,rfl,r⟩ := (seq_iff m _).mp k
    refine ⟨t,s,hs,fun _ => ord_iff.mp (r _),_,translate p (up (List.finRange (seqZ s::a).length)),
      (seqZ s::a).get,(enum_params _ _).mp u,?_,fun x h => (out1 p _ x).trans (e x h)⟩
    intro i
    rcases List.mem_cons.mp (List.get_mem (seqZ s::a) i) with d | d
    · exact Or.inr d
    · exact Or.inl (ord_iff.mp (o _ d)).2
  · rintro ⟨t,s,hs,r,n,p,v,u,h,e⟩
    let b (i : Fin n) := if v i = seqZ s then ∅ else v i
    have ord (i : Fin n) : Sieve.ordinal (Sieve.inside W) (b i) := by
      unfold b
      split
      · exact ord_iff.mpr ⟨m.empty,by simp⟩
      · exact ord_iff.mpr ⟨u i,(h i).resolve_right (by assumption)⟩
    let f (i : Fin n) := if v i = seqZ s then 0 else i.val+1
    have hit (i : Fin n) : (seqZ s::List.ofFn b)[f i]? = some (v i) := by
      unfold f
      split
      · rename_i h
        simp [h]
      · rename_i h
        simp [b, h]
    refine ⟨seqZ s,List.ofFn b,(seq_iff m _).mpr ⟨hs,s,rfl,fun _ => ord_iff.mpr (r _)⟩,
      (ofFn_params b _).mpr ord,t,?_,encode p (shift f),?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|a
      · exact hs
      · exact ((ofFn_params b _).mpr ord x a).1
    · intro x hx
      apply Iff.trans _ (e x hx)
      apply sat_encode
      rintro (_|i)
      · rfl
      · exact hit i

theorem sequence_iff (m : ModelsZF W) (d : ModelsZF D) (s : D ⊆ W) :
    Unified.SequenceGames D W ↔
    Sieve.listClosure (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.allWinners (Sieve.inside W) (Sieve.inside D) ∧
    Sieve.payoffClosure (Sieve.inside W) (Sieve.inside D) (Sieve.ODseq (Sieve.inside W)) ∧
    Sieve.ordinalGames (Sieve.inside W) (Sieve.ODseq (Sieve.inside W)) := by
  constructor
  · rintro ⟨l,t,b⟩
    have both (X A : Z) (o : Sieve.ordinal (Sieve.inside W) X)
        (g : Sieve.game (Sieve.inside W) X A) (a : Sieve.ODseq (Sieve.inside W) A) :
        A ∈ D ∧ Sieve.determined (Sieve.inside W) X A := by
      obtain ⟨i,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp o).2
      obtain ⟨hi,⟨x,hx⟩,y⟩ := (game_iff m).mp g
      obtain ⟨_,k,_⟩ := Ordinal.mem_toZFSet_iff.mp hx
      obtain ⟨_,q,h,r,n,p,v,hv,u,e⟩ := (odseq_iff m).mp a
      obtain ⟨f,z⟩ := b i hi (lt_of_le_of_lt bot_le k) A y q h r n p v hv u e
      exact ⟨f,ordinaryWinner m hi z⟩
    refine ⟨?_,?_,fun _ _ o g a => (both _ _ o g a).1,fun _ _ o g a => (both _ _ o g a).2⟩
    · intro x a
      obtain ⟨h,q,rfl,r⟩ := (seq_iff m _).mp a
      exact l q h r
    · intro X A g i v
      obtain ⟨hx,n,p⟩ := (game_iff d).mp g
      obtain ⟨i,rfl⟩ := side_cases i
      exact ordinary_of m (s hx) i (t _ hx n _ p i ((referee_iff d hx n i).mp v))
  · rintro ⟨l,t,u,b⟩
    refine ⟨fun q h r => l _ ((seq_iff m _).mpr ⟨h,q,rfl,r⟩),?_,?_⟩
    · intro X h n A g i e
      exact (ordinary_iff m (s h) n i).mp
        (t X A ((game_iff d).mpr ⟨h,n,g⟩) _ ((referee_iff d h n i).mpr e))
    · intro i hi k A y q h r n p v hv f e
      have o := (ord_iff (M := Sieve.inside W)).mpr ⟨hi,isOrdinal_toZFSet i⟩
      have ne : i.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr k⟩
      have g := (game_iff m).mpr ⟨hi,ne,y⟩
      have a := (odseq_iff m).mpr ⟨y.1,q,h,r,n,p,v,hv,f,e⟩
      exact ⟨u _ _ o g a,(determined_iff m hi ne).mp (b _ _ o g a)⟩

end
end SieveTransport
