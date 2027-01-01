import SmallRange.TupleBits

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/-- Read a tuple as a real. Column i begins with the presence bit and
continues with the bits of its entry, so trailing empty reals count. -/
def tupleOp : OrdinalDefinition.Operation := fun M w C X _ G =>
  IsFunc X C G ∧ ∃ z ∈ w, (∀ l ∈ z, ¬ l = l) ∧
    ∀ s ∈ X, ∀ r ∈ C, pair s r ∈ G → ∀ k ∈ w, (k ∈ r ↔ Bits.Bit M w C z s k)

theorem tuple_code : OrdinalDefinition.Code tupleOp := by
  intro ι w c x y g
  unfold tupleOp
  apply Expressible.conj (Expressible.mapping _ _ _)
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.boundedAll
  exact Expressible.iff (Expressible.member _ _) (Bits.bit_code _ _ _ _ _)

theorem tuple_exact {G : Z} (e : tupleOp D omegaZ (Cantor D) X X G) :
    G = graphOn X (Bits.word D) := by
  obtain ⟨m,z,_,a,r⟩ := e
  have zz : z = natZ 0 := by
    have t : z = ∅ :=
      ZFSet.ext fun _ => ⟨fun h => (a _ h rfl).elim,fun h => (notMem_empty _ h).elim⟩
    simpa [natZ] using t
  subst z
  have u (s : Z) (h : s ∈ X) : ev G s = Bits.word D s := by
    have c := value m h
    ext k
    rw [Bits.word,mem_sep]
    have q := r _ h _ c (entry m h)
    exact ⟨fun j => ⟨(mem_powers.mp c).2 j,(q _ ((mem_powers.mp c).2 j)).mp j⟩,
      fun j => (q _ j.1).mpr j.2⟩
  ext p
  constructor
  · intro h
    obtain ⟨s,b,y,_,rfl⟩ := mem_prod.mp (m.1 h)
    exact pair_graphOn.mpr ⟨b,(ev_eq (isFunc_iff.mp m).2.1 h).symm.trans (u s b)⟩
  intro h
  obtain ⟨s,b,rfl⟩ := mem_graphOn.mp h
  rw [←u s b]
  exact entry m b

theorem tuple_injection (d : ModelsZF D) (h : X ∈ D) (q : ∀ s ∈ X, Tuple D s) :
    ∃ G ∈ D, OrdinalDefinition.only tupleOp D omegaZ (Cantor D) X X G ∧
      IsFunc X (Cantor D) G ∧ Boundary.Injects X (Cantor D) G := by
  have b (s) (j : s ∈ X) := Bits.word_mem d (d.trans _ h j)
  have m := graph_fn b
  refine ⟨_,graph_mem d h (Bits.word_fn d),⟨⟨m,_,natZ_in_omega 0,?_,?_⟩,
    fun _ _ r => tuple_exact r⟩,m,fun _ j => value m j,?_⟩
  · simp [natZ]
  · intro s _ y _ e k l
    rw [(pair_graphOn.mp e).2,Bits.word,mem_sep,and_iff_right l]
  intro s a t c e
  rw [ev_graph a,ev_graph c] at e
  exact ZFSet.ext fun p => ⟨fun z => Bits.recover_sub d (q _ a) (q _ c) e z,
    fun z => Bits.recover_sub d (q _ c) (q _ a) e.symm z⟩

theorem Bits.cross (d : ModelsZF D) (h : ModelsZF H) (a : s ∈ H) :
    Bits.word D s ⊆ Bits.word H s := by
  intro k b
  obtain ⟨l,i,c,y,u,p,j,t,q,v⟩ := mem_sep.mp b
  have r : y ∈ Cantor H :=
    mem_powers.mpr ⟨snd_in h.trans (h.trans _ a p),(mem_powers.mp u).2⟩
  have e : num D i j = num H i j := by
    obtain ⟨m,rfl⟩ := omegaZ_cases c
    obtain ⟨n,rfl⟩ := omegaZ_cases t
    rw [num_eq d,num_eq h]
  rw [(Bits.index_iff d c t).mp q,e]
  exact (Bits.word_iff h c t).mpr ⟨_,r,p,v⟩

/-- Absolute even for common domains containing more than tuples. -/
theorem tuple_absolute {G J : Z} (d : ModelsZF D) (h : ModelsZF H)
    (a : X ∈ D) (b : X ∈ H) (g : tupleOp D omegaZ (Cantor D) X X G)
    (j : tupleOp H omegaZ (Cantor H) X X J) : G = J := by
  have eq (s) (l : s ∈ X) : Bits.word D s = Bits.word H s :=
    ZFSet.ext fun _ => ⟨fun t => Bits.cross d h (h.trans _ b l) t,
      fun t => Bits.cross h d (d.trans _ a l) t⟩
  rw [tuple_exact g,tuple_exact j]
  ext p
  rw [mem_graphOn,mem_graphOn]
  exact exists_congr fun s => and_congr_right fun l => by rw [eq s l]

end
end VerificationMaster.SmallRange.Prefix
