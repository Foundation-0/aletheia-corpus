import UniversalDet.IterationRank

/-! Restriction of the internal rank embedding to each required
source ordinal. The target is computed from its lifted image. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {M N W G H : Z} {a b κ η : Ord} {F : UniformForcing} {j : Z → Z}

theorem rank_below (w : Z) {i h : Ord} (le : i ≤ h) :
    rankIn (rankIn w h) i = rankIn w i := by
  ext x
  simp only [rankIn_iff]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.trans_le le⟩,e.2⟩⟩

theorem restrict_witness (m : ModelsZF W) (source : ModelsZF (rankIn W a))
    (hh : η.toZFSet ∈ rankIn W a)
    (hg : graphOn (rankIn W a) j ∈ W)
    (e : Elementary (fun _ => False) (rankIn W a) (rankIn W b) j)
    (jump : MovesPast j κ η) :
    ∃ (ζ : Ord) (l : Z → Z), ζ.toZFSet ∈ W ∧ graphOn (rankIn W η) l ∈ W ∧
      Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) l ∧ MovesPast l κ η := by
  have ha : η < a := (Ordinal.rank_toZFSet η).symm.trans_lt (rankIn_iff.mp hh).2
  have hb := rankIn_iff.mp (e.maps hh)
  have emb := rank_restrict e source (rankIn_trans m.trans b) hh
  rw [rank_below W ha.le,rank_below W hb.2.le] at emb
  refine ⟨_,j,m.rankOrdinal hb.1,m.restrictGraph hg
    (m.rank_mem (rankIn_iff.mp hh).1) ?_,emb,jump⟩
  intro x hx
  obtain ⟨inW,lt⟩ := rankIn_iff.mp hx
  exact rankIn_iff.mpr ⟨inW,lt.trans ha⟩

/-- A single tagged ground embedding yields the full witness required at
η in the definition of extendibility. The filter in the target can have
been moved from the original generic by an internal automorphism. -/
theorem LiftData.witness (d : LiftData F M N (rankIn W a) (rankIn W b) G H j)
    (m : ModelsZF W) (source : ModelsZF (rankIn W a)) (ground : ModelsZF M)
    (target : N.IsTransitive) (hM : M ∈ W) (hN : N ∈ W)
    (ha : a.toZFSet ∈ W) (hb : b.toZFSet ∈ W) (hg : G ∈ W) (hh : H ∈ W)
    (ne : G.Nonempty) (hj : graphOn M j ∈ W) (hk : κ.toZFSet ∈ M)
    (hi : η.toZFSet ∈ rankIn W a) (jump : MovesPast j κ η) :
    ∃ (ζ : Ord) (l : Z → Z), ζ.toZFSet ∈ W ∧ graphOn (rankIn W η) l ∈ W ∧
      Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) l ∧ MovesPast l κ η := by
  obtain ⟨l,g,e,h⟩ := d.internal m ground.trans target source.trans (rankIn_trans m.trans b)
    hM hN (m.rank_mem ha) (m.rank_mem hb) hj hg hh
  exact restrict_witness m source hi g e (d.moves ground target ne h hk jump)

end
end UniversalDet.Iteration
