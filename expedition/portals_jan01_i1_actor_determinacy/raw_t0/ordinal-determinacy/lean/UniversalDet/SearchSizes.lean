import UniversalDet.SearchNeeman

/-!
# Internal cardinal bounds below an extendible

At a sufficiently high rank the source contains a graph of the earlier
rank segments. Transfer its defining formula, and read off the fixed
segments in the target. In particular this proof uses no assumption
that the restricted source or target satisfies ZF.
-/
namespace UniversalDet.Search.Code.Bounds
noncomputable section
open ZFSet Limit.Hierarchy
variable {M G D F : Z} {δ η ζ α : Ord} {j : Z → Z}

/-- Restrict a correct rank history to an initial segment. -/
theorem restrict_correct (h : Limit.Hierarchy.Correct M G δ) (lt : δ < η) :
    Limit.Hierarchy.Correct (rankIn M η) G δ := by
  intro β hb
  have eq : rankIn (rankIn M η) β = rankIn M β := by
    ext z
    simp only [rankIn_iff]
    exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,hz.2.trans (hb.trans lt)⟩,hz.2⟩⟩
  rw [eq]
  exact ⟨rankIn_iff.mpr ⟨(h _ hb).1,(rankIn_le M β).trans_lt (hb.trans lt)⟩,
    fun z hz => (h _ hb).2 z (rankIn_iff.mp hz).1⟩

theorem fixed_levels (m : ModelsZF M) (hc : Limit.Hierarchy.Correct M G δ) (lt : δ < η)
    (hδ : δ.toZFSet ∈ rankIn M η) (hG : G ∈ rankIn M η)
    (e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j)
    (jump : MovesPast j δ η) {β : Ord} (hb : β < δ) :
    j (rankIn M β) = rankIn M β := by
  have src := rankIn_trans m.trans η
  have dst := rankIn_trans m.trans ζ
  have srcHist := history src (restrict_correct hc lt)
  have v : InModel (rankIn M η) ![G,δ.toZFSet] :=
    by intro i; fin_cases i; exact hG; exact hδ
  have targetHist : History (rankIn M ζ) (j G) (j δ.toZFSet) :=
    ((code_history 0 1).transfer e src dst _ v).mp srcHist
  have ord := Iteration.maps_ordinal e src dst hδ (isOrdinal_toZFSet _)
  have moved := (Ordinal.rank_toZFSet η).symm.trans_lt (rank_lt_of_mem jump.2)
  have early := hb.trans (lt.trans moved)
  have below := early.trans (rankIn_iff.mp (e.maps hδ)).2
  have target : History (rankIn M ζ) (j G) (j δ.toZFSet).rank.toZFSet := by
    rwa [ord.toZFSet_rank_eq]
  have hp := e.entry src dst hG (((hc β hb).2 _ (hc β hb).1).mpr rfl)
  rw [jump.1 β hb] at hp
  have eq := ((Limit.Hierarchy.correct dst target β early).2 _ (snd_in dst (dst _ (e.maps hG) hp))).mp hp
  rw [eq]
  ext x
  simp only [rankIn_iff]
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hx.2.trans below⟩,hx.2⟩⟩

theorem fixed_points (m : ModelsZF M) (hc : Limit.Hierarchy.Correct M G δ) (lt : δ < η)
    (hδ : δ.toZFSet ∈ rankIn M η) (hG : G ∈ rankIn M η)
    (e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j)
    (jump : MovesPast j δ η) {x : Z} (hx : x ∈ M) (small : x.rank < δ) : j x = x := by
  have src := rankIn_trans m.trans η
  have dst := rankIn_trans m.trans ζ
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    have xsrc := rankIn_iff.mpr ⟨hx,small.trans lt⟩
    have rsrc := rankIn_iff.mpr ⟨(hc _ small).1,(rankIn_le M x.rank).trans_lt (small.trans lt)⟩
    have sub : Expressible (fun _ (v : Fin 2 → Z) => ∀ y ∈ v 0, y ∈ v 1) :=
      by firstOrder
    have hv : InModel (rankIn M η) ![x,rankIn M x.rank] :=
      by intro i; fin_cases i; exact xsrc; exact rsrc
    have bound : ∀ z ∈ j x, z ∈ j (rankIn M x.rank) :=
      (sub.transfer e src dst _ hv).mp ((subset_rank m.trans hx).mpr le_rfl)
    rw [fixed_levels m hc lt hδ hG e jump small] at bound
    ext z
    constructor
    · intro hz
      obtain ⟨hm,lower⟩ := rankIn_iff.mp (bound z hz)
      apply (e.mem (rankIn_iff.mpr ⟨hm,lower.trans (small.trans lt)⟩) xsrc).mpr
      rwa [ih z lower hm (lower.trans small)]
    · intro hz
      have lower := rank_lt_of_mem hz
      have mem := (e.mem (src _ xsrc hz) xsrc).mp hz
      rwa [ih z lower (m.trans _ hx hz) (lower.trans small)] at mem

end
end UniversalDet.Search.Code.Bounds
