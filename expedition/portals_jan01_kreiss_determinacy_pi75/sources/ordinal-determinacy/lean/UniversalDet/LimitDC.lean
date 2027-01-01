import UniversalDet.LimitBlocks
import UniversalDet.Approximation

/-!
# Propagating full-history dependent choice

A partial enumeration by γ is enough. In particular a single column
can supply all shorter instances of DC even when its range contains
many extra values. At a singular limit use the actual internal failure
of regularity to choose a shorter cofinal list.
-/
namespace UniversalDet.Iteration
noncomputable section
open ZFSet Limit.Runs
variable {M F : Z} {γ κ : Ord}

theorem HistoryDC.cover (dc : HistoryDC M γ) (m : ModelsZF M)
    (hg : γ.toZFSet ∈ M) (hk : κ.toZFSet ∈ M)
    (hf : F ∈ M) (u : UniqueValues F) (c : Covers γ.toZFSet κ.toZFSet F) :
    HistoryDC M κ := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    refine cofinal_dc m hk hg dc ?_ hf u ?_
    · intro i hi
      have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
      exact ih i hi (m.trans _ hk t) (fun _ h => c _ ((isOrdinal_toZFSet κ).mem_trans h t))
    · intro a ha
      obtain ⟨j,hj,p⟩ := c _ ha
      exact ⟨j,hj,a,ha,p,fun _ k => k⟩

theorem HistoryDC.column (dc : HistoryDC M γ) (m : ModelsZF M)
    (hg : γ.toZFSet ∈ M) (hk : κ.toZFSet ∈ M)
    {X : Z} (hf : F ∈ M) (q : Approx.Surjects γ.toZFSet X F) (sub : κ.toZFSet ⊆ X) :
    HistoryDC M κ :=
  dc.cover m hg hk hf (isFunc_unique q.1) (fun _ h => q.2 _ (sub h))

theorem HistoryDC.shorten (dc : HistoryDC M γ) (m : ModelsZF M)
    (hg : γ.toZFSet ∈ M) (h : κ < γ) : HistoryDC M κ := by
  have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have sub := (isOrdinal_toZFSet γ).isTransitive _ k
  let f := filterPairs (prod γ.toZFSet γ.toZFSet) fun x y => x = y
  have hf : f ∈ M := m.filter (m.product hg hg) _ (fun _ : Fin 1 => γ.toZFSet)
    (fun _ => hg) (.eq (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  apply dc.cover m hg (m.trans _ hg k) hf
  · exact fun {_ _ _} a b => (pair_filterPairs.mp a).2.symm.trans (pair_filterPairs.mp b).2
  · exact fun _ a => ⟨_,sub a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨sub a,sub a⟩,rfl⟩⟩

theorem singular_dc (m : ModelsZF M) (hk : κ.toZFSet ∈ M)
    (dc : ∀ i < κ, HistoryDC M i) (sing : ¬ RegularBound M κ) : HistoryDC M κ := by
  unfold RegularBound at sing
  push Not at sing
  obtain ⟨i,hi,F,hf,fn,bad⟩ := sing
  refine cofinal_dc m hk (m.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi))
    (dc _ hi) dc hf (isFunc_unique fn) ?_
  intro a ha
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain ⟨l,hl,b,p,k⟩ := bad _ hj
  have hb := (pair_mem_prod.mp (fn.1 p)).2
  have o := isOrdinal_toZFSet κ
  refine ⟨l,hl,b,hb,p,?_⟩
  rcases (isOrdinal_toZFSet j).mem_trichotomous (o.mem hb) with t|t|t
  · exact (o.mem hb).isTransitive _ t
  · exact t ▸ (fun _ h => h)
  · exact (k ((isOrdinal_toZFSet j).isTransitive _ t)).elim

end
end UniversalDet.Iteration
