import Foundations.MagidorTest

/-! Two extra membership steps suffice to put the restricted graph
in the target rank, even if the target height is a successor. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Order Simulation Limit.Hierarchy Search.Code.Bounds
variable {M S T D B C Y H : Z} {j : Z → Z} {η ζ δ κ : Ord}

theorem graph_bound (s : S.IsTransitive) (e : Elementary (fun _ => False) S T j)
    (hd : D ∈ S) (hb : B ∈ S) (hc : C ∈ S) (u : D ∈ B) (v : B ∈ C)
    (lt : D.rank ≤ (j D).rank) : (graphOn D j).rank ≤ (j C).rank := by
  have sub : graphOn D j ⊆ prod D (j D) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨hx,(e.mem (s _ hd hx) hd).mp hx⟩
  have box : prod D (j D) ⊆ powerset (powerset (D ∪ j D)) := by
    unfold ZFSet.prod ZFSet.pairSep
    exact ZFSet.sep_subset
  apply (rank_mono sub).trans
  apply (rank_mono box).trans
  rw [rank_powerset,rank_powerset,rank_union,max_eq_right lt]
  have l := rank_lt_of_mem ((e.mem hd hb).mp u)
  have r := rank_lt_of_mem ((e.mem hb hc).mp v)
  exact succ_le_iff.mpr ((succ_le_iff.mpr l).trans_lt r)

theorem room (m : ModelsZF M) (hd : D ∈ M) :
    ∃ η : Ord, η.toZFSet ∈ M ∧ D ∈ rankIn M η ∧ ∀ ζ (j : Z → Z),
      graphOn (rankIn M η) j ∈ M →
      Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j →
      (η < (j D).rank) → graphOn D j ∈ rankIn M ζ := by
  let B := insert D D
  let C := insert B B
  have hb : B ∈ M := m.adjoin hd hd
  have hc : C ∈ M := m.adjoin hb hb
  let η := (insert C C).rank
  have cs : C ∈ rankIn M η := rankIn_iff.mpr ⟨hc,rank_lt_of_mem (mem_insert _ _)⟩
  have s := rankIn_trans m.trans η
  have bs := s _ cs (mem_insert B B)
  have ds := s _ bs (mem_insert D D)
  refine ⟨η,m.rankOrdinal (m.adjoin hc hc),ds,?_⟩
  intro ζ j hg e l
  have le := graph_bound s e ds bs cs (mem_insert _ _) (mem_insert _ _)
    ((rankIn_iff.mp ds).2.trans l).le
  exact rankIn_iff.mpr ⟨m.restrictGraph hg hd (s _ ds),
    le.trans_lt (rankIn_iff.mp (e.maps cs)).2⟩

theorem pack (m : ModelsZF M) (hy : Y ∈ M) (hw : omegaZ ∈ M)
    (hd : δ.toZFSet ∈ M) (hk : (κ+1).toZFSet ∈ M) (hh : H ∈ M) :
    ∃ D ∈ M, D.IsTransitive ∧ Capacity M D Y ∧ δ.toZFSet ∈ D ∧ (κ+1).toZFSet ∈ D ∧ H ∈ D := by
  let P := Space M Y
  let Q := P.powerset ∩ M
  have hp : P ∈ M := m.power _ (m.product hw hy)
  have hq : Q ∈ M := m.power _ hp
  let A := insert Y (insert omegaZ (insert P (insert Q
    (insert δ.toZFSet (insert (κ+1).toZFSet (insert H (∅ : Z)))))))
  have ha : A ∈ M := m.adjoin hy (m.adjoin hw (m.adjoin hp (m.adjoin hq
    (m.adjoin hd (m.adjoin hk (m.adjoin hh m.empty))))))
  have low {x : Z} (h : x ∈ A) : x ∈ rankIn M A.rank :=
    rankIn_iff.mpr ⟨m.trans _ ha h,rank_lt_of_mem h⟩
  refine ⟨_,(built m (m.rankOrdinal ha)).1,rankIn_trans m.trans A.rank,
    ⟨low ?_,low ?_,low ?_,low ?_⟩,low ?_,low ?_,low ?_⟩ <;> simp [A,Q,P]

end
end UniversalDet.Foundations.Magidor
