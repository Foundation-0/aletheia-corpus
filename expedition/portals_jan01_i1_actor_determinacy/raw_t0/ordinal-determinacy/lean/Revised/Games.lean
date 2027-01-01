import Revised.Games.Diagonal

/-! Agreement on all binary plays and both strategy spaces. The
diagonal payoff in W witnesses a genuine difference of power sets. -/
namespace UniversalDet.Revised.Games
noncomputable section
open ZFSet Search.Code Search.Code.Small Companion TA Boundary Integration Foundations
open Classical
variable {W D K H I e F R i j p u : Z} {Ω : Cardinal.{0}}

def Agreement (D W : Z) :=
  (∀ s : ℕ → Z, (∀ n, (s n).IsOrdinal) → (seqZ s ∈ D ↔ seqZ s ∈ W)) ∧
  sequences W bits = sequences D bits ∧
  (∀ s : Strategy Move, strategyZ s ∈ W ↔ strategyZ s ∈ D) ∧
  (∀ A b, Wins W bits A b ↔ Wins D bits A b) ∧
  (∀ A, IsPayoff W bits A → ¬ WinnerIn W bits A → A ∉ D) ∧
  ∃ A, IsPayoff W bits A ∧ ¬ WinnerIn W bits A ∧ A ∉ D

theorem agreement (r : Joint Ω D K W) : Agreement D W := by
  have high := (Companion.abundant r.zfc.1 r.exteriorLarge
    (Berkeley.One.interpretation W r.zfc r.countable r.exteriorLarge).1).towers
  have m := r.zfc.1
  have b := bits_mem m
  have d := bits_mem r.zf
  have point := (pointwise_nat m).subset m b sub
  have p : Pointwise W (roster W) := (point.positions m).prod m (pointwise_nat m)
  have co := p.small m r.countable high
  have hit : (roster W).Nonempty :=
    ⟨_,pair_mem_prod.mpr ⟨position m b ([] : List Move),natZ_in_omega 0⟩⟩
  obtain ⟨e,he,t,q⟩ := (mem_sep.mp co).2.resolve_left (fun h => h ⟨_,hit.choose_spec,rfl⟩)
  have absent (A : Z) (k : IsPayoff W bits A) (l : ¬ WinnerIn W bits A) : A ∉ D :=
    fun h => l (r.groundGames _ d ⟨_,natZ_lt.mpr (by decide : 0 < 2)⟩ _ ⟨h,k.2⟩)
  obtain ⟨A,k,l⟩ := undetermined r.zfc he ⟨t,q⟩
  refine ⟨?_,Expanded.Canonical.streams r d,fun s =>
    ⟨strategy_old m r.countable high r.zf r.inner.sub r.plays d point,fun h => r.inner.sub h⟩,
    fun _ => wins_agrees m r.countable high r.zf r.inner.sub r.plays d point,
    absent,A,k,l,absent A k l⟩
  intro s h
  refine ⟨fun z => r.inner.sub z,fun hs => Unified.lists r s hs ?_⟩
  intro n
  have z := m.trans _ hs ((seqZ_apply s n (s n)).mpr rfl)
  have v : ({natZ n,s n} : Z) ∈ pair (natZ n) (s n) := by simp [pair]
  have a : s n ∈ W := m.trans _ (m.trans _ z v) (mem_pair.mpr (.inr rfl))
  have e := (h n).toZFSet_rank_eq
  exact e ▸ r.inner.ordinals _ (e.symm ▸ a)

end
end UniversalDet.Revised.Games
