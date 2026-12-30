module

public import AbcConjecture.Foundations.Places.BitsToNames.Limit
import AbcConjecture.Foundations.Places.ModelTags.Laws

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations.BitsToIndicesExtension
open LeveledPartitionParty

variable {ρ κ ρ' κ' : Type}

def pullSys (k : ℕ) (s : Sys Name ρ κ) : Sys Bit ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem valid_pull [DecidableEq ρ] {s : Sys Name ρ κ} (h : s.Valid LeveledPartitionParty.Chain) (k : ℕ) :
    (pullSys k s).Valid LeveledPartitionParty.Chain :=
  ⟨fun i => chain_pull (h.1 i) k, h.2⟩

theorem pull_block (k : ℕ) (s : Sys Name ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys Name ρ' κ') :
    pullSys k (s.block u s') = (pullSys k s).block u (pullSys k s') := by
  simp only [Sys.block, pullSys, Sys.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : ModelOn Bit}
  {f : SysFun Bit} {f' : SysFun Name}

theorem dist_sys_le (hf : Under LeveledPartitionParty.Chain (joinDeg m.F) f) {v : Matrix ρ κ ℤ} (hv : HasUnits v)
    {x x' : κ → LeveledPartitionParty Bit} (hx : ∀ i, (x i).Chain) (hx' : ∀ i, (x' i).Chain) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have half : ∀ {x x' : κ → LeveledPartitionParty Bit}, (∀ i, (x i).Chain) → (∀ i, (x' i).Chain) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.sub_le isLeveledPartitionPartyClass_chain m.isModel ⟨v, _, β⟩ _ ⟨hx, hv⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.pair_zero_le isLeveledPartitionPartyClass_chain m.isModel (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨half hx hx', by simpa only [dist_comm] using half hx' hx⟩

structure PullLim (f : SysFun Bit) (f' : SysFun Name) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Name ρ κ), s.Valid LeveledPartitionParty.Chain →
    Tendsto (fun k => f (pullSys k s)) atTop (𝓝 (f' s))

def limSys (f : SysFun Bit) : SysFun Name := fun s => limUnder atTop fun k => f (pullSys k s)

theorem pullLim_limSys (hf : Under LeveledPartitionParty.Chain (joinDeg m.F) f) : PullLim f (limSys f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => dist_sys_le hf hs.2 (valid_pull hs p.1).1 (valid_pull hs p.2).1 s.β) ?_))
    simpa [pullSys] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.cauchySeq_pull (hs.1 i))

theorem pullLim_joinDeg (m : ModelOn Bit) : PullLim (joinDeg m.F) (joinDeg (limitFiltration m)) where
  tendsto s hs := by
    simp only [joinDeg_eq]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => abs_joinDegree_sub_le m.mass hs.2 _ _ s.β) ?_)
    simpa [pullSys] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendsto_limitFiltration m (hs.1 i))

namespace PullLim
variable (lim : PullLim f f')
include lim

theorem eq {s : Sys Name ρ κ} {s' : Sys Name ρ' κ'} (hs : s.Valid LeveledPartitionParty.Chain) (hs' : s'.Valid LeveledPartitionParty.Chain)
    (h : ∀ k, f (pullSys k s) = f (pullSys k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : Sys Name ρ κ} {s' : Sys Name ρ' κ'} (hs : s.Valid LeveledPartitionParty.Chain) (hs' : s'.Valid LeveledPartitionParty.Chain)
    (h : ∀ k, f (pullSys k s) ≤ f (pullSys k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : Under LeveledPartitionParty.Chain (joinDeg m.F) f) (s : Sys Name ρ κ) (g : Equiv.Perm (Omega Name))
    (hs : s.Valid LeveledPartitionParty.Chain) (hg : IsRenaming g) : f' (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)) = f' s := by
  obtain ⟨h, ren, approx⟩ := exists_approx_move m hs.1 hg
  have valid : (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)).Valid LeveledPartitionParty.Chain := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => dist_sys_le hf hs.2 (valid_pull valid k).1
      (fun i => isLeveledPartitionPartyClass_chain.move (chain_pull (hs.1 i) k) (ren k)) s.β) ?_)).congr
    fun k => hf.laws.move _ (h k) (valid_pull hs k) (ren k)) (lim.tendsto s hs)
  simpa [pullSys, Sys.mapLeveledPartitionParty] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_limitFiltration m (approx i).chain).dist (approx i).tendsto

theorem laws (hf : Under LeveledPartitionParty.Chain (joinDeg m.F) f) : Laws LeveledPartitionParty.Chain f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.sum hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [Sys.sum, pull_block]
    exact hf.laws.add _ _ (valid_pull hs k) (valid_pull hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (Sys.valid_diag hx β)).congr fun k =>
    hf.laws.diag _ β fun j => chain_pull (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hv hq := lim.le hs' hs fun k =>
    hf.laws.mono _ _ p p' q (valid_pull hs k) (valid_pull hs' k) e e' hv fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  tri s u s' hs hs' hb := lim.le (hs.sum hs') hb fun k => by
    have valid := valid_pull hb k
    rw [pull_block] at valid
    rw [Sys.sum, pull_block, pull_block]
    exact hf.laws.tri _ u _ (valid_pull hs k) (valid_pull hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' on' hd :=
    lim.eq ⟨fun i => isLeveledPartitionPartyClass_chain.add (hs.1 i) hx' (on i) on' hd, hs.2⟩ hs fun k => by
      simpa only [pullSys, Sys.mapLeveledPartitionParty, pull_add] using hf.laws.context _ _ _ _ (valid_pull hs k)
        (fun i => (pull_isOn k (hs.1 i) (on i)).2) (chain_pull hx' k) (pull_isOn k hx' on').2 (disjoint_bits k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withβ fun i => s.β i + c) hs).congr fun k => hf.laws.raise _ c (valid_pull hs k))
    ((lim.tendsto s hs).add_const _)
end PullLim

theorem towers_lim (m : ModelOn Bit) : Towers LeveledPartitionParty.Chain (joinDeg (limitFiltration m)) fun ℓ => limSys (m.Δ ℓ) :=
  have lim := pullLim_joinDeg m
  have limΔ : ∀ ℓ : ℕ, ℓ.Prime → PullLim (m.Δ ℓ) (limSys (m.Δ ℓ)) :=
    fun _ hℓ => pullLim_limSys (m.isModel.under_prime hℓ)
  { laws := fun ℓ hℓ => (limΔ ℓ hℓ).laws (m.isModel.under_prime hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (limΔ ℓ hℓ).eq hs' hs fun k =>
      m.towers.prime ℓ hℓ _ i (valid_pull hs k) (valid_pull hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((limΔ ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.towers.le ℓ hℓ _ (valid_pull hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, plan, cost⟩ := star_of_tendsto atTop s.v s.β
        (fun k β => joinDeg m.F (pullSys k (s.withβ β))) (fun β => joinDeg (limitFiltration m) (s.withβ β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (joinDeg m.F (pullSys k s) - m.Δ ℓ (pullSys k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (joinDeg (limitFiltration m) s - limSys (m.Δ ℓ) s)) (fun β => lim.tendsto (s.withβ β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((limΔ ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.towers.star _ (valid_pull hs k) P hP)
      exact ⟨sh, w, share, plan, cost.trans (le_add_of_nonneg_right hε.le)⟩ }

end AbcFoundations.BitsToIndicesExtension
