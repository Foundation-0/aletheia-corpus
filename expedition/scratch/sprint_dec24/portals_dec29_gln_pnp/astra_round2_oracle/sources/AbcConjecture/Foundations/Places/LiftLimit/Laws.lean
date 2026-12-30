module

public import AbcConjecture.Foundations.Places.Pointed.Defs
import AbcConjecture.Foundations.Places.ModelTags.Laws

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.LiftLimit
open LeveledPartitionParty
set_option linter.unusedSectionVars false

variable {N : Type} [Alphabet N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : Sys N ρ κ) : Sys N ρ κ := s.mapLeveledPartitionParty (lift ϱ I)

theorem up_block (ϱ : ℝ) (s : Sys N ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys N ρ' κ') :
    up ϱ I (s.block u s') = (up ϱ I s).block u (up ϱ I s') := by
  simp only [Sys.block, Sys.mapLeveledPartitionParty, Sys.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem up_pair (ϱ : ℝ) (x x' : LeveledPartitionParty N) (ϑ : ℝ) :
    up ϱ I (Sys.pair x x' ϑ) = Sys.pair (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [Sys.pair, Sys.mapLeveledPartitionParty, apply_ite (lift ϱ I)]

theorem on_mono {s : Sys N ρ κ} (h : s.IsSystemOn I) (le : I ⊆ I') : s.IsSystemOn I' := fun i => (h i).mono_set le

theorem on_block {s : Sys N ρ κ} {s' : Sys N ρ' κ'} (h : s.IsSystemOn I) (h' : s'.IsSystemOn I) (u : Matrix ρ κ' ℤ) :
    (s.block u s').IsSystemOn I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem on_pair {x x' : LeveledPartitionParty N} (h : x.IsOn I) (h' : x'.IsOn I) (ϑ : ℝ) : (Sys.pair x x' ϑ).IsSystemOn I := by
  rintro (_ | _)
  exacts [h, h']

theorem valid_pair {Q : LeveledPartitionParty N → Prop} {x x' : LeveledPartitionParty N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (Sys.pair x x' ϑ).Valid Q := Sys.valid_two h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : Sys N ρ κ} {s' : Sys N ρ' κ'}

theorem exists_on (hs : s.Valid Plus) : ∃ I, s.IsSystemOn I := exists_common s.x hs.1

theorem exists_on₂ (hs : s.Valid Plus) (hs' : s'.Valid Plus) : ∃ I, s.IsSystemOn I ∧ s'.IsSystemOn I :=
  let ⟨I, h⟩ := exists_on hs
  let ⟨I', h'⟩ := exists_on hs'
  ⟨I ∪ I', on_mono h Finset.subset_union_left, on_mono h' Finset.subset_union_right⟩

theorem eventually_valid (hs : s.Valid Plus) (on : s.IsSystemOn I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).Valid LeveledPartitionParty.Chain :=
  (eventually_all.2 fun i => (on i).eventually_chain_lift).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : SysFun N}

theorem eventually_context (hf : Laws LeveledPartitionParty.Chain f) (hs : s.Valid Plus) (on : s.IsSystemOn I) {x' : LeveledPartitionParty N} (on' : x'.IsOn I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapLeveledPartitionParty fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_valid hs on, on'.eventually_chain_lift, eventually_ge_atTop 0] with ϱ valid chain hϱ
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift hϱ) chain (on'.lift hϱ) hd]
  simp only [Sys.mapLeveledPartitionParty, fun i => lift_add (on i) on' hd hϱ]

theorem eventually_free (hf : Laws LeveledPartitionParty.Chain f) (hs : s.Valid Plus) (on : s.IsSystemOn I) (on' : s.IsSystemOn I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have grow : ∀ {A B : Finset N}, s.IsSystemOn A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [add_zero', Finset.union_sdiff_self_eq_union] using!
      eventually_context hf hs h (isOn_zero (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [grow (B := I') on, grow (B := I) on'] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure LiftLim (l : Filter ℝ) (f f' : SysFun N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Sys N ρ κ} {I : Finset N},
    s.Valid Plus → s.IsSystemOn I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def liftLim (l : Filter ℝ) (f : SysFun N) : SysFun N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.IsSystemOn) s)

variable {l : Filter ℝ}

theorem liftLim_spec (hl : l ≤ atTop) (hf : Laws LeveledPartitionParty.Chain f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Sys N ρ κ} {I : Finset N},
      s.Valid Plus → s.IsSystemOn I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : LiftLim l f (liftLim l f) where
  tendsto hs on :=
    have chosen := Classical.epsilon_spec (exists_on hs)
    (tendsto_nhds_limUnder (conv hs chosen)).congr' (hl (eventually_free hf hs chosen on))

namespace LiftLim
variable [l.NeBot] (lim : LiftLim l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.Valid Plus) (hs' : s'.Valid Plus) (on : s.IsSystemOn I) (on' : s'.IsSystemOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' on')

theorem le (hs : s.Valid Plus) (hs' : s'.Valid Plus) (on : s.IsSystemOn I) (on' : s'.IsSystemOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' on') (hl h)

theorem move (hf : Laws LeveledPartitionParty.Chain f) (s : Sys N ρ κ) (g : Equiv.Perm (Omega N)) (hs : s.Valid Plus)
    (hg : IsRenaming g) : f' (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)) = f' s := by
  obtain ⟨A, ren⟩ := hg
  obtain ⟨B, on⟩ := exists_on hs
  replace ren := ren.mono (Finset.subset_union_left (s₂ := B))
  replace on := on_mono on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, ren⟩, hs.2⟩ hs
    (fun i => (on i).move ren.move_fine.1 ren.move_fine.2) on ((eventually_valid hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, ren⟩]
  simp only [Sys.mapLeveledPartitionParty, move_lift ren]

theorem laws (hf : Laws LeveledPartitionParty.Chain f) : Laws Plus f' where
  add s s' hs hs' := by
    obtain ⟨I, on, on'⟩ := exists_on₂ hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.sum hs') (on_block on on' 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' on'))
    filter_upwards [eventually_valid hs on, eventually_valid hs' on'] with ϱ valid valid'
    rw [Sys.sum, up_block]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := Sys.valid_diag hx β
    obtain ⟨I, on⟩ := exists_on hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((eventually_valid hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hv hq := by
    obtain ⟨I, on, on'⟩ := exists_on₂ hs hs'
    refine lim.le hl hs' hs on' on ?_
    filter_upwards [eventually_valid hs on, eventually_valid hs' on'] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' hv fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  tri s u s' hs hs' hb := by
    obtain ⟨I, on, on'⟩ := exists_on₂ hs hs'
    refine lim.le hl (hs.sum hs') hb (on_block on on' 0) (on_block on on' u) ?_
    filter_upwards [eventually_valid hs on, eventually_valid hs' on', eventually_valid hb (on_block on on' u)]
      with ϱ valid valid' block
    rw [up_block] at block
    rw [Sys.sum, up_block, up_block]
    exact hf.tri _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ on' hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add on' hd⟩, hs.2⟩ hs (fun i => (on i).add on' hd) on
      (eventually_context hf hs on on' hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := exists_on hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.withβ fun i => s.β i + c) hs on).congr'
      (hl ((eventually_valid hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem mulCol [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : Sys N ρ κ, s.Valid LeveledPartitionParty.Chain → (s.mulCol i q c).Valid LeveledPartitionParty.Chain → f (s.mulCol i q c) = f s)
    (hs : s.Valid Plus) (hs' : (s.mulCol i q c).Valid Plus) : f' (s.mulCol i q c) = f' s :=
  let ⟨_, on⟩ := exists_on hs
  lim.eq hl hs' hs on on ((eventually_valid hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem towers {Δ Δ' : ℕ → SysFun N} (h : Towers LeveledPartitionParty.Chain f Δ)
    (limΔ : ∀ ℓ : ℕ, ℓ.Prime → LiftLim l (Δ ℓ) (Δ' ℓ)) : Towers Plus f' Δ' where
  laws ℓ hℓ := (limΔ ℓ hℓ).laws hl (h.laws ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (limΔ ℓ hℓ).mulCol hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := exists_on hs
    le_of_tendsto_of_tendsto ((limΔ ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((eventually_valid hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := exists_on hs
    obtain ⟨sh, w, share, plan, cost⟩ := star_of_tendsto l s.v s.β
      (fun ϱ β => f (up ϱ I (s.withβ β))) (fun β => f' (s.withβ β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.withβ β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((limΔ ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((eventually_valid hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, plan, cost.trans (le_add_of_nonneg_right hε.le)⟩
end LiftLim

end AbcFoundations.LiftLimit
