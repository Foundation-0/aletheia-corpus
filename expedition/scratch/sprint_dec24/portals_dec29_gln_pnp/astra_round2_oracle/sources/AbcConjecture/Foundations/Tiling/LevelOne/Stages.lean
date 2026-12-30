module

public import AbcConjecture.Foundations.Tiling.StepSymbol
public import AbcConjecture.Foundations.Tiling.LevelOne.Ends

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.LevelOne

abbrev PtOn (I : Finset Bit) : Type := {x : LeveledPartitionParty Bit // ChainPartitionOn I x}
abbrev StepOn (I : Finset Bit) : Type := {p : LeveledPartitionParty Bit × ℝ // ChainPartitionOn I p.1 ∧ 0 < stdDev I p.1}
abbrev Sym (I : Finset Bit) : Type := PtOn I ⊕ StepOn I

open Classical in
def partitionTag₂ (I : Finset Bit) (x : LeveledPartitionParty Bit) : Sym I := .inl (if h : ChainPartitionOn I x then ⟨x, h⟩ else ⟨LeveledPartitionParty.zero, chainPartyOn_zero_partition I⟩)

open Classical in
def stepTag (I : Finset Bit) (x : LeveledPartitionParty Bit) (b : ℝ) : Sym I :=
  if h : ChainPartitionOn I x ∧ 0 < stdDev I x then .inr ⟨(x, b), h⟩ else partitionTag₂ I LeveledPartitionParty.zero

variable {F F' : Flat} {I : Finset Bit} {x : LeveledPartitionParty Bit}

theorem partyTag_eq_inl (hx : ChainPartitionOn I x) : partitionTag₂ I x = .inl ⟨x, hx⟩ := by rw [partitionTag₂, dite_eq_left hx]

theorem stepTag_eq (hx : ChainPartitionOn I x) (hσ : 0 < stdDev I x) (b : ℝ) : stepTag I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev Inner : Type := ℕ × ℕ × ℕ
abbrev inner : Ultrafilter Inner := iter hy (iter hy hy)
abbrev outer : Ultrafilter (ℕ × Inner) := iter hy inner

theorem eventually_inner {p : Inner → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (hy : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (inner : Filter Inner), p σ :=
  eventually_iter.2 ((h.filter_mono filter_hy_le_atTop).mono fun _ hn => eventually_iter.2 (hn.filter_mono filter_hy_le_atTop))

theorem eventually_outer {p : ℕ × Inner → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (hy : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (outer : Filter (ℕ × Inner)), p z :=
  eventually_iter.2 (Eventually.of_forall fun m => eventually_inner (h m))

theorem tendsto_inner_index : Tendsto (fun σ : Inner => σ.2.2) inner hy :=
  (tendsto_snd_iter hy hy).comp (tendsto_snd_iter hy (iter hy hy))

theorem tendsto_outer_index : Tendsto (fun z : ℕ × Inner => z.2.2.2) outer hy :=
  tendsto_inner_index.comp (tendsto_snd_iter hy inner)

theorem tendsto_inner_atTop : Tendsto (fun σ : Inner => σ.2.2) inner atTop := tendsto_inner_index.mono_right filter_hy_le_atTop

theorem tendsto_outer_atTop : Tendsto (fun z : ℕ × Inner => z.2.2.2) outer atTop :=
  tendsto_outer_index.mono_right filter_hy_le_atTop

theorem eventually_card_le (I : Finset Bit) : ∀ᶠ z in (outer : Filter (ℕ × Inner)), #I ≤ z.2.2.2 :=
  tendsto_outer_atTop.eventually (eventually_ge_atTop #I)

theorem scale_mem (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def stepEnd (F : Flat) (I : Finset Bit) (p : StepOn I) (σ : Inner) : End (Words I σ.2.2) :=
  weightedStepTarget F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def fam (F : Flat) (I : Finset Bit) : Sym I → ∀ z : ℕ × Inner, End (Words I z.2.2.2)
  | .inl y, z => partyEnd I z.2.2.2 y
  | .inr p, z => scaled (stepEnd F I) p z

def mirrorFamily (F : Flat) (I : Finset Bit) (c : Sym I) (z : ℕ × Inner) : End (Words I z.2.2.2) := (fam F I c z).flip

theorem family_partyTag (hx : ChainPartitionOn I x) (z : ℕ × Inner) : fam F I (partitionTag₂ I x) z = partyEnd I z.2.2.2 x := by
  rw [partyTag_eq_inl hx, fam]

theorem mirrorFamily_partyTag (hx : ChainPartitionOn I x) (z : ℕ × Inner) : (mirrorFamily F I (partitionTag₂ I x) z).Eqv (partyEnd I z.2.2.2 x) := by
  rw [mirrorFamily, family_partyTag hx]
  exact partyEnd_flip

theorem fam_zero (z : ℕ × Inner) : (fam F I (partitionTag₂ I LeveledPartitionParty.zero) z).Plain := by
  rw [family_partyTag (chainPartyOn_zero_partition I)]
  exact partyEnd_zero

theorem mirrorFamily_zero (z : ℕ × Inner) : (mirrorFamily F I (partitionTag₂ I LeveledPartitionParty.zero) z).Plain := plain_flip_of (fam_zero z)

theorem mirrorFamily_flip (c : Sym I) (z : ℕ × Inner) : (mirrorFamily F I c z).flip = fam F I c z := flip_flip _

theorem radBdd_stepEnd : RadBdd (inner : Filter Inner) (stepEnd F I) := fun p =>
  ⟨3, eventually_inner (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((eventually_rad_weightedStepTarget_le (scale_mem n).1.le Ξ).filter_mono filter_hy_le_atTop).mono fun _ hj =>
      hj.trans (by linarith [(scale_mem n).2]))⟩

theorem shrinks_fam : Shrinks (outer : Filter (ℕ × Inner)) (fam F I)
  | .inl y => (tendsto_rad_partyEnd I y).comp tendsto_outer_atTop
  | .inr p => radBdd_stepEnd.shrinks p

theorem shrinks_mirrorFamily : Shrinks (outer : Filter (ℕ × Inner)) (mirrorFamily F I) := fun c => by
  simpa only [mirrorFamily, End.rad_flip] using shrinks_fam c

theorem gain_fam (hF : F.Homog) (p : StepOn I) :
    ∀ᶠ z in (outer : Filter (ℕ × Inner)), (fam F I (.inr p) z).gain F ≤ 0 :=
  (eventually_card_le I).mono fun z hz => (gain_weightedStepTarget_scale hF (scale_mem z.1).1.le _ hz).le

theorem exists_partyEnd_expValue_ge (hF : F.Homog) (k : Sym I) : ∃ y, ChainPartitionOn I y ∧ ∀ᶠ z in (outer : Filter (ℕ × Inner)),
    ∀ u, (pair 1 (fam F I k z) u).ex F 1 ≤ (pair 1 (partyEnd I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨LeveledPartitionParty.zero, chainPartyOn_zero_partition I, (gain_fam hF p).mono fun z hz u => (ex_pair_le_of_gain one_pos hz u).trans ?_⟩
    exact (ex_pair_congr one_pos partyEnd_zero (eqv_refl u)).ge

theorem pair_bdd (hm : IsMirror F F') (hF : F.Homog) (hF' : F'.Homog) (c k : Sym I) :
    ∃ B : ℝ, ∀ᶠ z in (outer : Filter (ℕ × Inner)), (pair 1 (fam F I k z) (mirrorFamily F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := exists_partyEnd_expValue_ge hF k
  obtain ⟨x, hx, hc⟩ := exists_partyEnd_expValue_ge hF' c
  obtain ⟨B, hB⟩ := pair_partyEnd_bdd F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_outer_atTop.eventually hB] with z hk hc hB
  calc (pair 1 (fam F I k z) (mirrorFamily F' I c z)).ex F 1
      ≤ (pair 1 (partyEnd I z.2.2.2 y) (fam F' I c z).flip).ex F 1 := hk _
    _ = (pair 1 (fam F' I c z) (partyEnd I z.2.2.2 y).flip).ex F' 1 := ex_pair_flip hm _ _
    _ ≤ (pair 1 (partyEnd I z.2.2.2 x) (partyEnd I z.2.2.2 y).flip).ex F' 1 := hc _
    _ = (pair 1 (partyEnd I z.2.2.2 x) (partyEnd I z.2.2.2 y)).ex F' 1 := ex_pair_congr one_pos (eqv_refl _) partyEnd_flip
    _ ≤ B := hB

abbrev IsSymRk (F F' : Flat) (I : Finset Bit) (r : HeightedRankFunction (Sym I) (Sym I)) : Prop :=
  IsRk F (outer : Filter (ℕ × Inner)) 1 (mirrorFamily F' I) (fam F I) r

theorem exists_isSymRk (hm : IsMirror F F') (hF : F.Homog) (hF' : F'.Homog) (I : Finset Bit) :
    ∃ r, IsSymRk F F' I r ∧ r.Shifts :=
  exists_isRk F outer one_pos _ _ shrinks_mirrorFamily shrinks_fam (pair_bdd hm hF hF')

theorem IsSymRk.flip (hm : IsMirror F F') {r : HeightedRankFunction (Sym I) (Sym I)} (h : IsSymRk F F' I r) :
    IsSymRk F' F I r.flip := by
  have h' : IsRk F' (outer : Filter (ℕ × Inner)) 1 (mirrorFamily F I) (fun c z => (mirrorFamily F' I c z).flip) r.flip :=
    IsRk.flip hm @h
  rwa [funext₂ mirrorFamily_flip] at h'

end AbcFoundations.Tiling.LevelOne
