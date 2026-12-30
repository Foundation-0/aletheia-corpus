module

public import AbcConjecture.Foundations.Tiling.LevelOne.FactorLaws

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.LevelOne

variable {F F' : Flat} {I I' : Finset Bit} {r : HeightedRankFunction (Sym I × Sym I') (Sym I × Sym I')}

abbrev IsProdRk (F F' : Flat) (I I' : Finset Bit) (r : HeightedRankFunction (Sym I × Sym I') (Sym I × Sym I')) : Prop :=
  IsRk F (outer : Filter (ℕ × Inner)) 1 (fun c z => (mirrorFamily F' I c.1 z).mul (mirrorFamily F' I' c.2 z))
    (fun k z => (fam F I k.1 z).mul (fam F I' k.2 z)) r

theorem shrinks_mul {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, End (𝒜 σ)} {u' : C' → ∀ σ, End (ℬ σ)} (h : Shrinks 𝒰 u) (h' : Shrinks 𝒰 u') :
    Shrinks 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [End.rad_mul, max_self] using (h c.1).max (h' c.2)

theorem exists_isProdRk (hm : IsMirror F F') (hF : F.Homog) (hF' : F'.Homog) (I I' : Finset Bit) :
    ∃ r, IsProdRk F F' I I' r ∧ r.Shifts := by
  refine exists_isRk F outer one_pos _ _ (shrinks_mul shrinks_mirrorFamily shrinks_mirrorFamily)
    (shrinks_mul shrinks_fam shrinks_fam) fun c k => ?_
  obtain ⟨B, hB⟩ := pair_bdd hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := pair_bdd hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [ex_pair_mul]
  exact mul_le_mul hB hB' (WeightedPlacedTensor.ex_nonneg F 1 _) ((WeightedPlacedTensor.ex_nonneg F 1 _).trans hB)

theorem IsProdRk.flip (hm : IsMirror F F') (h : IsProdRk F F' I I' r) : IsProdRk F' F I I' r.flip := by
  have h' : IsRk F' (outer : Filter (ℕ × Inner)) 1 (fun k z => ((fam F I k.1 z).mul (fam F I' k.2 z)).flip)
      (fun c z => ((mirrorFamily F' I c.1 z).mul (mirrorFamily F' I' c.2 z)).flip) r.flip := IsRk.flip hm @h
  simp only [flip_mul, mirrorFamily_flip] at h'
  exact @h'

theorem IsProdRk.belowR₁ (hF : F.Homog) (h : IsProdRk F F' I I' r) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x)
    (hσ : 0 < stdDev I x) (b : ℝ) (k : Sym I') : r.BelowR (stepTag I x b, k) (partitionTag₂ I LeveledPartitionParty.zero, k) := by
  rw [stepTag_eq hx hσ]
  exact IsRk.belowR₁ F one_pos @h shrinks_fam (Eventually.of_forall fun z => (fam_zero z).2) (gain_fam hF _) k

theorem IsProdRk.belowR₂ (hF : F.Homog) (h : IsProdRk F F' I I' r) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I' x)
    (hσ : 0 < stdDev I' x) (b : ℝ) (k : Sym I) : r.BelowR (k, stepTag I' x b) (k, partitionTag₂ I' LeveledPartitionParty.zero) := by
  rw [stepTag_eq hx hσ]
  exact IsRk.belowR₂ F one_pos @h shrinks_fam (Eventually.of_forall fun z => (fam_zero z).2) (gain_fam hF _) k

theorem eq_of_tendsto_of_ratio {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)}
  {a : ι → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)}

def sumVal (F : Flat) (I I' : Finset Bit) (b : κ → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (pencil 1 (fun k => (partyEnd (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (partyEnd (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def prodVal (F : Flat) (I I' : Finset Bit) (b : κ → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (pencil 1 (fun k => ((partyEnd I j (b k).c.1).mul (partyEnd I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((partyEnd I j (a i).c.1).mul (partyEnd I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, ChainPartitionOn I (b k).c.1 ∧ ChainPartitionOn I' (b k).c.2)
  (ha : ∀ i, ChainPartitionOn I (a i).c.1 ∧ ChainPartitionOn I' (a i).c.2)
include hb ha

theorem tendsto_sumVal {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h₀ : IsPartyRankLimit F r₀) : Tendsto (sumVal F I I' b a m) hy
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : LeveledPartitionParty Bit × LeveledPartitionParty Bit => p.1.add p.2) ∘ b)
    (Tag.map (fun p : LeveledPartitionParty Bit × LeveledPartitionParty Bit => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem IsProdRk.tendsto_prodVal (h : IsProdRk F F' I I' r) :
    Tendsto (fun z : ℕ × Inner => prodVal F I I' b a m z.2.2.2) outer
      (𝓝 (r.N (Tag.map (Prod.map (partitionTag₂ I) (partitionTag₂ I')) ∘ b) (Tag.map (Prod.map (partitionTag₂ I) (partitionTag₂ I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => ex_pencil_congr one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, family_partyTag (hb k).1, family_partyTag (hb k).2, one_mul]
    exact eqv_refl _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv_up (eqv_mul (mirrorFamily_partyTag (ha i).1 z) (mirrorFamily_partyTag (ha i).2 z)) _

theorem sumVal_near_prodVal (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    sumVal F I I' b a m j ≤ η * prodVal F I I' b a m j ∧ prodVal F I I' b a m j ≤ η * sumVal F I I' b a m j :=
  pencil_cover F hd b a m hb ha hη

theorem IsProdRk.agree {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : IsProdRk F F' I I' r) (h₀ : IsPartyRankLimit F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (partitionTag₂ I) (partitionTag₂ I')) ∘ b) (Tag.map (Prod.map (partitionTag₂ I) (partitionTag₂ I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendsto_sumVal m hb ha h₀).comp tendsto_outer_index
  have hQ := IsProdRk.tendsto_prodVal m hb ha @h
  refine NNReal.coe_injective (eq_of_tendsto_of_ratio hP hQ fun η hη => ?_).symm
  filter_upwards [tendsto_outer_atTop.eventually (sumVal_near_prodVal (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem eventually_nonempty_prod (I I' : Finset Bit) :
    ∀ᶠ z in (outer : Filter (ℕ × Inner)), Nonempty (Words I z.2.2.2) ∧ Nonempty (Words I' z.2.2.2) :=
  ((eventually_card_le I).mono fun _ => Words.nonempty).and ((eventually_card_le I').mono fun _ => Words.nonempty)

theorem Setup.exists_symbolProductModel {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (S : Setup F F' r₀) (hd : Disjoint I I') :
    Nonempty (SymbolProductModel r₀ I I') := by
  obtain ⟨rA, hA, hsA⟩ := exists_isSymRk S.mirror S.homog S.homog' I
  obtain ⟨rB, hB, hsB⟩ := exists_isSymRk S.mirror S.homog S.homog' I'
  obtain ⟨r, h, hs⟩ := exists_isProdRk S.mirror S.homog S.homog' I I'
  have h' : IsProdRk F' F I I' r.flip := IsProdRk.flip S.mirror @h
  exact ⟨{
    A := S.factor @hA hsA
    B := S.factor @hB hsB
    r := r
    shifts := hs
    mul := IsRk.mul F one_pos @hA @hB @h shrinks_mirrorFamily shrinks_fam shrinks_mirrorFamily shrinks_fam
      (eventually_nonempty_prod I I')
    agree := fun _ _ m hb ha => IsProdRk.agree m hb ha @h S.partyRank hd
    belowC₁ := fun _ b u hx hσ => TwoSided.BelowR.of_flip (IsProdRk.belowR₁ S.homog' @h' hx hσ (-b) u)
    belowC₂ := fun _ b u hx hσ => TwoSided.BelowR.of_flip (IsProdRk.belowR₂ S.homog' @h' hx hσ (-b) u)
    belowR₁ := fun _ b τ hx hσ => IsProdRk.belowR₁ S.homog @h hx hσ b τ
    belowR₂ := fun _ b τ hx hσ => IsProdRk.belowR₂ S.homog @h hx hσ b τ }⟩

end AbcFoundations.Tiling.LevelOne
