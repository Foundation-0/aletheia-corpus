module

public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
public import AbcConjecture.Foundations.Tiling.LevelOne.Ends

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace AbcFoundations.Tiling.LevelOne

variable {F F' : Flat} {I : Finset Bit} {x : LeveledPartitionParty Bit} {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)}

theorem partitionRay_zero_eq_zero (x : LeveledPartitionParty Bit) : partitionRay x 0 = LeveledPartitionParty.zero := ite_eq_left le_rfl

theorem stdDev_sq (I : Finset Bit) (x : LeveledPartitionParty Bit) : stdDev I x ^ 2 = LeveledPartitionParty.entropyInner I x x :=
  Real.sq_sqrt (entropyInner_self_nonneg I x)

theorem rayVals_of_rk (h : IsPartyRankLimit F r) (hx : ChainPartitionOn I x)
    (one : ∀ y ≥ (0 : ℝ), r.one ⟨LeveledPartitionParty.zero, 0⟩ ⟨partitionRay x y, 0⟩ = Real.exp (y ^ 2 * stdDev I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.ones (fun _ : Unit => ⟨LeveledPartitionParty.zero, 0⟩)
      (fun o : Bool => if o then ⟨partitionRay x y, β⟩ else ⟨LeveledPartitionParty.zero, 0⟩) = twoVal (y * stdDev I x) β 0) :
    RayVals F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨LeveledPartitionParty.zero, 0⟩) (fun _ : Unit => ⟨partitionRay x y, 0⟩) 1 (fun _ => chainPartyOn_zero_partition I)
      fun _ => hx.chainPartyOn_partitionRay y).congr fun j => ?_
    simp only [neg_zero, up_zero]
    rw [ex_pencil_one]
    exact ex_pair_congr one_pos partyEnd_zero (eqv_refl _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨LeveledPartitionParty.zero, 0⟩) (fun o : Bool => if o then ⟨partitionRay x y, β⟩ else ⟨LeveledPartitionParty.zero, 0⟩)
      (fun _ _ => 1) (fun _ => chainPartyOn_zero_partition I) fun o => ?_).congr fun j => ex_pencil_congr one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [chainPartyOn_zero_partition I, hx.chainPartyOn_partitionRay y]
    · rw [neg_zero, up_zero]
      exact partyEnd_zero
    · cases o
      · change ((partyEnd I j LeveledPartitionParty.zero).up 0).Plain
        rw [up_zero]
        exact partyEnd_zero
      · exact eqv_refl _

theorem inFrame_ray (h0 : Level0 r) (hx : ChainPartitionOn I x) :
    InFrame r (fun _ : Bool => partitionRay x) (fun _ : Bool => partitionRay x) fun _ _ => LeveledPartitionParty.entropyInner I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.oneChain

theorem rayVals (h : IsPartyRankLimit F r) (h0 : Level0 r) (hx : ChainPartitionOn I x) : RayVals F I x := by
  have hf := inFrame_ray h0 hx
  refine rayVals_of_rk h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.one_eq (fun _ => partitionRay_zero_eq_zero x) (fun _ => partitionRay_zero_eq_zero x) true hy, stdDev_sq, sub_zero, zero_add]
  · exact hf.twoCol (fun _ => partitionRay_zero_eq_zero x) (fun _ => partitionRay_zero_eq_zero x) true hy β 0

theorem rayVals_mirror (hm : IsMirror F F') (h : IsPartyRankLimit F r) (h0 : Level0 r) (hx : ChainPartitionOn I x) : RayVals F' I x := by
  have hf := inFrame_ray h0 hx
  refine rayVals_of_rk (h.flip hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [flip_one, hf.one_eq_row (fun _ => partitionRay_zero_eq_zero x) (fun _ => partitionRay_zero_eq_zero x) true hy, stdDev_sq, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.twoRow (fun _ => partitionRay_zero_eq_zero x) (fun _ => partitionRay_zero_eq_zero x) true hy β 0)
    refine congrArg NNReal.toReal ((r.flip_N _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.neg]

theorem gaussianTail_le_one_sub {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianTail σ b ≤ 1 - gaussianTail σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : gaussianTail σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gaussianTail]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gaussianTail σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - gaussianTail σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gaussianTail]

end AbcFoundations.Tiling.LevelOne
