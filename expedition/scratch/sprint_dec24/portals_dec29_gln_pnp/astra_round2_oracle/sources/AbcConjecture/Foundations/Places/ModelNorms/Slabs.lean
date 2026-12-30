module

public import AbcConjecture.Foundations.Places.ModelNorms.Rays
import AbcConjecture.Foundations.Places.SlabBounds.Slab
import AbcConjecture.Foundations.Places.SlabBounds.Spans
import AbcConjecture.Foundations.Places.EnfloCube.RealAnalysis
import AbcConjecture.Foundations.HadamardValuedLattices.LevelFunctions.FiltrationOfLaw

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N}

namespace VolumeRealization
variable (R : VolumeRealization Q f)
variable (hQ : IsLeveledPartitionClass Q) (hf : Laws Q f) (hp : PairLaw Q f) {x : LeveledPartitionParty N}
include hQ hf hp
theorem integral_slab_le_and_le_integral_rank {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ) (hs : s.Valid Q) :
    Integrable (fun b => R.T.rk (R.T.sat (R.raySpanAtHeight s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.ell (R.raySpanAtHeight s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.ell (R.raySpanAtHeight s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.scale ξ) ∧
      f (s.scale ξ) ≤ ξ * ∫ b, (R.T.rk (R.T.sat (R.raySpanAtHeight s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_rank_saturation_slab hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_ell_slab_div hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.scale ξ).Valid Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.raySpanAtHeight (s.scale ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.raySpanAtHeight s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.raySpanAtHeight s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.raySpanAtHeight_scale hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.ell S φ / φ) ▸ R.integral_ell_slab_sub_card_mul_le hQ hf hp hs' hφ,
    rescale (fun S => R.T.rk (R.T.sat S)) ▸ R.le_integral_rank_saturation_slab hQ hf hp hs'⟩
end VolumeRealization

namespace VolumeRealization
variable (R : VolumeRealization Q J) (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : Sys N ρ κ} {x : LeveledPartitionParty N}
include hQ h

private theorem pure_slab_of_valid (hs : s.Valid Q) (b : ℝ) : R.T.Pure (R.raySpanAtHeight s b) := by
  have ho := R.slab_le_o_pow hQ h.laws h.pair hs b
  refine (Closed.pure_iff_ell (R.raySpanAtHeight_mem hQ h.laws h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [Closed.ell, Closed.uniformizerPow_zero Closed.o_mem_C, R.T.rel_of_le ho, ENNReal.toReal_zero, zero_mul]
  have e := R.ell_span_congr hQ h.laws h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.scale c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, LeveledPartitionParty.leveledPartitionParty_scale_zero hc⟩ c hc
    (fun v a ξ β hξ hv => by
      rw [← h.scale ⟨v, fun i => (a i).1.scale (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), hv⟩]
      simp only [Sys.scale, LeveledPartitionParty.scale_scale, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.ray_scale hQ h.laws h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem eq_integral_rk (hs : s.Valid Q) :
    J s = ∫ b, (R.T.rk (R.raySpanAtHeight s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have bounds := fun ξ hξ => ((R.integral_slab_le_and_le_integral_rank hQ h.laws h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [SlabBounds.sat_eq_of_pure (R.pure_slab_of_valid hQ h hs _), div_one] at bounds
  refine le_antisymm ?_ (EnfloCube.le_of_forall_mul_sub_le fun ξ hξ => (bounds ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (bounds 1 one_pos).2

variable (r : R.T.Residue ℚ)

private theorem isFil_ray (hx : Q x) : IsFil (L := r.M.Sub Unit) fun b => r.ρ (R.ray x b) := by
  have meas : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine LevelFunctions.isFil_of_law (fun _ _ le => r.ρ.mono (R.antitone_ray hQ h.laws h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) meas.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.pure_ray hQ h.laws h.pair hx b
    rw [FiniteLengthSystem.val_eq_length, r.length_residue _ pure.1 pure.2.1, rk, map_measureReal_apply meas measurableSet_Ici]
    rfl
  · rw [FiniteLengthSystem.mass_eq, r.mass, map_measureReal_apply meas .univ, Set.preimage_univ, probReal_univ]

end VolumeRealization

theorem VolumeRealization.exists_rep (R : VolumeRealization Q J) (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) :
    ∃ (M : FiniteLengthSystem.{0} ℚ) (F : LeveledPartitionParty N → M.F), Rep Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.exists_residue_rat (R.atZero hQ h)
  let F : LeveledPartitionParty N → r.M.F := fun x => if hx : Q x then Fil.of _ (R.isFil_ray hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.ray x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, Fil.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.ray_zero hQ h.laws h.pair, Fil.zero_step]
    split_ifs
    · rw [← PP.Sub.pow_unit R.T.o, r.ρ_o]
    · exact RkLat.eq_bot_of_val ((r.length_residue _ Closed.pure_bot.1.1 bot_le).trans Closed.pure_bot.2).le
  · have pure := fun i b => (R.pure_ray hQ h.laws h.pair (hs.1 i) b).1
    rw [joinDeg_eq, jd, R.eq_integral_rk hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [joinDegreeIntegrand, colSpan_eq_span, step (hs.1 _)]
    rw [← r.ρ_span _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.length_residue _ (R.raySpanAtHeight_mem hQ h.laws h.pair hs b) (R.slab_le_o_pow hQ h.laws h.pair hs b)]
    rfl
theorem IsModel.exists_rep (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) :
    ∃ (M : FiniteLengthSystem.{0} ℚ) (F : LeveledPartitionParty N → M.F), Rep Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.WordClosure (stepsOf Q F) ι = Set.univ :=
  let ⟨R⟩ := exists_fReal hQ h h.under
  let ⟨_, _, r⟩ := R.exists_rep hQ h
  r.exists_gen hQ h

end AbcFoundations
