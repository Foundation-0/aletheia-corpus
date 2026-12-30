module

public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
public import AbcConjecture.Foundations.Tiling.StepTarget.Expansion

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.StepTarget

variable {F : Flat} {I : Finset Bit} {x : LeveledPartitionParty Bit} {j : ℕ}

theorem eventually_nonempty (I : Finset Bit) : ∀ᶠ j in (hy : Filter ℕ), Nonempty (Words I j) :=
  ((eventually_ge_atTop #I).mono fun _ => Words.nonempty).filter_mono Nat.hyperfilter_le_atTop

theorem partyEnd_ne [Nonempty (Words I j)] (x : LeveledPartitionParty Bit) : ∃ ω, (partyEnd I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (Words I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (partyEnd I j x).T ω (Option.rec ω fun e => ω.lab (x e)) = 0 := congrFun h _
  simp [partyEnd, partyEndAtLevels] at h1

theorem tendsto_rad_ray (I : Finset Bit) (x : LeveledPartitionParty Bit) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((partyEnd I j x).scale a).rad) atTop (𝓝 0) := by
  simpa only [End.rad_scale _ ha, mul_zero] using (tendsto_rad_partyEnd I x).const_mul a

theorem tendsto_ex_ray (hF : F.Homog) (hx : x.Plus) (hv : RayVals F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (pair s (End.plain _) ((partyEnd I j x).scale (s * a))).ex F s) hy
      (𝓝 (Real.exp (a ^ 2 * stdDev I x ^ 2 / 2))) := by
  refine (hv.one a ha).congr fun j => ?_
  have h := WeightedPlacedTensor.ex_scale F (G := 1) hF (pair 1 (End.plain _) ((partyEnd I j x).scale a)) hs
  rw [← pair_scale, plain_scale_eq, scale_scale, mul_one] at h
  rw [h]
  exact le_antisymm (WeightedPlacedTensor.Img.ex_le F (pair_img (End.Img.refl _) (partyEnd_pray hx ha).1) one_pos)
    (WeightedPlacedTensor.Img.ex_le F (pair_img (End.Img.refl _) (partyEnd_pray hx ha).2) one_pos)

theorem tendsto_rv_pair_partyEnd_scale (hF : F.Homog) (hx : x.Plus) (hv : RayVals F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (pair s (End.plain _) ((partyEnd I j x).scale (s * a))).rv F) hy
      (𝓝 (s * (a ^ 2 * stdDev I x ^ 2 / 2))) := by
  have h := ((tendsto_ex_ray hF hx hv hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((eventually_nonempty I).mono fun j hj => ?_)
  beta_reduce
  rw [ex_eq F (pair_plain_ne s (by exact partyEnd_ne x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendsto_ex_two (hF : F.Homog) (hx : x.Plus) (hv : RayVals F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (twoPencil s ((partyEnd I j x).scale (s * a)) (s * β)).ex F s) hy
      (𝓝 (twoVal (a * stdDev I x) β 0)) := by
  refine (hv.two a ha β).congr fun j => ?_
  have h := ex_pencil_scale F hF hs 1 1 (fun _ : Unit => End.plain _)
    (fun o : Bool => if o then ((partyEnd I j x).scale a).up β else End.plain _) fun _ _ => 1
  simp only [apply_ite (End.scale · s), plain_scale_eq, up_scale, scale_scale, mul_one] at h
  rw [twoPencil, h]
  refine le_antisymm (WeightedPlacedTensor.Img.ex_le F (pencil_img (fun _ => End.Img.refl _) (fun o => ?_) _) one_pos)
    (WeightedPlacedTensor.Img.ex_le F (pencil_img (fun _ => End.Img.refl _) (fun o => ?_) _) one_pos)
  · cases o
    · exact End.Img.refl _
    · exact (partyEnd_pray hx ha).1.up le_rfl
  · cases o
    · exact End.Img.refl _
    · exact (partyEnd_pray hx ha).2.up le_rfl

end AbcFoundations.Tiling.StepTarget
