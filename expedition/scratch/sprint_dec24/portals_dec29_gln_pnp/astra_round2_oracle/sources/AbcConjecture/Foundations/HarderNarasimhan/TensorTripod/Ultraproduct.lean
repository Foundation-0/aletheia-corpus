module

public import AbcConjecture.Foundations.HarderNarasimhan.FiberTransfer
public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.FiniteProducts
public import AbcConjecture.Foundations.HadamardValuedLattices.UltraproductMaps

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod
open HCone HarderNarasimhan PP FiniteLengthSystem

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {N : Type u} [RkLat N]
  (U : RkLat.IsUltra 𝒰 L N) {x y z : ∀ i, Fil (L i)} (hx : Fil.UniformlySquareIntegrable 𝒰 x)
include hx

theorem opp_lim (hy : Fil.UniformlySquareIntegrable 𝒰 y) (h : ∀ i, Fil.Opp (x i) (y i)) : Fil.Opp (U.lim x) (U.lim y) := by
  rw [Fil.Opp, ← (U.lim_box hx hy).2, funext h]
  exact (U.lim_const 0).2

theorem keeps_lim (hy : Fil.UniformlySquareIntegrable 𝒰 y) (hz : Fil.UniformlySquareIntegrable 𝒰 z) (o : ∀ i, Fil.Opp (x i) (y i))
    (h : ∀ i, Fil.Keeps (x i) (y i) (z i)) : Fil.Keeps (U.lim x) (U.lim y) (U.lim z) := by
  have lim := (U.tendsto_inner_lim hz hx).add (U.tendsto_inner_lim hz hy)
  simp only [fun i => ((o i).keeps_iff (z i)).1 (h i)] at lim
  exact ((opp_lim U hx hy o).keeps_iff _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem law_lim_le {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), Spread (x i).law g m)
    (a : ℝ) : (U.lim x).law {a} ≤ m := by
  have up : (U.lim x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.lim_step hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.lim x).step (a - g / 2 + g) := by
    rw [U.lim_step hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_val fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_val fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← law_Ico (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, law_Ico _ (by linarith)]
  linarith [Fil.val_mono up, Fil.val_mono low]
end Ultra

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → FiberFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, Stage p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem uniformIntegrable_stage (s : OnePoint K) : Fil.UniformlySquareIntegrable 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((Fil.tendsto_dist_clip (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, near⟩ := (S i).tail s A
  have := Fil.dist_clip_le_two_mul_of_within (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem exists_limit (spread : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), Spread (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass = 1) : ∃ (M' : FiniteLengthSystem.{0} K) (φ : M.toPP.Hom M'.toPP)
      (hφ : ∀ A : M.Sub Unit, lg (M := M') (φ.app Unit A) = lg A) (L' : OnePoint K → FiberFiltration M'),
      Tripod p L' ∧ Atomless p L' ∧ (∀ s, dist (L' s) (mapFiltration₂ φ hφ (L s)) ≤ ρ) ∧
      ∀ y, KeptByThreeGradings L y → KeptByThreeGradings L' (mapFiltration₂ φ hφ y) := by
  have hC : ∀ i, (S i).N.mass ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := exists_ultra 𝒰 (fun i => (S i).N) 1 hC
  have ui := uniformIntegrable_stage (𝒰 := 𝒰) S hr
  have hφ := U.keepsLg_homOf (.of_forall fun i => length_hom (S i).φ (S i).length_phi) Unit
  have ui' : ∀ y, Fil.UniformlySquareIntegrable 𝒰 fun i => mapFiltration₂ (S i).φ (S i).length_phi y := fun y =>
    .of_const_law (.of_forall fun i => Fil.law_mapVal _ _ _ y)
  have diag : ∀ y, mapFiltration₂ _ hφ y = U.lim fun i => mapFiltration₂ (S i).φ (S i).length_phi y := fun y =>
    (U.toRkLat Unit).lim_of_map _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.lim fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => keptThree_of_keeps_imp p fun s s' h k => ?_⟩
  · exact opp_lim _ (ui _) (ui _) fun i => (S i).tripod.opp s s' h
  · rw [hInf_lim p _ _ U hC (fun v i => (S i).T v) fun v _ => ui v]
    simp only [fun i => (S i).tripod.unstable₂ s]
  · have : IsProbabilityMeasure (L (rat p s)).law := isProbabilityMeasure_iff_real.2 ((Fil.law_univ _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := spread n
    exact law_lim_le _ (ui _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.conv_left _) a
  · rw [diag]
    exact le_of_tendsto' ((U.toRkLat Unit).tendsto_dist (ui s) (ui' _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact keeps_lim _ (ui _) (ui _) (ui' y) (fun i => (S i).tripod.opp s s' h) fun i => (S i).keeps s s' y h k
end AbcFoundations.JetTheory.TensorTripod
