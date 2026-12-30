module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Bundle
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod
public import AbcConjecture.Foundations.HarderNarasimhan.FiberTransfer
import AbcConjecture.Foundations.HarderNarasimhan.LevelLimit.Limit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem SL2Structure.hInf_eq_of_bdd (S : SL2Structure M) {m : ℕ} (hS : S.toIntGrading.Bdd m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → FiberFiltration M) (hy : ∀ v ∈ C, ∀ a, S.Stable ((y (rat p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (rat p v) = ω v) (s : OnePoint (ZMod p)) :
    hInf p (C.map (rat p)) (fun v => w v • S.wh v ⊞₂ y v) (rat p s) =
      deltaStarWeighted C ω • S.wh (rat p (weightStarMap C ω s)) ⊞₂ hInf p (C.map (rat p)) y (rat p s) :=
  LevelLimit.hInf_eq_of_bdd p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_of_short {O : ℕ → Lat M} (hO : Tendsto (fun n => FiniteLengthSystem.lg (O n)) atTop (𝓝 0)) {F : Lat M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, FiniteLengthSystem.lg O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem SL2Structure.hInf_eq (S : SL2Structure M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → FiberFiltration M) (hy : ∀ v ∈ C, ∀ a, S.Stable ((y (rat p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (rat p v) = ω v) (s : OnePoint (ZMod p)) :
    hInf p (C.map (rat p)) (fun v => w v • S.wh v ⊞₂ y v) (rat p s) =
      deltaStarWeighted C ω • S.wh (rat p (weightStarMap C ω s)) ⊞₂ hInf p (C.map (rat p)) y (rat p s) := by
  choose O m stable short h₁ h₂ using fun n : ℕ => S.exists_tail (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => FiniteLengthSystem.lg (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => FiniteLengthSystem.length_nonneg₃ _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = deltaStarWeighted C ω • S.wh (rat p (weightStarMap C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, hInf p (C.map (rat p))
      (fun v => inducedFiltration₂ ⊤ (O n) le_top (w v • S.wh v) ⊞₂ inducedFiltration₂ ⊤ (O n) le_top (y v)) (rat p s) =
      inducedFiltration₂ ⊤ (O n) le_top x ⊞₂ hInf p (C.map (rat p)) (fun v => inducedFiltration₂ ⊤ (O n) le_top (y v)) (rat p s) := fun n => by
    obtain ⟨S', bdd, wh, keep⟩ := S.exists_quot (stable n) (h₁ n) (h₂ n)
    simp only [hx, inducedFiltration_smul, ← wh]
    exact S'.hInf_eq_of_bdd p bdd C _ (fun v hv a => keep _ (hy v hv a)) ω w hw s
  rw [← hx]
  generalize C.map (rat (K := K) p) = N, rat (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.wh v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_of_short hO (F := fun O => dist (hInf p N z t) (x ⊞₂ hInf p N y t) -
    dist (inducedFiltration₂ ⊤ O le_top (hInf p N z t)) (inducedFiltration₂ ⊤ O le_top (x ⊞₂ hInf p N y t)))
    (fun O => sub_nonneg.2 (dist_inducedFiltration_le _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using dist_le_dist_inducedFiltration_add _ _ hε
  have e₁ := tendsto_of_short hO (fun _ => dist_nonneg) (sq_hInf p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_of_short hO (fun _ => dist_nonneg) (dist_inducedFiltration_box_le (w v • S.wh v) (y v))
  have e₃ := tendsto_of_short hO (fun _ => dist_nonneg) (sq_hInf p N y t)
  have e₄ := tendsto_of_short hO (fun _ => dist_nonneg) (dist_inducedFiltration_box_le x (hInf p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have lip := hInf_lip p N (fun v => inducedFiltration₂ ⊤ (O n) le_top (z v))
    (fun v => inducedFiltration₂ ⊤ (O n) le_top (w v • S.wh v) ⊞₂ inducedFiltration₂ ⊤ (O n) le_top (y v)) t
  have box := LevelLimit.dist_box_right (inducedFiltration₂ ⊤ (O n) le_top x) (hInf p N (fun v => inducedFiltration₂ ⊤ (O n) le_top (y v)) t)
    (inducedFiltration₂ ⊤ (O n) le_top (hInf p N y t))
  rw [quot] at lip
  have t₁ := dist_triangle_left (inducedFiltration₂ ⊤ (O n) le_top (hInf p N z t)) (inducedFiltration₂ ⊤ (O n) le_top (x ⊞₂ hInf p N y t))
    (hInf p N (fun v => inducedFiltration₂ ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (hInf p N (fun v => inducedFiltration₂ ⊤ (O n) le_top (z v)) t)
    (inducedFiltration₂ ⊤ (O n) le_top (x ⊞₂ hInf p N y t)) (inducedFiltration₂ ⊤ (O n) le_top x ⊞₂ inducedFiltration₂ ⊤ (O n) le_top (hInf p N y t))
  have t₃ := dist_triangle (hInf p N (fun v => inducedFiltration₂ ⊤ (O n) le_top (z v)) t)
    (inducedFiltration₂ ⊤ (O n) le_top x ⊞₂ hInf p N (fun v => inducedFiltration₂ ⊤ (O n) le_top (y v)) t)
    (inducedFiltration₂ ⊤ (O n) le_top x ⊞₂ inducedFiltration₂ ⊤ (O n) le_top (hInf p N y t))
  subst hz
  linarith
end AbcFoundations.JetTheory
