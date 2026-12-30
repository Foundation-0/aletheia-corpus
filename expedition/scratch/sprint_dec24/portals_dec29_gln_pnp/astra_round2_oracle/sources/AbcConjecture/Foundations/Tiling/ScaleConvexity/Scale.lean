module

public import AbcConjecture.Foundations.Tiling.Pencil
import AbcConjecture.Foundations.Tiling.Cuts
import AbcConjecture.Foundations.Preliminaries.Ends.Flip

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ScaleConvexity

theorem exists_tendsto_of_convexOn {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → End A) (β : κ → ℝ) (a : ι → End A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def pen (η : ℝ) : WeightedPlacedTensor := pencil 1 (fun k => ((b k).scale η).up (-β k)) (fun i => ((a i).scale η).up (α i)) m

def scaledPencilPlaces (η : ℝ) : (pencil 1 b a m).V → E2 := (pen b β a α m η).y

def scaledPencilWeights (η : ℝ) : ∀ v, (pencil 1 b a m).X v → ℝ := (pen b β a α m η).wt

theorem pen_eq_pencil_at_scaled (η : ℝ) :
    pen b β a α m η = (pencil 1 b a m).at_ (scaledPencilPlaces b β a α m η) (scaledPencilWeights b β a α m η) (pencil 1 b a m).w0 := rfl

theorem scaledPencilPlaces_mix (x y θ : ℝ) :
    scaledPencilPlaces b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledPencilPlaces b β a α m x + θ • scaledPencilPlaces b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : E2) + !₂[0, 1] = (1 - θ) • ((0 : E2) + !₂[0, 1]) + θ • ((0 : E2) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : E2) = (1 - θ) • (0 : E2) + θ • (0 : E2)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem scaledPencilWeights_mix (x y θ : ℝ) :
    scaledPencilWeights b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaledPencilWeights b β a α m x + θ • scaledPencilWeights b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem ex_unitPencil_convex_scale (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pen b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (pen b β a α m x).ex F 1 + θ * (pen b β a α m y).ex F 1 := by
  have h := WeightedPlacedTensor.ex_convex F (pencil 1 b a m) (scaledPencilPlaces b β a α m x) (scaledPencilPlaces b β a α m y) (scaledPencilWeights b β a α m x)
    (scaledPencilWeights b β a α m y) (pencil 1 b a m).w0 (pencil 1 b a m).w0 hθ one_pos
  rw [← scaledPencilPlaces_mix, ← scaledPencilWeights_mix, ← add_mul, sub_add_cancel, one_mul, ← pen_eq_pencil_at_scaled, ← pen_eq_pencil_at_scaled, ← pen_eq_pencil_at_scaled] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (WeightedPlacedTensor.ex_nonneg ..)
    (WeightedPlacedTensor.ex_nonneg ..) (sub_add_cancel ..))

theorem ex_pencil_eq_ex_unitPencil_div (hF : F.Homog) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (pencil s (fun k => ((b k).scale δ).up (-(s * β k))) (fun i => ((a i).scale δ).up (s * α i)) m).ex F s =
      (pen b β a α m (δ / s)).ex F 1 := by
  rw [pen, ← ex_pencil_scale F hF hs 1 1]
  simp only [EndAlg.scale_up, EndAlg.scale_scale, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem ex_pair_up (s G c d : ℝ) (t u : End A) :
    (pair s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (pair s t u).ex F G := by
  rw [← ex_pencil_one, ← ex_pencil_one, ex_pencil_up]

theorem ex_unitPencil_le_of_pair_bounds {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).rad ≤ R)
    (ha : ∀ i, (a i).rad ≤ R) (hB : ∀ k i, (pair 1 ((b k).scale η) ((a i).scale η)).ex F 1 ≤ B) :
    (pen b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have hrad (e : End A) (he : e.rad ≤ R) (c : ℝ) : ((e.scale η).up c).rad ≤ R :=
    (e.rad_scale hη.1.le).trans_le ((mul_le_of_le_one_left e.rad_nonneg hη.2).trans he)
  rw [WeightedPlacedTensor.ex_rpow F hG one_pos, div_one]
  refine Real.rpow_le_rpow (WeightedPlacedTensor.ex_nonneg ..) ?_ hG.le
  refine (ex_pencil_le F zero_le_one _ _ m (fun k => hrad _ (hb k) _) (fun i => hrad _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [ex_pair_up, WeightedPlacedTensor.ex_rpow F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (WeightedPlacedTensor.ex_nonneg ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end AbcFoundations.Tiling.ScaleConvexity
