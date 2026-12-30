module

public import AbcConjecture.Foundations.Models.LiouvilleClasses
import AbcConjecture.Foundations.Spectral.Polygon.ConvexHull
import AbcConjecture.Foundations.Spectral.Polygon.InscribedPath

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Flat
open Tiling Tiling.SupportFunction Spectral.Polygon Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem V1_eq (y : V → E2) : V1 y = HalfPerimeter (Set.range y) := by
  simp only [V1, HalfPerimeter, supp_range_eq_iSup]

private theorem supp_neg (y : V → E2) (θ : ℝ) :
    supp (Set.range fun v => -y v) θ = supp (Set.range y) (θ + π) := by
  have h : ∀ v, dirForm θ (-y v) = dirForm (θ + π) (y v) := fun v => by
    rw [dirForm_add_pi, ← zero_sub, dirForm_sub, dirForm_zero, zero_sub]
  exact le_antisymm (supp_range_le fun v => h v ▸ le_supp_range y v _)
    (supp_range_le fun v => h v ▸ le_supp_range (fun v => -y v) v θ)

theorem V1_neg (y : V → E2) : V1 (fun v => -y v) = V1 y := by
  have h := two_mul_halfPerimeter_eq_half_circles (isBounded_range y) π
  have hc := continuous_supp_range y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [V1_eq, V1_eq, HalfPerimeter]
  simp only [supp_neg]
  rw [intervalIntegral.integral_comp_add_right (supp (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def thick (y : V → E2) (δ : ℝ) (q : V × Bool × Bool) : E2 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem le_supp_thick (y : V → E2) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    dirForm θ (y v) + δ ≤ supp (Set.range (thick y δ)) θ := by
  refine le_trans ?_ (le_supp_range (thick y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have hone : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [thick, dirForm_add, dirForm_mk, habs, habs]
  linarith [mul_le_mul_of_nonneg_left hone hδ]

private theorem intrinsicVolume_thick_le (y : V → E2) {δ : ℝ} (hδ : 0 ≤ δ) :
    HalfPerimeter (Set.range (thick y δ)) ≤ HalfPerimeter (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine firstIntrinsicVolume_le_of_supportFunction_le (isBounded_range _) (isBounded_range y) 0 _ fun θ => supp_range_le fun q => ?_
  rw [thick, dirForm_add, dirForm_mk, dirForm_zero]
  linarith [le_supp_range y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem exists_path (y : V → E2) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → E2),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (V1 y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, hvar, hnear⟩ := exists_inscribed (thick y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convexHull_of_dirForm ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := hnear θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [le_supp_thick y hδ.le v θ]⟩
  · have h1 := length_le_of_variation_le (isBounded_range _) hvar
    have h2 := intrinsicVolume_thick_le y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, V1_eq]
    linarith

private theorem exists_half_width (y : V → E2) (θ : ℝ) : ∃ q : V × V,
    supp (Set.range y) θ + supp (Set.range y) (θ + π) = 2 * dirForm θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_far y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, hv⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).supp_eq, (hP (θ + π)).supp_eq, ← hu, ← hv, dirForm_add_pi, midpoint_eq_smul_add, dirForm_smul,
    ← sub_eq_add_neg (y u), dirForm_sub, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem dirForm_zonotope_le {n : ℕ} (e : Fin n → E2) (b : Fin n → Bool) (θ : ℝ) :
    4 * dirForm θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |dirForm θ (e i)| := by
  have hsum : ∀ f : Fin n → E2, dirForm θ (∑ i, f i) = ∑ i, dirForm θ (f i) := fun f =>
    map_sum (⟨⟨dirForm θ, dirForm_zero θ⟩, dirForm_add θ⟩ : E2 →+ ℝ) f univ
  rw [neg_add_eq_sub, dirForm_sub, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [dirForm_smul, dirForm_smul]
    linarith [le_abs_self (dirForm θ (e i))]
  · rw [dirForm_smul, dirForm_zero]
    linarith [neg_le_abs (dirForm θ (e i))]

theorem exists_zonotope (y : V → E2) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : E2) (s : Fin n → E2),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ V1 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, hvar, hnear⟩ := exists_inscribed y (div_pos hε pi_pos)
  let e : ℕ → E2 := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine mem_convexHull_of_dirForm (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := exists_half_width y θ
    have h1 := dirForm_zonotope_le (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |dirForm θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [hvar θ]⟩
  · have hlen := le_length_of_le_variation (isBounded_range y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := hnear φ
      obtain ⟨j, hj, h2⟩ := hnear (φ + π)
      have h3 := two_mul_sub_le_variation (fun i => dirForm φ (p i)) (congrArg _ hclosed) hi hj
      rw [dirForm_add_pi] at h2
      simp only [e, dirForm_sub]
      linarith [le_abs_self (dirForm φ (p i) - dirForm φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), V1_eq]
    linarith

end Flat

end AbcFoundations
