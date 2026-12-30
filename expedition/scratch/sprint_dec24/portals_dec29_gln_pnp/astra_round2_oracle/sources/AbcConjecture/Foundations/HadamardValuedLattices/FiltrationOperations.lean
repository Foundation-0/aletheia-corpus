module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationCone
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.Cone
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.DistanceIntegrals
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.Closed

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
open HCone
theorem box_eq_sum (x y : Fil L) : x ⊞₂ y = sum x y := by
  have left : dist x (scale (1 / 2) (sum x y)) ≤ 1 / 2 * dist x y := (FilGeometry.dist_half_sum x y).le
  have right : dist (scale (1 / 2) (sum x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, sum_comm, FilGeometry.dist_half_sum, dist_comm]; linarith
  rw [box, Hadamard.mid, ← Hadamard.geo_unique (by norm_num) left right, ← smul_def, ← mul_smul]
  norm_num
theorem box_step (x y : Fil L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [box_eq_sum, sum_step]
theorem ip_eq_integral_law2 (x y : Fil L) : ip x y = ∫ p, p.1 * p.2 ∂law2 x y := by
  rw [ip, nrm, nrm, zero_def, FilGeometry.dist_const_zero_sq, FilGeometry.dist_const_zero_sq, FilGeometry.dist_sq_filtrationInner, ← filtrationInner]
  ring
theorem law_box (x y : Fil L) : (x ⊞₂ y).law = (law2 x y).map fun p => p.1 + p.2 := by
  rw [box_eq_sum, law_sum]
theorem choquet_box (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : Fil L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    choquet deg x + choquet deg y ≤ choquet deg (x ⊞₂ y) := by
  rw [box_eq_sum]
  exact choquet_sum deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem lipschitzWith_one_clip (A : ℝ≥0) : LipschitzWith 1 (clip A : Fil L → Fil L) := FilGeometry.lipschitzWith_one_clip₂ A
theorem dist_clip_sq (A : ℝ≥0) (x : Fil L) : dist x (x.clip A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.law :=
  FilGeometry.dist_clip_sq A x
theorem dist_round {δ θ : ℝ} (hδ : 0 < δ) (x : Fil L) : dist x (x.round δ θ hδ) ≤ δ * √(mass L) :=
  FilGeometry.dist_round hδ x
theorem choquet_box_on (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Fil L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    choquet deg x + choquet deg y ≤ choquet deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [box_eq_sum]
  exact ⟨choquet_sum deg P h0 sup hx hy hx' hy', sum_step_mem hx hx' hy'⟩
theorem box_mono {x x' y y' : Fil L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [box_eq_sum, box_eq_sum]; exact FilGeometry.sum_mono h h'
theorem law2_box (x y : Fil L) : law2 x (x ⊞₂ y) = (law2 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [box_eq_sum, law2_sum]
theorem box_const (x : Fil L) (c : ℝ) : x ⊞₂ const c = x.addConst c := by rw [box_eq_sum, FilGeometry.sum_const]
theorem addConst_box (x y : Fil L) (c : ℝ) : x.addConst c ⊞₂ y = (x ⊞₂ y).addConst c := by
  rw [box_eq_sum, box_eq_sum, FilGeometry.addConst_sum]
theorem comp_box_comp (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (h : Lev (φ + ψ)) (x : Fil L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [box_eq_sum, FilGeometry.comp_sum_comp]
theorem comp_box_assoc (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (h : Lev (φ + ψ)) (V x : Fil L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [box_eq_sum, box_eq_sum, box_eq_sum, FilGeometry.comp_sum_assoc]
theorem comp_id (h : Lev id) (x : Fil L) : comp id h x = x := FilGeometry.comp_id h x
theorem smul_eq_comp (t : ℝ≥0) (h : Lev fun a => t * a) (x : Fil L) : t • x = comp _ h x := FilGeometry.scale_eq_comp t h x
theorem clip_eq_comp (A : ℝ≥0) (h : Lev fun a => max (-A) (min A a)) (x : Fil L) : clip A x = comp _ h x :=
  FilGeometry.clip_eq_comp A h x
theorem dist_comp_sq (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (x : Fil L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.law := FilGeometry.dist_comp_sq φ ψ hφ hψ x
theorem comp_lip {φ : ℝ → ℝ} (h : Lev φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Fil L → Fil L) := FilGeometry.comp_lip h hK
theorem tendsto_clip (x : Fil L) : Tendsto (fun A : ℝ≥0 => clip A x) atTop (𝓝 x) := FilGeometry.tendsto_clip x
theorem dist_le_of_le {x y : Fil L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.addConst δ) (h₂ : y ≤ x.addConst δ) :
    dist x y ≤ δ * √(mass L) := FilGeometry.dist_le_of_le hδ h₁ h₂
theorem isClosed_le : IsClosed {p : Fil L × Fil L | p.1 ≤ p.2} := FilGeometry.isClosed_le
theorem isClosed_steps {S : Set L} (hS : ValLat.cl S ⊆ S) : IsClosed {x : Fil L | ∀ a, x.step a ∈ S} :=
  FilGeometry.isClosed_steps hS
end Fil

end AbcFoundations
