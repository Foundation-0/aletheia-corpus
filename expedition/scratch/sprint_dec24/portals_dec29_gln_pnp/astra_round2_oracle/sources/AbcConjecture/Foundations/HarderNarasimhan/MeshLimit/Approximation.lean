module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeshLimit
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure Concl (L : OnePoint K → FiberFiltration M) (Y : Set (FiberFiltration M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → FiberFiltration M), (∀ v ∈ C, y (rat p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (rat p v) = ω v) → ∀ s,
      hInf p (C.map (rat p)) (fun v => w v • L v ⊞₂ y v) (rat p s) =
        deltaStarWeighted C ω • L (rat p (weightStarMap C ω s)) ⊞₂ hInf p (C.map (rat p)) y (rat p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → Par (L (rat p s)) (L (rat p s')) y

structure Approx (L : OnePoint K → FiberFiltration M) (Y : Set (FiberFiltration M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → FiberFiltration M), (∀ v ∈ C, y (rat p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (rat p v) = ω v) → ∀ s,
      dist (hInf p (C.map (rat p)) (fun v => w v • L v ⊞₂ y v) (rat p s))
        (deltaStarWeighted C ω • L (rat p (weightStarMap C ω s)) ⊞₂ hInf p (C.map (rat p)) y (rat p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + deltaStarWeighted C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |ip y (L (rat p s)) + ip y (L (rat p s'))| ≤ 2 * nrm y * ε

private theorem nonpos_of_le_mul {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem Concl.of_approx {L : OnePoint K → FiberFiltration M} {Y : Set (FiberFiltration M)} (h : ∀ ε > 0, Approx p L Y ε) : Concl p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (nonpos_of_le_mul fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (nonpos_of_le_mul fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem Concl.approx {L L' : OnePoint K → FiberFiltration M} {Y : Set (FiberFiltration M)} {ε : ℝ} (h : Concl p L' Y)
    (near : ∀ s, dist (L' (rat p s)) (L (rat p s)) ≤ ε) : Approx p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (rat p v) ⊞₂ z) (a • L (rat p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (dist_box _ _ _ _).trans (by rw [dist_self, add_zero, HCone.dist_smul]; gcongr; exact near v)
    have lip := hInf_lip p (C.map (rat p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (rat p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at lip
    refine (dist_triangle_left _ _ _).trans (add_le_add (lip.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => hw v hv ▸ box _ _ _
  par y hy s s' ne := by
    have lip : ∀ v, |ip y (L' (rat p v)) - ip y (L (rat p v))| ≤ nrm y * ε := fun v =>
      (abs_coneInner_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left (near v) (nrm_nonneg y))
    have zero : ip y (L' (rat p s)) + ip y (L' (rat p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (lip s), abs_le.1 (lip s')]

theorem Approx.of_mapFiltration {M' : FiniteLengthSystem.{0} K} {φ : M.toPP.Hom M'.toPP}
    {hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A} {L : OnePoint K → FiberFiltration M} {Y : Set (FiberFiltration M)}
    {ε : ℝ} (h : Approx p (fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (L v)) (FiniteLengthSystem.mapFiltration₂ φ hφ '' Y) ε) : Approx p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (FiniteLengthSystem.isometry_mapFiltration₂ φ hφ).dist_eq]
    simp only [← hInf_hom, FiniteLengthSystem.mapFiltration_box, FiniteLengthSystem.mapFiltration_smul₂]
    exact h.fibre C _ (fun v hv => ⟨_, hy v hv, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [FiniteLengthSystem.product_mapF, FiniteLengthSystem.product_mapF, nrm, ← FiniteLengthSystem.mapFiltration_zero₂ φ hφ, (FiniteLengthSystem.isometry_mapFiltration₂ φ hφ).dist_eq] at this

theorem Concl.mono {L : OnePoint K → FiberFiltration M} {Y Y' : Set (FiberFiltration M)} (h : Concl p L Y) (le : Y' ⊆ Y) : Concl p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hv => le (hy v hv), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem deltaStarWeighted_pow_mul (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    deltaStarWeighted C (fun v => p ^ j * ω v) = p ^ j * deltaStarWeighted C ω ∧
      (0 < deltaStarWeighted C ω → weightStarMap C (fun v => p ^ j * ω v) = weightStarMap C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨gap, line⟩ := deltaStarWeighted_mul C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [gap, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem Concl.inv_smul {L : OnePoint K → FiberFiltration M} {Y : Set (FiberFiltration M)} (h : Concl p L Y) (j : ℕ) :
    Concl p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨gap, line⟩ := deltaStarWeighted_pow_mul C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at gap line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v hv => by rw [hw v hv]) s, gap, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (deltaStarWeighted C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, HCone.zero_smul, HCone.zero_smul]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).smul_left _
end AbcFoundations.JetTheory.MeshLimit
