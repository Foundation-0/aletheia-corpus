module

public import AbcConjecture.Foundations.JetTheory.Bands.MixedCells.Defs
import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.Offsets

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : Fil.Opp n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem cells_z_eq_intPart : (cell₃ p h j θ ϱ).z = intPart (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).addConst θ) :=
  (isCellular_cells p h j θ ϱ).z
theorem cells_keeps {x} (hx : Fil.Keeps n n' x) : Fil.Keeps (cell₃ p h j θ ϱ).z (cell₃ p h j θ ϱ).z' x :=
  (isCellular_cells p h j θ ϱ).keeps hx
theorem keeps_cells_at_level : Fil.Keeps n n' (cell₃ p h j θ ϱ).z ∧ Fil.Keeps n n' (cell₃ p h j θ ϱ).z' :=
  (isCellular_cells p h j θ ϱ).kept
theorem keeps_cells_of_keeps {u u'} (hu : Fil.Opp u u') (h₁ : Fil.Keeps u u' n) (h₂ : Fil.Keeps u u' n') :
    Fil.Keeps u u' (cell₃ p h j θ ϱ).z ∧ Fil.Keeps u u' (cell₃ p h j θ ϱ).z' :=
  (isCellular_cells p h j θ ϱ).kept_of_keeps hu h₁ h₂
theorem cells_hom (φ : M.toPP.Hom N.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
    (h' : Fil.Opp (FiniteLengthSystem.mapFiltration₂ φ hφ n) (FiniteLengthSystem.mapFiltration₂ φ hφ n')) :
    (cell₃ p h' j θ ϱ).z = FiniteLengthSystem.mapFiltration₂ φ hφ (cell₃ p h j θ ϱ).z ∧
      (cell₃ p h' j θ ϱ).z' = FiniteLengthSystem.mapFiltration₂ φ hφ (cell₃ p h j θ ϱ).z' := by
  have hz : (cell₃ p h' j θ ϱ).z = FiniteLengthSystem.mapFiltration₂ φ hφ (cell₃ p h j θ ϱ).z := by
    rw [cells_z_eq_intPart, cells_z_eq_intPart]
    exact (mapVal_intPart _ _ _ _ _ θ n).symm
  exact ⟨hz, (isCellular_cells p h' j θ ϱ).eq_z' (hz ▸ (opp_mapFiltration_iff φ hφ).2 (cell₃ p h j θ ϱ).opp)
    ((keeps_mapFiltration_iff φ hφ).2 (keeps_cells_at_level h j θ ϱ).2)⟩
theorem dist_cells_le (hM : M.mass = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (cell₃ p h j θ ϱ).z) n ≤ dist n (n.clip ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (cell₃ p h j θ ϱ).z') n' ≤ dist n (n.clip ϱ) + 2 / p ^ j := by
  simpa using (isCellular_cells p h j θ ϱ).dist_le hM (inv_ne_zero (mesh_ne p j) ∘ (inv_inv _).trans)
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩) (ϱ := ϱ) (by rw [mul_comm]; simp)
theorem dist_le_of_d1 (_hM : M.mass = 1) {x y : M.F} {η : ℝ} (hxy : ∀ t, ValLat.d1 (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.clip A) + dist y (y.clip A) + 2 * A * √η :=
  Fil.dist_le_dist_clip_add_of_d1_step_le hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem exists_near_mix (hM : M.mass = 1) (H : Comm₂ α α' β β') (hβ : Fil.Opp β' β) (ξ : StrongCurve₂ p M)
    (hξ : ∀ t, Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') (ξ.fib t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϱ₀ J : ℕ, 0 < J ∧ ∀ ϱ ≥ ϱ₀, ∀ j, ∃ (e : HarderNarasimhan.Cells M) (c : Fin J → HarderNarasimhan.Cells M),
      (∀ S, Fil.KeepsSub (α ⊞₂ β) (α' ⊞₂ β') S → Fil.KeepsSub e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = intPart R (κ • (α ⊞₂ β))) ∧
      (∀ i, IsMix e (c i) fun m => cell₃ p H.opp₁ j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.curveFiltrationGradedFiber j s (c i)) (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨ϱ₀, J, hJ, main⟩ := exists_near_isMix (p := p) hM H hβ ξ hξ s hε
  refine ⟨ϱ₀, J, hJ, fun ϱ hϱ j => ?_⟩
  obtain ⟨e, c, κ, R, -, he, hc, near⟩ := main ϱ hϱ j
  exact ⟨e, c, he.keepsSub, ⟨κ, R, by rw [he.z, Fil.addConst_zero]⟩, hc, near⟩
theorem exists_offsets (hM : M.mass = 1) (H : Comm₂ α α' β β') (hβ : Fil.Opp β' β) (ξ : StrongCurve₂ p M)
    (hξ : ∀ t, Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') (ξ.fib t)) (s : OnePoint K) (d : FiniteLengthSystem.Degen M N)
    (hd : Fil.Opp (d.fil (α ⊞₂ β)) (d.fil (α' ⊞₂ β'))) (z : N.F)
    (hz : Fil.Keeps (d.fil (α ⊞₂ β)) (d.fil (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϱ₀ : ℕ, ∀ ϱ ≥ ϱ₀, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j θ' ϱ))) z - ε ≤ ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p H.opp₁ j θ ϱ))) z := by
  obtain ⟨ϱ₀, main⟩ := exists_offset_inner_gradedFiber_le (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨ϱ₀, fun ϱ hϱ j => (main ϱ hϱ j).imp fun θ hθ => ⟨hθ.1, θ, hθ⟩⟩

end AbcFoundations.JetTheory
