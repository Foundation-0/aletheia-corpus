import Ising.PaperII.Results.MagneticField.MagneticTranscendence

/-! # Finite support and differential transcendence -/

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace IsingGalois

/-- A nonzero block weight forces all positions into a finite ball about the root. -/
private theorem finite_block_support {V : Type} (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).Finite)
    (o : V) (β : ℝ) (m : ℕ) :
    (Function.support fun x : Fin m → V ↦ ∑ H ∈ blockGraphs (m + 1),
      mayerWeight G β H (Fin.cons o x : Fin (m + 1) → V)).Finite := by
  classical
  apply (Ising3D.blockEq_finite_support G hG o β m).subset
  intro x hx
  obtain ⟨H, hH, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.mp hx)
  exact ⟨H, (Finset.mem_filter.mp hH).2.1, hn⟩

/-- **C69 (Theorem 6.6).**
Both rooted sums have finite support at every order. The three formal conclusions
for an indeterminate `y` have no real-parameter hypothesis. Only the five specialized
conclusions require a transcendental real `y` in `(0,1)`. -/
theorem magnetic_transcendence_and_block_support :
    (∀ (β : ℝ) (m : ℕ),
      (Function.support fun x : Fin m → CubicSite ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight cubicLattice β H (Fin.cons 0 x : Fin (m + 1) → CubicSite)).Finite ∧
      (Function.support fun x : Fin m → FreeGroup (Fin 3) ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight regularTree6 β H (Fin.cons 1 x : Fin (m + 1) → FreeGroup (Fin 3))).Finite) ∧
    ¬ IsDiffAlgebraic (fSeries.map toE0) ∧
    ¬ IsDiffAlgebraic (calF.map toE0) ∧
    ¬ IsDiffAlgebraic (calB.map toE0) ∧
    ∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ¬ IsDiffAlgebraicOver (PowerSeries.mk fun m ↦ (latticeCorrCoeff (couplingOf y) m : ℂ)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (fy y)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (minusDensity y)) ∧
      ¬ IsDiffAlgebraicOver (calF.map (specAt (y : ℂ))) ∧
      ¬ IsDiffAlgebraicOver (calB.map (specAt (y : ℂ))) := by
  refine ⟨?_, magnetic_transcendence, differential_transcendence.1, differential_transcendence.2, ?_⟩
  · intro β m
    exact ⟨finite_block_support cubicLattice Ising3D.blockEq_cubic_locallyFinite 0 β m,
      finite_block_support regularTree6 Ising3D.blockEq_tree_locallyFinite 1 β m⟩
  · intro y hy0 hy1 hy
    obtain ⟨hI, hf, hρ, hF, hB, _⟩ := magnetic_transcendence_full y hy0 hy1 hy
    exact ⟨hI, hf, hρ, hF, hB⟩

end IsingGalois

end
