import AbcConjecture.NumberFields.Effective.FreeScale.Statement

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale.FreeScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

private theorem windowPrimes_bounds {J : ℝ} (hJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ windowPrimes J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem levZeta : LevZeta := by
  intro A d n W P hP
  have hJ : (0 : ℝ) ≤ W.J := by linarith [W.hBig.J_ge]
  obtain ⟨h, h'⟩ := windowPrimes_bounds hJ hP
  obtain ⟨𝒥, h𝒥, -⟩ := W.tiled.jets
  have eq := (h𝒥 P h h').2
  have B := W.beside P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact isZeta_tile (𝒥 P h h') (lamOf W.b W.t) (eta_mem W.tiled.large) fun x hx =>
      ⟨(W.tiled.mem x hx).1, (W.tiled.mem x hx).2.trans (by exact_mod_cast le_lamOf)⟩
  · refine (B.near E a hE).trans (le_of_eq ?_)
    simp only [FreeScaleData.eXW]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end AbcNumberFields.E.FreeScale.FreeScaleData
