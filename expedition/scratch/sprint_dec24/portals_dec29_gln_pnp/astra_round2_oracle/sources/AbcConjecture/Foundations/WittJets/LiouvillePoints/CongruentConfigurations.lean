module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality
public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables
import AbcConjecture.Foundations.WittJets.LiouvillePoints.CongruentVariables.HybridOneVariableExchange
import AbcConjecture.Foundations.WittJets.LiouvillePoints.CongruentVariables.CongruentConfigurations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace Regime
variable {R : Regime} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_hybrid {Z Z₂ : σ → IntVariableSeq} {z} (h : R.Config Z z) (h₂ : R.Config Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.Congr (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → IntVariableSeq, (∀ α, R.Congr (Q α) (Z α) (Z₃ α) ∧ R.Congr (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.Config (s.piecewise Z₃ Z) z ∧ R.Config (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, cC, hZ, hZ₂⟩ := FreshCopies.exists_hybrid_on h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨cC α, FreshCopies.congr_trans (FreshCopies.congr_symm (hc α)) (cC α)⟩,
    fun s => ⟨hZ s s.subset_univ, hZ₂ s s.subset_univ⟩⟩

end Regime

namespace LimData
variable {R : Regime} (W : LimData R)

theorem dist_nu_congr_ord {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → IntVariableSeq}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) → W.Good 𝔖 P → (∀ α, Tower R 𝔖 (z α)) → R.Config Z z →
      R.Config Z₂ z → (∀ α, R.Congr (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (ordWt o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (ordWt o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [FreshCopies.eventually_small_steps (32 * R.n * T * W.z2) (64 * R.n ^ 2 * W.z2)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.z2))) hη] with r ⟨δ, hδ0, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, cC, hC⟩ := Regime.exists_hybrid h h₂ _ (fun α => AlmostIsometry.mul_pow_le_exp hP (h.2.1 α) (k α)) hc
  have hδ' : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.z2 ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.z2)) = √(Fintype.card σ * (T ^ 2 * W.z2)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := FreshCopies.dist_hybrid_le W hP hg hz o k (fun s => (hC s).1) (fun α => (cC α).1) hk hδ0 hδ' (by positivity) he
  have right := FreshCopies.dist_hybrid_le W hP hg hz o k (fun s => (hC s).2) (fun α => (cC α).2) hk hδ0 hδ' (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end LimData
end AbcFoundations.Heights
