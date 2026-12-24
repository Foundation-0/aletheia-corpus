/- Reading edition
Establishes basic facts about double suprema over finite index families and uses them to
characterize the log-determinant supremum through bounds on all square minors.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

namespace DeterminantSup

theorem le_double_supr {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : f i j ≤ ⨆ (i : ι) (j : κ i), f i j :=
  (le_ciSup (Set.finite_range (f i)).bddAbove j).trans
    (le_ciSup (Set.finite_range fun i => ⨆ j, f i j).bddAbove i)

theorem double_supr_le_iff {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (⨆ (i : ι) (j : κ i), f i j) ≤ a ↔ ∀ i j, f i j ≤ a := by
  constructor
  · intro h i j
    exact (le_double_supr f i j).trans h
  · intro h
    exact Real.iSup_le (fun i => Real.iSup_le (h i) ha) ha

end DeterminantSup

open DeterminantSup in
theorem determinant_sup_proof : DeterminantSupStep := by
  intro k _ v s r b u n hnPos h1
  set S := ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
    v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det with hS4
  have hLogDef : logSupDividedDifferenceDet v b u n = Real.log S := rfl
  have hS1 : 1 ≤ S := by
    have h0 : ∀ σ : (Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s),
        v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det = 1 := by
      intro σ
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      rw [Matrix.det_isEmpty, h1]
    have hNonempty : Nonempty ((Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s)) := by
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      infer_instance
    obtain ⟨witness⟩ := hNonempty
    rw [← h0 witness]
    exact le_double_supr (fun (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)) =>
      v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det) 0 witness
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  refine ⟨hLogDef ▸ Real.log_nonneg hS1, fun y => ?_⟩
  rw [hLogDef, Real.log_le_iff_le_exp hS0, hS4, double_supr_le_iff _ (Real.exp_pos y).le]
  constructor
  · intro h q hq σ τ
    exact h ⟨q, Nat.lt_succ_of_le hq⟩ (σ, τ)
  · intro h q σ
    exact h q.1 (Nat.lt_succ_iff.mp q.2) σ.1 σ.2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
