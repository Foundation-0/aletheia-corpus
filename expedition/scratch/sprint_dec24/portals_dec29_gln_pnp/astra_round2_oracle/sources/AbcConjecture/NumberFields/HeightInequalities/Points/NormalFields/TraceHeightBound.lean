import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open AbcNumberFields.V.Four
open AbcNumberFields.Extra.Towers.Normal.NormalFields (trace_bound_le thousand_le)

namespace LambdaBounds

theorem one_le_eliminantSize (M g : ℕ) : 1 ≤ Chevalley.eliminantSize M g := by
  unfold Chevalley.eliminantSize
  exact Nat.one_le_pow _ _ (by omega)

theorem traceHeight_le (P E Gr H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (hSG : S ≤ Gr * (Gr * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + Gr ^ 2) * (H + e₀) := by
  have hPE : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + Gr ^ 2) * H := by nlinarith
  have hG2 : 1 ≤ 1 + Gr ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + Gr ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + Gr ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + Gr ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end LambdaBounds

open LambdaBounds in
theorem lambdaBounds : LambdaBounds := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS hSG
  have hK : G g * (1 + (traceSize G g m r s + 2) ^ 6 *
      Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    trace_bound_le h g m r s hs ha
  have heS := one_le_eliminantSize (G (G (G g))) (G (G (G g)))
  have hGg : (1000 : ℝ) ≤ G g := by exact_mod_cast thousand_le h.1 g
  set N := traceSize G g m r s
  set eS := Chevalley.eliminantSize (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2) with hK_def
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : traceHeight G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((eS : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨hT0, hTK⟩ := traceHeight_le (((N : ℝ) + 2) ^ 6) ((eS : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast heS)) hH he₀ hS hSG
  have hKe : ((N : ℝ) + 2) ^ 6 * (eS : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [hK_def]; push_cast; ring
  rw [hKe, ← hT] at hTK
  rw [← hT] at hT0
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hHe : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr hHe
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hHe
    linarith
  · rw [abs_of_nonneg hT0]
    calc (G g : ℝ) * (H + traceHeight G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end AbcNumberFields.Extra.Points.NormalFieldsOf
