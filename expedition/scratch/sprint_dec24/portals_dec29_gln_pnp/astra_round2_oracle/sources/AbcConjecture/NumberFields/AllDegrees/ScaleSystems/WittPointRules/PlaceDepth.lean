import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

namespace AbcNumberFields.DegreeFree
open NumberField

theorem logNorm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem depth_mem_Icc {F : Type} [Field F] [NumberField F] {T : Template} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (hJ : 0 < J) (hV : ValuesAdic T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, logNorm (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have hplc := (hV.placeDvdAndLogNormLe r hr f hf).2
  have hτf : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left hJ.le (by linarith)
  have h0 := logNorm_nonneg (y r.z f.ϖ)
  exact ⟨div_nonneg h0 hJ.le, (div_le_one hJ).2 (by linarith)⟩

end AbcNumberFields.DegreeFree
