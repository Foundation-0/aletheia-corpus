import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

variable {A : Arith} {d : Degree A} {n : ℕ}

private theorem family_mono_accuracy (hM : HatMono) (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar}
    {p p' m : ℝ} (h : Fam S Z p m) (hp : p ≤ p') : Fam S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP hPB => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP hPB
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem fam_mv (hMv : HatMv) (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar}
    {p m : ℝ} (h : Fam S Z p m) (hL : ∀ α, Loc (Z α)) (g : GG) : Fam S (mvF g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP hPB => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP hPB
  exact ⟨_, hMv _ Z E p hE hL g⟩

private theorem fam_off (hO : HatOff) (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → IVar}
    {p m π : ℝ} (h : Fam S Z p m) (hZ : Off Z Z' π) : Fam S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP hPB => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP hPB
  exact ⟨E, hO _ Z Z' E p π hE hZ⟩

theorem famOfMoveOf : FamOfMoveOf := by
  intro kits A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨hFC, -⟩ := kits.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hOff, hMv, -, -, -, -, -, -, hMono, -, -, -, -⟩ := kits.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.lP - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.lP - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.lP - K.zX) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.lP - K.zX)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.lP - K.zX)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.lP - K.zX)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.lP - K.zX) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.lP - K.zX) := by
          have h₁ := hK.mul_pow_le (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.pow_pos' 15
          have h₃ := Real.exp_pos (n * K.S.lP - K.zX)
          gcongr
          linarith
      _ ≤ K.π := hK.prob.2.2
  have hπ := hK.prob.1
  have h₀ := hFC K.S Z z 0 hC
  have h₁ : Fam K.S Z K.π 0 := family_mono_accuracy hMono K.S h₀ (by linarith)
  refine ⟨h₁, family_mono_accuracy hMono K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact family_mono_accuracy hMono K.S (fam_off hOff K.S (fam_mv hMv K.S h₁ hC.1 g) hZ') (by linarith)

end AbcNumberFields.E.Scale
