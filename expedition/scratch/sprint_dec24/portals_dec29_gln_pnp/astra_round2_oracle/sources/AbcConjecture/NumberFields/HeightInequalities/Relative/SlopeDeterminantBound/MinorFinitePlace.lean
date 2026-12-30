import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements

noncomputable section
namespace AbcNumberFields.Relative
open NumberField Module AbcNumberFields.TorusTowers

namespace MinorFiniteOf

variable {k : Type} [Field k] {d s : ℕ}


theorem smul_row (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem row_div {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem logSlope_mul (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    logSlope t ((C * v) b) f = ∑ b', C b b' * logSlope t (v b') f := by
  simp only [logSlope, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem liesOver {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : PlaceBelow) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : Under (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : LiesOver P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : Under (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end MinorFiniteOf

open MinorFiniteOf in
theorem minorFiniteOf : MinorFiniteOf := by
  intro hDet hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ loss W w P m C hG hRow hW hψ hLat
  obtain ⟨-, -, -, -, hArc, hSym⟩ := hG
  have hentry : ∀ b a, P a (slope x₀ ((C * v) b)) ≤ Real.exp (loss (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, hcl⟩ := hLat b
    refine hRow (P a) w ((C * v) b) c e (liesOver hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := hArc fun b' => t * C b b'
      exact ⟨γ, by rwa [smul_row]⟩
    · intro f hf hf0
      obtain ⟨l, hxl, hVl⟩ := hSym f hf hf0
      have h1 : (C * V) b l / x l = logSlope (charCoeff k d x₀) ((C * v) b) f := by
        rw [row_div, logSlope_mul]
        simp only [hVl]
      have h2 := hcl l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine hDet L W.val s (Matrix.of fun b a => ψ a (slope x₀ ((C * v) b)))
    (fun a => (Real.exp (loss (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (slope x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end AbcNumberFields.Relative
