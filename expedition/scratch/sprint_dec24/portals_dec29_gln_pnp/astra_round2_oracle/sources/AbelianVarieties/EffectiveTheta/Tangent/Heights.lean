import AbelianVarieties.EffectiveTheta.Tangent.Basic
import AbelianVarieties.ThetaFunctions.Computability.Primes

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

open NumberField Height Module ModularCone

variable {g N M : ℕ}

theorem tangentHeight_of_family (hP : JetPeriodic) (hC : NullInClass) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      InSiegelHalfSpace₂ Ω → MeetsClasses χ → α ≠ 0 → family N M (torsion M l) χ (jet Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      family N M (torsion M l) χ (jet Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    TangentHeight g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, κ0, hy⟩ := z.represents
  obtain ⟨χ, m, n⟩ := exists_meetsClasses hP hC hM h₄ z.siegel
  have th (b) : ThetaSeriesValue z.Ω (pt b) = κ * z.i (z.y b) := congrFun hy b
  have jt (b) : jet z.Ω (pt b) none = κ * z.i (z.y b) := (hP g _ z.siegel _).1.trans (th b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [th, o, map_zero, mul_zero])
  have D0 : detPower g ≠ 0 := by
    unfold detPower
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * detPower g + 1)) (fun x => (w ^ detPower g) x.1 * z.y x.2)
    ((∏ c, ThetaSeriesValue z.Ω (pt (χ c))) ^ 4 * κ ^ ((g + 2) * detPower g + 1)) ((M ^ g * μ) ^ detPower g * κ) z.siegel m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ κ0))
    (funext fun b => by simp [family, jt, th, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangent N z.Ω (torsion M l) I) ^ detPower g * jet z.Ω (pt b) none = _
      simp only [hw, jt, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have y0 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ detPower g) x.1 * z.y x.2) ≤ detPower g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ detPower g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using y0
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ detPower g := Nat.one_le_cast.2 D0.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_systemBound {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => systemBound (g x) (M x) (R x) := by
  unfold systemBound conjugateBound expansionBound valueBound familyDegree detPower
  fun_prop

end ThetaBound
