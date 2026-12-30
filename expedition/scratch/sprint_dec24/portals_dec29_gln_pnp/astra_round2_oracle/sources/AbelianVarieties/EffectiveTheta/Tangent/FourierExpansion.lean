import AbelianVarieties.EffectiveTheta.Tangent.Conjugates
import AbelianVarieties.EffectiveTheta.Fourier.ShortCoefficients

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

open ModularCone

variable {g N M : ℕ} {a : V (Fin g)} {χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M} {γ : Move (Fin g)}

private theorem cyclotomicFourierSeries_row (hP : JetPeriodic) (hE : JetExpansion) (hM : M ≠ 0) (h₂ : Even M)
    (ha : Congruent M a 0) (j : Option (Fin g)) : HasCyclotomicFourierSeries {ξ | InSiegelHalfSpace₂ (period M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.jetRow (period M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.exists_row_eq hP hM h₂ ha
  refine ((hE g M b j).root_mul (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem isOfFinOrder_ex (hM : M ≠ 0) {a' : V (Fin g)} (ha : Congruent M a 0) (ha' : Congruent M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := congruent_zero_iff.1 ha
  obtain ⟨l', rfl⟩ := congruent_zero_iff.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, torsion, lat, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem cyclotomicFourierSeries_family (hP : JetPeriodic) (hE : JetExpansion) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : Congruent M a 0) (i : FamilyIndex g N M) : HasCyclotomicFourierSeries {ξ | InSiegelHalfSpace₂ (period M ξ)} (expansionBound g)
      fun ξ => family N M a χ (γ.jetRow (period M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : ThetaIndex (Fin g) n), n ∣ M → Congruent M (pt b) 0 := fun b hn => by
    simpa using (congruent_add_pt 0 b).of_dvd hM hn
  have h₀ : ∀ b : ThetaIndex (Fin g) M, HasCyclotomicFourierSeries {ξ | InSiegelHalfSpace₂ (period M ξ)} (2 * g + 2) fun ξ => γ.jetRow (period M ξ) (pt b) none :=
    fun b => by simpa using cyclotomicFourierSeries_row hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((HasCyclotomicFourierSeries.prod fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      expansionBound, familyDegree, detPower, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := HasCyclotomicFourierSeries.det (F := fun ξ => of fun i j => ex (sym (pt (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.jetRow (period M ξ) (a + pt (I i)) j)) fun i j =>
        (cyclotomicFourierSeries_row hP hE hM h₂ (((congruent_add_pt a (I i)).of_dvd hM hN).trans ha) j).root_mul
          (isOfFinOrder_ex hM ha (hp _ hN))
    refine (((hd.pow (detPower g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [family, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (pt (I i)) a) * γ.jetRow (period M ξ) (a + pt (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', expansionBound, familyDegree, ← he]
      generalize detPower g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end ThetaBound
