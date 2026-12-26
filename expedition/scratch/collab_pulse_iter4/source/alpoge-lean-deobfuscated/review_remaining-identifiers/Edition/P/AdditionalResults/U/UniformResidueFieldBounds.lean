/- Reading edition
Defines an explicit factorial-type bound in n and states field-degree results for abelian
varieties with good reduction outside a finite set, built from uniform residue data whose
exact conclusions are elided.
-/

import P.AdditionalResults.T.TorsionAndRootOfUnityFields
import P.AdditionalResults.D.DiscriminantBoundsFromRamification
import P.Periods.T.ThetaNullHeightStatements

namespace FieldOfDefinitionBounds

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber NumberField

def torsionFieldDegreeBound (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem exists_uniform_residue_field_bound {K M : ComplexSubfield} [NumberField K] [NumberField M] {A : AbelianVarietyGalois.AbelianVariety3 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : AbelianVarietyGalois.dim A ≤ n) (hR : R ≠ 0) (hRLe23 : R ≤ n) (hEightDvd2 : 8 ∣ R)
    {S : Finset (AbelianVarietyGalois.FinitePlace6 K)} (good : ∀ w ∉ S, AbelianVarietyGalois.GoodReduction3 A w) {e ε} {X : Ab M e ε (Fin (AbelianVarietyGalois.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : IsLevelStructure (A := model5 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : absoluteGaloisGroup K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : Hypotheses.GeometricPoint2 (model5 A), (8 * m) • P = 0 → γ • P = P) → HasCompatibleGaloisLift ε π φ γ) :
    ∃ (L : ComplexSubfield) (_ : NumberField L) (y : PeriodLatticeRealization.AlgebraicThetaPoint g R L), y.Ω = W ∧ finrank ℚ L ≤ torsionFieldDegreeBound n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ AbelianVarietyGalois.placeDividesInt w (torsionFieldDegreeBound n).factorial → ∀ γ, AbelianVarietyGalois.isInertiaAt w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.hFinMod.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have hPowEqOne : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero hEightDvd2]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have hRLeN : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, hZetaSpec, hDegBound⟩ := exists_root_of_unity_field (K := K) hN hPowEqOne
  have hEightMNe : 8 * m ≠ 0 := by omega
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (model5 A) hEightMNe
  obtain ⟨K₂, _, le₂, hK2Spec, hK2Bound⟩ := exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 (model5 A))).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin
    ((Torsion5.geometric_divisibility_and_torsion _ (model5 A) _ hEightMNe).2.le.trans ((Nat.pow_le_pow_right hEightMNe.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := exists_model_of_compatible_data z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((hK2Bound (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2)
  obtain ⟨L, _, hLSpec, hLDeg, hLBound⟩ := exists_torsion_field_degree_bound Y.Φ (quotient_torsion_finite_and_card_le hN).1 (((quotient_torsion_finite_and_card_le hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left hRLeN _)) (Y.mollify.cont _ hN)
  have mem (b : LayeredIndex (Fin g) R) : Y.θ (hpq2 b) ∈ L := mem_base_of_galois_fixed fun γ =>
    theta_fixed_of_fixes_twice_sq_torsion Y.mollify (g := AbelianVarietyArithmetic.upper_companion hLSpec γ) hR ((hLBound _).1 γ.2) (LatticeResidues.nsmul_torsion_rep_mem hR b)
  have deg : finrank ℚ L ≤ torsionFieldDegreeBound n := (hLDeg.trans (Nat.mul_le_mul_left _ (hK2Spec.trans
    (Nat.mul_le_mul_left _ (hZetaSpec.trans (Nat.mul_le_mul hK hRLeN)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ torsionFieldDegreeBound n := Nat.le_add_left n _
  generalize torsionFieldDegreeBound n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, hLSpec (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (exists_nonzero_half_translate Y.hFinMod 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans hLSpec, fun w hw hf γ h => ?_⟩
  · rw [PeriodLatticeRealization.thetaNullValue, show point2 b = withTensor (hpq2 b) by ext <;> simp [point2, withTensor, hpq2], Y.hFinMod.exceptionRateNNReal]
    rfl
  obtain ⟨F, h⟩ := h
  let E : CoordinateRankEmbedding w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have hNotDvd2 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.place_divides_iff_prime_dvd _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have hPrimeAux := hNotDvd2 hR hRLe23
  have hNotDvdTwoR : ¬ E.p ∣ 2 * R ^ 2 := fun c => hPrimeAux ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) hEightDvd2)) hp.dvd_of_dvd_pow)
  have hDvdOfW {a : ℕ} (c : placeDividesInt w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 c)
  have hActFix (a : ℕ) (P : Hypotheses.GeometricPoint2 (model5 A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : absoluteGaloisGroup K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt hDvdOfW c)
  have h₁ := hDegBound γ (Inertia3.inertia_fixes_root_of_unity E (mt hDvdOfW hNotDvdTwoR) h hPowEqOne)
  have h₂ := (hK2Bound ⟨γ.1, h₁⟩).2 fun P => hActFix _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => hPrimeAux (c.trans hEightDvd2)) (hNotDvd2 hm hmn)
  exact (hLBound ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp hActFix _ hNotDvdTwoR)

theorem exists_bounded_field_of_residues {K M : ComplexSubfield} [NumberField K] [NumberField M] {A : AbelianVarietyGalois.AbelianVariety3 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : AbelianVarietyGalois.dim A ≤ n) (hR : R ≠ 0) (hRLe23 : R ≤ n) (hEightDvd2 : 8 ∣ R)
    {S : Finset (AbelianVarietyGalois.FinitePlace6 K)} (good : ∀ w ∉ S, AbelianVarietyGalois.GoodReduction3 A w) {e ε} {X : Ab M e ε (Fin (AbelianVarietyGalois.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : IsLevelStructure (A := model5 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : absoluteGaloisGroup K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : Hypotheses.GeometricPoint2 (model5 A), (8 * m) • P = 0 → γ • P = P) → HasCompatibleGaloisLift ε π φ γ) :
    ∃ (L : ComplexSubfield) (_ : NumberField L) (y : PeriodLatticeRealization.AlgebraicThetaPoint g R L), y.Ω = W ∧ finrank ℚ L ≤ torsionFieldDegreeBound n ∧
      Real.log |(discr L : ℝ)| ≤ selfPowerBound (torsionFieldDegreeBound n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := exists_uniform_residue_field_bound hK hA hR hRLe23 hEightDvd2 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, log_discr_le_towerConst h₂ S h₃⟩

end FieldOfDefinitionBounds
