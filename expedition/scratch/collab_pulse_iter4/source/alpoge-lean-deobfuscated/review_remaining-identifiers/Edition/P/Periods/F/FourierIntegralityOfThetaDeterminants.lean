/- Reading edition
Establishes Fourier expansions over the coefficient ring for suitably scaled theta entries
and fourth powers of determinants after multiplication by explicit monomial factors.
-/

import P.AdditionalResults.F.FourierCoefficientSubringsAndRelations
import P.Periods.B.BoundedFourierExpansionThetaMinors

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

open private shiftedThetaExponent natAbs_le_theta_exponent_degree shifted_theta_term_eq from P.Periods.B.BoundedFourierExpansionThetaMinors

variable {g M : ℕ} {O : Subring ℂ}

private theorem tsum_mem_fourier_of_finite_fibers {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * fourierMonomial (n l) ξ) :
    (fun ξ => ∑' l, c l * fourierMonomial (n l) ξ) ∈ fourierFunctionsOver O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem theta_phase_pow_eq_one (b : LayeredIndex (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (point2 b).1 i) ⬝ᵥ hcLe2 (point2 b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [point2, hcLe2]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem scaled_theta_term_mem_fourier (e : Bool) (b : LayeredIndex (Fin g) M) (t : ThetaColumnIndex g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * thetaJetWeight e x t ∈ O) :
    (fun ξ => (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
        (c * weightedThetaSeries4 e (thetaPointOfCoords M ξ).1 (if e then (thetaPointOfCoords M ξ).2 else 0) (point2 b) t)) ∈
      fourierFunctionsOver O {ξ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have hScaledCoordEq : ∀ l i, (M : ℂ) * characteristicShift (point2 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [characteristicShift, point2, v]
    push_cast
    field_simp
  have hTermBound : ∀ ξ l, c * thetaJetWeight e (characteristicShift (point2 b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (point2 b).1 i) ⬝ᵥ hcLe2 (point2 b).2) *
        fourierMonomial (shiftedThetaExponent (if e then M else 0) (v l)) ξ =
      (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * (c * (thetaJetWeight e (characteristicShift (point2 b) l) t *
        (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ if e then (thetaPointOfCoords M ξ).2 else 0)) *
          term (thetaPointOfCoords M ξ).1 (point2 b) l))) := fun ξ l => by
    rw [mul_assoc, ← shifted_theta_term_eq e b (hScaledCoordEq l)]
    ring
  simp only [weightedThetaSeries4, ← tsum_mul_left, ← hTermBound]
  refine tsum_mem_fourier_of_finite_fibers (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => hScaledCoordEq l i ▸ intCast_mem O _) (hO _ (theta_phase_pow_eq_one b l))
  · obtain ⟨s, -, hl⟩ := exists_finset_card_le_of_bounded b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ natAbs_le_theta_exponent_degree _ (v l) i⟩
  · simp only [hTermBound]
    exact ((summable_norm_weighted_theta_terms hξ.2 e _ (point2 b) t).of_norm.mul_left _).mul_left _

private theorem ThetaTransformation2.scaled_entry_mem_fourier (s : ThetaTransformation2 g M) (r : ThetaRowIndex g M) (t : ThetaColumnIndex g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * thetaJetWeight r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * (c * s.transformedJetRow (thetaPointOfCoords M ξ) r t)) ∈
      fourierFunctionsOver O {ξ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  have h (b : LayeredIndex (Fin g) M) : s.phase r * thetaCharacteristicPhase b ∈ O := mul_mem (hO _ (s.hPhasePow r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, theta_phase_pow_eq_one2, one_pow]))
  cases r with
  | inl b =>
    refine mem_fourierFunctionsOver_of_eqOn (mul_mem (const_mem_fourierFunctionsOver (h (s.left b)))
      (scaled_theta_term_mem_fourier hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [transformedJetRow, Sum.map_inl, left_jet_eq_weighted_theta_sum hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine mem_fourierFunctionsOver_of_eqOn (mul_mem (const_mem_fourierFunctionsOver (h (s.right b)))
      (scaled_theta_term_mem_fourier hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [transformedJetRow, Sum.map_inr, right_jet_eq_weighted_theta_sum hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem ThetaTransformation2.scaled_entry_mem_fourierFunctions (s : ThetaTransformation2 g M) (r : ThetaRowIndex g M) (e : Bool) :
    (fun ξ => (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
      s.transformedJetRow (thetaPointOfCoords M ξ) r (.inl (.inl e))) ∈ fourierFunctionsOver O {ξ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  have key := s.scaled_entry_mem_fourier hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [thetaJetWeight, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem ThetaTransformation2.scaled_entry_mul_mem_fourierFunctions (s : ThetaTransformation2 g M) (r : ThetaRowIndex g M) (t : ThetaColumnIndex g) :
    (fun ξ => (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
      (M ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) r t)) ∈ fourierFunctionsOver O {ξ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  refine s.scaled_entry_mem_fourier hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [thetaJetWeight]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem ThetaTransformation2.det_pow_mem_fourierFunctions (s : ThetaTransformation2 g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ThetaRowIndex g M) (u : ι → ThetaColumnIndex g) :
    (fun ξ => fourierMonomial (thetaCoordinateShiftExponent g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)).det ^ 4)) ∈
        fourierFunctionsOver O {ξ | CellAssignment (thetaPointOfCoords M ξ).1} := by
  have hMatrixEq : (fun ξ => (of fun i j => (if (f i).isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
      (M ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j))).det) ∈ fourierFunctionsOver O {ξ | CellAssignment (thetaPointOfCoords M ξ).1} :=
    mem_fourierFunctionsOver_of_eqOn (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (const_mem_fourierFunctionsOver (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.scaled_entry_mul_mem_fourierFunctions hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine mem_fourierFunctionsOver_of_eqOn (pow_mem hMatrixEq 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end PeriodLatticeRealization
