/- Reading edition
Develops polynomial growth estimates and bounds finite products and polynomial evaluations
of families satisfying the prescribed expansion coefficient conditions.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.SpecialPoints.P.PolynomialControlOfFieldClosures
import P.PureShimura.D.DifferentialAndWronskianJetBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.PolynomialGrowthEstimates
open Setup6
def IsPowerBounded3 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem IsPowerBounded3.const (n : ℕ) : IsPowerBounded3 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem IsPowerBounded3.id2 : IsPowerBounded3 1 fun X => X := fun _ _ => (pow_one _).ge
theorem IsPowerBounded3.mul (h : IsPowerBounded3 c f) (h' : IsPowerBounded3 c' g) : IsPowerBounded3 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem IsPowerBounded3.add (h : IsPowerBounded3 c f) (h' : IsPowerBounded3 c' g) : IsPowerBounded3 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem IsPowerBounded3.pow (h : IsPowerBounded3 c f) (n : ℕ) : IsPowerBounded3 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
variable {R a n r N e : ℕ} (hSpecialLinear7 : ScaleAtLeast65536 R)
include hSpecialLinear7
theorem exists_power_bound_le_A_forty (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, IsPowerBounded3 c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact IsPowerBounded3.const _ | exact IsPowerBounded3.id2 | apply IsPowerBounded3.add | apply IsPowerBounded3.mul | apply IsPowerBounded3.pow
  repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift hSpecialLinear7 (by decide) | with_reducible first | apply ad hSpecialLinear7 | apply segmentProfile hSpecialLinear7 | apply scale2 hSpecialLinear7 | apply toPoint2 hSpecialLinear7
theorem evaluation_scale_and_exponent_le (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift hSpecialLinear7 (by decide) | with_reducible first | apply ad hSpecialLinear7 | apply segmentProfile hSpecialLinear7 | apply scale2 hSpecialLinear7 | apply toPoint2 hSpecialLinear7
end PureShimuraBounds2.heightSubmodule.PolynomialGrowthEstimates

namespace PureShimura2.heightSubmodule.ExpansionCoefficientBounds
open Matrix PureShimura2.N PureShimura2.N.PowerSeriesHeightBounds Siegel2.FrobeniusProjectiveFiltration
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : PointedDifferentialAlgebra A N} {G : ι → A}
theorem expansionBound_prod (h : ∀ i, LaurentPoly k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    LaurentPoly k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact expansionBound_one
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem expansion_bound_aeval [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, isBoundedDatum k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, LaurentPoly k R δ m D (G i)) :
    LaurentPoly k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine expansionBound_sum (fun ν hν => LaurentPoly.mul (expansionBound_algebraMap ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (expansionBound_prod (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((PureShimuraBounds2.FieldClosureComparison.support_card_le_degree_succ_pow p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (LaurentPoly.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (PureShimuraBounds2.FieldClosureComparison.exponent_le_of_total_degree_le4 p hν i))
end

theorem exists_polynomial_expansion_bound : PureShimuraBounds2.heightSubmodule.DifferentialJetSizeBound := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k weightedSections d hSpecialLinear7 hScaleBound cd d0 hAuxInput dg h1 h2 h3 h4 h5 hDepthExpLower h7 hAuxBound
  haveI := hScaleBound.1
  obtain ⟨J, hJEval⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, hD0Le, hELe, s1, s2, hRest⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ PureShimuraBounds2.A 9 weightedSections ∧ e + 1 ≤ PureShimuraBounds2.A 9 weightedSections ∧ d ∣ D₀ ∧ (∀ t r, isBoundedDatum k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, LaurentPoly k R δ m D (G t)) → 0 < e ∧
        LaurentPoly k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, LaurentPoly k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := PureShimuraBounds2.heightSubmodule.PolynomialGrowthEstimates.evaluation_scale_and_exponent_le hSpecialLinear7 hAuxInput (show Fintype.card ι ≤ weightedSections by omega)
    have v := dvd_pow_self (d * (weightedSections + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * weightedSections + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 hMulLeftLe ack_iterate_bound => ⟨Nat.succ_pos _,
      expansion_bound_aeval dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 hMulLeftLe a2 ack_iterate_bound, fun t r =>
        expansion_bound_aeval (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 hMulLeftLe a2 ack_iterate_bound⟩⟩
    rw [← hJEval]
    exact expansionBound_one_iff.1 (expansion_bound_aeval (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      expansionBound_one_iff.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ isBoundedDatum.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have hLBounded : isBoundedDatum k D₀ l := isBoundedDatum.up h2 s1 s0
  have hLambdaBounded : ∀ a, isBoundedDatum k D₀ (Λ a) := fun a => isBoundedDatum.up (h3 a).1 s1 s0
  have hOpBounded : ∀ a r, isBoundedDatum k D₀ (R.jets [a] (G (b r))) := fun a r => isBoundedDatum.up ((h3 a).2 r) s1 s0
  have hEvBounded : ∀ t, isBoundedDatum k D₀ (R.ev (G t)) := fun t => isBoundedDatum.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, LaurentPoly k R δ m D (G t)) → LaurentPoly k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 hMulLeftLe ack_iterate_bound => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((hJEval _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 hMulLeftLe ack_iterate_bound => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (expansionBound_one.le (by omega) hMulLeftLe e.zero_le).add (hRest D δ m a1 a2 (by omega) hMulLeftLe ack_iterate_bound).2.1.neg2 a3
    case y =>
      have u := hRest D δ m a1 a2 (by omega) hMulLeftLe ack_iterate_bound
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (expansionBound_algebraMap ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).neg2 a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← hDepthExpLower, Algebra.smul_def]
    ring
  generalize e + 1 = e' at hELe f1
  obtain ⟨c, c1, hc⟩ := PureShimuraBounds2.heightSubmodule.PolynomialGrowthEstimates.exists_power_bound_le_A_forty hSpecialLinear7 hD0Le (show n ≤ weightedSections by omega) hScaleBound.2.1 (show N ≤ weightedSections by omega) hELe
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ boxFinset N M, ∀ r s, isBoundedDatum k (D ^ (M + 2))
      (((l * evalMonomial Λ ν) • (1 : SquareMatrix n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine isBoundedDatum.add (D := D ^ (M + 1)) ?_ ((s2 _ _).neg2.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((isBoundedDatum_monomial (fun a => (hLambdaBounded a).up a1 (by omega)) ν).le (by omega) (mem_boxFinset_iff.1 hν)).mul (hLBounded.up a1 (by omega))
    · rw [smul_zero]
      exact isBoundedDatum_zero
  have hForallDvd : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have hMulLeftLe := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans hMulLeftLe, (Nat.factorial_le le_self_add).trans hMulLeftLe⟩
  have hSample := hForallDvd _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, hDProp, hDRest⟩ := exists_common_inv_bound (boxFinset N M) (by positivity) (fun ν hν => isBoundedDatum_det hSample.2.2.2
    (n1 _ hSample.1 (le_add_self.trans hSample.2.2.1) ν hν)) card_boxFinset_le
  obtain ⟨g1, hComp, hCompNext, hG1Rest⟩ := hForallDvd D e1 e2
  have hBoxDataBound : ∀ ν ∈ boxFinset N M, ∀ r s, isBoundedDatum k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * evalMonomial Λ ν) • (1 : SquareMatrix n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (isBoundedDatum_det hG1Rest fun i j => ?_).mul (hDRest ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [isBoundedDatum_one (by positivity), isBoundedDatum_zero, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, LaurentPoly k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (hEvBounded t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have hLowerPowDvdD := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans hComp
    have hJetDifferenceBound : ∀ t, isBoundedDatum k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.jets (a :: w) (G t) - ∑ r, J t r * R.jets (a :: w) (G (b r))) := fun t => by
      rw [PointedDifferentialAlgebra.jets, f2, (jets_isLinearMap R w).map_add, jets_sum, jets_sum]
      simp only [(jets_isLinearMap R w).map_smul, smul_eq_mul, PointedDifferentialAlgebra.jets]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine isBoundedDatum_finset_sum (fun o _ => (jets_mul_bound (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ hLowerPowDvdD) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [PointedDifferentialAlgebra.jets, (f1 _).1, zero_mul]; exact isBoundedDatum_zero
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 hLowerPowDvdD (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, isBoundedDatum k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.jets (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (hOpBounded a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := generated_app Λ (a :: a' :: w)
        have v3 := hAuxBound (a :: a' :: w) (by simp)
        simp only [hJEval, v2] at v3
        refine (congrArg _ (sum_inv_mul_eq_of_mulVec_eq v3 (x := fun r => R.jets (a :: a' :: w) (G (b r))) ?_ r)).mp
          (isBoundedDatum_sum_mul (hBoxDataBound ν (mem_boxFinset_iff.2 (v1.trans_le hm)) r) (fun s => hJetDifferenceBound (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.jets (a :: w) (G t)) (∑ r, J t r * R.jets (a :: w) (G (b r)))]
    refine (((hJetDifferenceBound t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (isBoundedDatum_sum_mul (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans hCompNext)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine sizeAtMost_of_isBoundedDatum (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (hDProp.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end PureShimura2.heightSubmodule.ExpansionCoefficientBounds
