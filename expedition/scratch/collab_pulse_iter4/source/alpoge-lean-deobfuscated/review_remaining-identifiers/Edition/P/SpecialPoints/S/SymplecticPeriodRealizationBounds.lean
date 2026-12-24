/- Reading edition
Defines polynomial growth bounds and an explicit step count, proving symplectic period
realizations exist with exponent bounded by that count, which itself lies below an
Ackermann iterate.
-/

import P.PureShimura.U.UniformBoundFromParameterComposition
import P.PureShimura.B.BoundedSymplecticBasisOfProjector
import P.SpecialPoints.B.BoundedAlgebraicInterface
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.SymplecticPeriods
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end PureShimuraBounds2.SymplecticPeriods
namespace PureShimura2.SubdataAndModularForms
open Matrix
theorem _root_.PureShimuraBounds2.SymplecticPeriods.base_const_witness (m : ℕ) : PureShimuraBounds2.SymplecticPeriods.rowSchedule (fun h : AuxiliaryPolynomialExistence4 => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd hPolyMap hPsiBound heB he2 heψ hr
  obtain ⟨psiDenom, hPolyAux, hDenomBound, hPsiEntryBound⟩ := hPolyMap
  obtain ⟨hPsiDegree, hPsiAux, hProductAux, hQDegree⟩ := hPsiBound
  obtain ⟨hDegreeFactorBound, hqBound, hEDenomBound, hEEntryBound⟩ := heB
  have h1 : ∀ i j, clearsDenom psiDenom (ψ i j) := fun i j => clears_denom_of_den_dvd (hPsiEntryBound i j)
  have h2 : ∀ i j, clearsDenom hPsiDegree (ψ⁻¹ i j) := fun i j => clears_denom_of_den_dvd (hQDegree i j)
  have he : ∀ i j, clearsDenom hDegreeFactorBound (e i j) := fun i j => clears_denom_of_den_dvd (hEEntryBound i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, hyy, hxy, hex, hey, hsum⟩ :=
    exists_bounded_symplectic_basis ψ psiDenom hPsiDegree hPolyAux hPsiAux hψ hd h1 h2 m e hDegreeFactorBound hqBound hrm he2 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have hSigmaMulSection : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, vecMul_dot_eq_symp_form, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [hyy]
    · rw [symp_form_antisymm hψ, neg_neg, hxy]; simp [eq_comm]
  have hSectionMulSigma : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, planeProjector, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have hPullbackPsiEqJ : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have hJBlocks : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [hJBlocks]
    ext a b
    rw [conj_form_entry_eq_symp_form]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using hyy l l'
    · rw [symp_form_antisymm hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [hSigmaMulSection, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [hSigmaMulSection, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← hSectionMulSigma]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have hRankELe : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [hSectionMulSigma]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have hDenomProductPos : 0 < hDegreeFactorBound * (psiDenom * hPsiDegree) ^ m * hPsiDegree * psiDenom := by positivity
  have hDenomProductBound : hDegreeFactorBound * (psiDenom * hPsiDegree) ^ m * hPsiDegree * psiDenom ≤ (B + 2) ^ (2 * m + 3) := by
    calc hDegreeFactorBound * (psiDenom * hPsiDegree) ^ m * hPsiDegree * psiDenom ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', hSigmaMulSection, hSectionMulSigma, hPullbackPsiEqJ, ⟨_, hDenomProductPos, hDenomProductBound, fun a j => ?_⟩, ⟨_, hDenomProductPos, hDenomProductBound, fun i a => ?_⟩⟩
  · apply den_dvd_of_clears_denom hDenomProductPos
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact clears_denom_of_dvd ⟨hDegreeFactorBound * (psiDenom * hPsiDegree) ^ m * hPsiDegree, by ring⟩ (clears_denom_vecMul (x l) ψ (hxi l) h1 j)
    · exact clears_denom_neg (clears_denom_vecMul (y l) ψ (hyi l) h1 j)
  · apply den_dvd_of_clears_denom hDenomProductPos
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact clears_denom_of_dvd ⟨psiDenom, rfl⟩ (hyi l i)
    · exact clears_denom_of_dvd (one_dvd _) (hxi l i)
end PureShimura2.SubdataAndModularForms
namespace PureShimuraBounds2.SymplecticPeriods
open PureShimura2 PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.SymplecticModel Matrix Finset Polynomial
def IsPowerBounded4 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem IsPowerBounded4.const (n : ℕ) : IsPowerBounded4 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem IsPowerBounded4.id2 : IsPowerBounded4 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem IsPowerBounded4.mul (ha : IsPowerBounded4 a f) (hb : IsPowerBounded4 b g) : IsPowerBounded4 (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem IsPowerBounded4.add (ha : IsPowerBounded4 a f) (hb : IsPowerBounded4 b g) : IsPowerBounded4 (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem IsPowerBounded4.pow (n : ℕ) (ha : IsPowerBounded4 a f) : IsPowerBounded4 (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def factorialDegreeBound2 (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end PureShimuraBounds2.SymplecticPeriods
namespace PureShimura2.ModularFunctionBounds.SymplecticModel
open PureShimuraBounds2.SymplecticPeriods Matrix Finset Polynomial
theorem _root_.PureShimuraBounds2.SymplecticPeriods.symplectic_period_realization_bound (m d : ℕ) : ∀ c ≥ factorialDegreeBound2 m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    degree4 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → IsIntertwining ψ a (-a) → Irreducible (minpoly ℚ a) → Db X ψ → Db X ψ⁻¹ → Db 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, isChartPlace Q ∧ IsIntertwining Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ isChartPlace (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), isChartPlace Q → j * R a = R a * j → IsIntertwining (R ψ) j (-j) → (∀ i, IsAdStable ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + degree4 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        SegmentOutputs ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  have s1 : BoundedSymplecticBasisExists d (2 * d + 3) := base_const_witness d
  have s2 : BoundedSymplecticBasisExists m (2 * m + 3) := base_const_witness m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : IsPowerBounded4 (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (IsPowerBounded4.const _).mul (IsPowerBounded4.id2.mul IsPowerBounded4.id2)
  have hk : IsPowerBounded4 (factorialDegreeBound2 m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => exists_iterated_contraction (hk Y h)
  generalize factorialDegreeBound2 m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
  rintro c hc ψ a X u rfl hψ u0 huCond ir hPsiCond hTransformInput hCompInput ta hu ⟨Q₀, q0, psiDenom⟩
  have d0 : 0 < degree4 a := ir.natDegree_pos
  have : NeZero (degree4 a) := ⟨d0.ne'⟩
  have hMinpolyDegLe : degree4 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have hFactPos := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have hFactLe := Nat.factorial_le hMinpolyDegLe
  obtain ⟨C, hC, hIntertwine⟩ := comp ir hCompInput
  obtain ⟨Y₀, hYSpec, -⟩ := exists_leftInverse_of_invariant_vector ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have hRIntertwine : R a * R (krylovMatrix a 1) = R (krylovMatrix a 1) * R C := by simpa using congrArg R (hIntertwine 1)
  have hRC : HasCyclicBasis (R C) := fun l => by
    have e : ∀ l : Fin (degree4 a), R (krylovMatrix a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← cast_pow2]; simp [R, krylovMatrix, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← cast_mul_eq_one hYSpec, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (krylovMatrix a 1) = R (krylovMatrix a 1) * R C ^ l.1 by
        simpa using aeval_mul_eq_mul_aeval hRIntertwine (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      cast_mul_eq_one hYSpec, Matrix.one_mul]
  have hG := q0.pull (cast_mul_eq_one hYSpec)
  have b := psiDenom.restrict_skew hRIntertwine
  have o : PolynomialAction ((R (krylovMatrix a 1))ᵀ * Q₀ * R (krylovMatrix a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← hRIntertwine, ← mulVec_mulVec]
    exact (q0.weightedProductSum psiDenom).2.mono q0 (by rw [neg_mul, trace_neg, ← cast_mul4, trace_ratReal]; exact_mod_cast ta) _
  have hNegTraceLe : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.abs_trace_le3 (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ hMinpolyDegLe).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have huIntertwine : ∀ i, u i * R (krylovMatrix a 1) = R (krylovMatrix a 1) * aeval (R C) (P i) := fun i => hP i ▸ aeval_mul_eq_mul_aeval hRIntertwine _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨aeval_mul_eq_mul_aeval rfl _, cancel_left_of_leftInverse (cast_mul_eq_one hYSpec) (by
    rw [← Matrix.mul_assoc, ← huIntertwine, Matrix.mul_assoc, ← huIntertwine, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (degree4 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, hXSqLeT⟩ := tb _ le_rfl
  have hkBase := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 rho_inv_mul_rho hIntertwine4 using transportModel s1 (g2.trans (two_mul g).symm) hC hRC hG b (hNegTraceLe _ hXSqLeT) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))),
    fun i => scaledOrbitSet ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (exists_bounded_symplectic_commuting hC hRC hG b (hNegTraceLe _ hXSqLeT) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (rho_inv_mul_rho _ (hp i))
      (hIntertwine4 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨hFactAddLeT, hSqLeT, hXSqLeTShift⟩ := tb (X + B + 2) (by omega)
  have hkShift := (hk (X + B + 2) (by omega)).2.2.2
  have hPowLePow := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have htLePowM : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) hSqLeT
  obtain ⟨φ, φ', a1, a2, a3, hPhiEq18, hPhiPrimeEq⟩ := segmentOutputs_of_ad_stable_pair (W := (X + B + 2) ^ k) (T := t (X + B + 2)) hRC hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans hPowLePow))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans hPowLePow)) (by simp; omega) (le_trans (by nlinarith) hSqLeT) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := joinedRays s2 ir hCompInput hψ u0 huCond (g2.trans (two_mul g).symm) hIntertwine hRC (hNegTraceLe _ (hXSqLeTShift.trans htLePowM)) (hPsiCond.mono (t8.trans htLePowM))
        (hTransformInput.mono (t8.trans htLePowM)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [cancel_left_of_leftInverse (cast_mul_eq_one hYSpec) ((huIntertwine 0).symm.trans (z.1 ▸ huIntertwine 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, hPhiEq18, hPhiPrimeEq.trans (Nat.cast_le.2 l)⟩

end PureShimura2.ModularFunctionBounds.SymplecticModel
namespace PureShimuraBounds2.SymplecticPeriods
open PureShimura2 PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.SymplecticModel Matrix
theorem symplectic_realization_witness (m : ℕ) : rowSchedule (fun h : symplecticPeriodRealization => h m) (factorialDegreeBound2 m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 hRowCondition h7 hScheduleInput hScheduleAux ⟨Q₀, q0, psiDenom⟩ => by
  have l : degree4 a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, hg, U, Z, z, k⟩ := symplectic_period_realization_bound m (degree4 a) (factorialDegreeBound2 m m * 5 * 4) (by unfold factorialDegreeBound2; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 hRowCondition h7 hScheduleInput hScheduleAux ⟨Q₀, posDef_iff_isPositiveForm.1 q0, psiDenom.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ Siegel2.siegelProof g, Siegel2.hcLe2 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := uniform_genus_bound_of_auxiliaries (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (posDef_iff_isPositiveForm.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, hg, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 hQCondition hjCondition heCondition hBCondition hLarge => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, hPhiEq18, hPhiPrimeEq⟩ := k Q j e B (posDef_iff_isPositiveForm.1 p1) p2 ((eq_neg_of_add_eq_zero_left hQCondition).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := hjCondition i; ⟨a, b, c, d, f, g, h⟩) heCondition hBCondition hLarge
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact hPhiEq18, by exact_mod_cast hPhiPrimeEq⟩

section
open AlgebraicHeight
variable {j S a b : ℕ}
def logT (j S a : ℕ) : Prop := a ≤ scale2^[j] S
theorem logT.at (h : a ≤ S) : logT j S a := h.trans (ground_le_iterated_scale j S)
theorem logT.mul (h : logT j S a) (k : logT j S b) : logT (j + 1) S (a * b) := (val_prod_le_add h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem logT.add (h : logT j S a) (k : logT j S b) : logT (j + 1) S (a + b) :=
  (le_trans (by unfold logT at h k; nlinarith) (AlgebraicHeight.square_le_bound _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem logT.factorial_of_le (h : a ≤ S) : logT (j + 1) S a.factorial := ((factorial_le_tensorPow a).trans (tensor_pow_monotone h)).trans (ground_le_iterated_scale j _)
theorem levelStepCount_le_ack {m : ℕ} (b : ScaleAtLeast65536 S) (l : m ≤ S) : factorialDegreeBound2 m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : logT 30 S _) (iterate_le_A_one_of_large b)
  unfold factorialDegreeBound2
  unfold ScaleAtLeast65536 at b
  repeat' first | exact logT.at (by omega) | exact logT.factorial_of_le l | apply logT.mul | apply logT.add
theorem exists_bounded_choice (m S : ℕ) (b : ScaleAtLeast65536 S) (l : m ≤ S) : ∃ c ≤ A 1 S, rowSchedule (fun h : symplecticPeriodRealization => h m) c := ⟨_, levelStepCount_le_ack b l, symplectic_realization_witness m⟩
end
end PureShimuraBounds2.SymplecticPeriods
