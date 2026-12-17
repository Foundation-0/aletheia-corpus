/- Reading edition
Uses maximal minors and a p-adic matrix hypothesis to obtain either a bounded nonzero row
combination or an invertible transformation with controlled denominators.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction
public import P.Vojta.R.RationalHeightExponentialGrowth

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2.SmallCombinationOrRowTransform
open Module StatementData Filter ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2 ArithmeticCore.V.AbcCriteria.stages2.RationalHeightGrowth

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem mul_le_one_of_right_mem_unit_interval {a b : ℚ} (ha : a ≤ 1) (hbNonneg7 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hbNonneg7 zero_le_one).trans_eq (one_mul 1)


theorem vec_mul_inv_eq_det_update_row_div (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem exists_row_basis_with_bounded_coeffs (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < determinantValue w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have hNonzero : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [determinantValue] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = determinantValue w A := hg
  have hDetNe55 : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, hDetNe55, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [vec_mul_inv_eq_det_update_row_div, map_div₀, div_le_one (w.pos hDetNe55), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hDetNe55), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem abs_det_le_factorial_mul_pow5 {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def HasBoundedRowRepresentation (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, placeNorm w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def IsBoundedRowTransform (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, placeNorm w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem bounded_row_or_matrix_transform (slot_optional_label_card_le : ProductFormulaProperties) (short : PadicMatrixStatement) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (hZeroOr2 : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < determinantValue (stageFactor w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, HasBoundedRowRepresentation R ρ D M θ) ∨ ∃ e P, IsBoundedRowTransform R ρ D M e P := by
  classical
  choose g hg hc using fun w => exists_row_basis_with_bounded_coeffs (stageFactor w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases hZeroOr2 w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have hMulX : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (hMulX _).symm⟩)
  have hLabelBound : ∀ w (z : ℚ), stageFactor w z = placeNorm w z := slot_optional_label_card_le.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), stageFactor (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [hLabelBound] at hz
    simp only [placeNorm, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, hTheta, hNormLe55, hThetaCoe⟩ | ⟨e, he0, heq, preliminary_input_proof⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, hTheta, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [placeNorm] using hThetaCoe k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := hNormLe55 q k
        simp only [placeNorm, Option.elim]
        exact_mod_cast h1
    · apply den_eq_one_of_forall_padic_norm_le_one
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine mul_le_one_of_right_mem_unit_interval (hNormLe55 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (hThetaCoe k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set adjMatrix : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with hDen3
    have hMapEq12 : ∀ h, (Int.castRingHom ℚ).mapMatrix (adjMatrix h) = A h := fun h => by
      ext b a
      simp [hA, hDen3, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have hDetAux5 : ∀ h, (((adjMatrix h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← hMapEq12 h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(adjMatrix h).adjugate b k, by rw [← hMapEq12 h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, hMulX]
    have hΔ : ∀ w, (adjMatrix (g w)).det ≠ 0 := fun w h0 => by
      have e := hDetAux5 (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have hAux : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (adjMatrix h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((adjMatrix h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have hDecomp21 : ∀ w, P = ((adjMatrix (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((adjMatrix h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have hDAux6 : (1 : ℝ) ≤ D * M := by nlinarith
    have hAStep : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have hDetBound4 : ∀ h, |((adjMatrix h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := abs_det_le_factorial_mul_pow5 (hAStep h)
      rw [← hDetAux5] at this
      simpa using this
    have hAdjBound : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine abs_det_le_factorial_mul_pow5 fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact hAStep h i j
    have hOneLeF : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ hDAux6)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [placeNorm, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [hLabelBound] at this
                simpa [placeNorm] using this
              · simpa using preliminary_input_proof k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact mul_le_one_of_right_mem_unit_interval (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [placeNorm, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((adjMatrix h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact hDetBound4 h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ hOneLeF (Finset.card_le_univ _)
    · apply den_eq_one_of_forall_padic_norm_le_one
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((adjMatrix (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (hAux (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← hDetAux5] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine mul_le_one_of_right_mem_unit_interval (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact mul_le_one_of_right_mem_unit_interval (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((adjMatrix (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((adjMatrix (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((adjMatrix (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((adjMatrix h).det).natAbs : ℕ) : ℚ) *
          ((((adjMatrix (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [hDecomp21 (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact mul_le_one_of_right_mem_unit_interval (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((adjMatrix (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((adjMatrix (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (hAux (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← hDetAux5, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((adjMatrix (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (hAdjBound _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using preliminary_input_proof k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end ArithmeticCore.V.AbcCriteria.stages2.SmallCombinationOrRowTransform

namespace ArithmeticCore.V.AbcCriteria.stages2
open Module StatementData Filter ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2.SmallCombinationOrRowTransform
  ArithmeticCore.V.AbcCriteria.stages2.RationalHeightGrowth Matrix

theorem small_combination_or_row_transform_holds : SmallCombinationOrRowTransformReduction := by
  intro values importedMixedShimuraHeightsProof slot_optional_label_card_le limit short 𝒮 X Φ r v μ hΦ hWitness ε hε
  classical
  obtain ⟨levelThetaCoord, -, -, -, -, nonarch_sum_le_bound2, -, det_valuation_le_prod⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => logDerivFamily X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set weightedSections : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => admissiblePlaceMatrix X Φ (logDerivFamily X v) i w with hDef22
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set Lower2 : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with hSumBound7
  set weights5 : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with hMatrixDef3
  have hMBound : ∀ i, 0 ≤ weights5 i := fun i => by simp only [hMatrixDef3]; positivity
  have hRhoPos : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < Lower2 i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have hHeight : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have initialExponent : ShiftChainCondition 𝒮 fun i => (Lower2 i : ℝ) := by
    simp only [hSumBound7, Nat.cast_prod]
    exact growth_finset_prod _ fun p _ => (growth_den_and_abs_of_height_bound (hHeight p)).1
  have param_M_bounded : ShiftChainCondition 𝒮 weights5 := (growth_const 1).add (growth_finset_sum2 _ fun p _ => (growth_den_and_abs_of_height_bound (hHeight p)).2)
  have hShiftRho : ShiftChainCondition 𝒮 ρ := growth_exp_mul_scale (-μ)
  have hShiftInv4 : ShiftChainCondition 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (growth_const _).mul (growth_exp_mul_scale μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < determinantValue (stageFactor w) (weightedSections i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ hWitness hWitness rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, HasBoundedRowRepresentation (weightedSections i) (ρ i) (Lower2 i) (weights5 i) θ) ∨
      ∃ e P, IsBoundedRowTransform (weightedSections i) (ρ i) (Lower2 i) (weights5 i) e P := by
    refine hvol.mono fun i hi => bounded_row_or_matrix_transform slot_optional_label_card_le short (xs i) (weightedSections i) (fun w f => ?_) hi (hRhoPos i) (hD0 i)
      (fun f a => den_nat_mul_eq_one_of_dvd (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.admissibleTermAssignment i w f
    · left
      funext a
      simp [hDef22, admissiblePlaceMatrix, h, hxs, hy]
    · right
      funext a
      simp [hDef22, admissiblePlaceMatrix, h]
  have hJac : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      logJacobianDet v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => det_valuation_le_prod (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (levelThetaCoord 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (logJacobianDet v fun k => (g k : X.K)) := by
      rw [logJacobianDet, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have e3 : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [e3, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, HasBoundedRowRepresentation (weightedSections i) (ρ i) (Lower2 i) (weights5 i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, HasBoundedRowRepresentation (weightedSections i) (ρ i) (Lower2 i) (weights5 i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, HasBoundedRowRepresentation (weightedSections i) (ρ i) (Lower2 i) (weights5 i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      height_bound_of_growth_and_clear_den (P := Lower2) (B := fun i => r * ρ i * weights5 i)
        (initialExponent.mul ((growth_const 1).add (((growth_const r).mul hShiftRho).mul param_M_bounded)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, hThetaAux21, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (levelThetaCoord 0))).exists
      apply hi.1
      funext a
      rw [← hThetaAux21 a, h0]
      simpa using hzi
    · filter_upwards [hspec, hJac, Filter.eventually_all.2 hΘ] with i hi hj hThetaAux21
      intro w
      obtain ⟨g, c, hDetNe55, hcb, hsum⟩ := hi.2.1 w
      have imported_bound_spec : ∀ k, X.admissibleTermAssignment i w (g k) := fun k => by
        by_contra hk
        exact hDetNe55 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hDef22, admissiblePlaceMatrix, hk])
      have hAction4 : ∀ k a, weightedSections i w (g k) a = xs i (g k) a := fun k a => by simp [hDef22, admissiblePlaceMatrix, imported_bound_spec k, hxs, hy]
      have hMapEq2 : (Matrix.of fun b a => weightedSections i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact hAction4 b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, imported_bound_spec k, hcb k⟩, hj g (hMapEq2 ▸ hDetNe55), fun a => ?_⟩
      rw [hThetaAux21 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hAction4]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, IsBoundedRowTransform (weightedSections i) (ρ i) (Lower2 i) (weights5 i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set hNegS : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, IsBoundedRowTransform (weightedSections i) (ρ i) (Lower2 i) (weights5 i) e P then h.choose else 0 with hDef21
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, IsBoundedRowTransform (weightedSections i) (ρ i) (Lower2 i) (weights5 i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, IsBoundedRowTransform (weightedSections i) (ρ i) (Lower2 i) (weights5 i) (hNegS i) (Ps i) :=
      hB.mono fun i hi => by simp only [hDef21, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have hTendstoF : ShiftChainCondition 𝒮 fun i => (r.factorial : ℝ) * (Lower2 i * weights5 i) ^ r := (growth_const _).mul ((initialExponent.mul param_M_bounded).pow r)
    have hShiftPow : ShiftChainCondition 𝒮 fun i => ((r.factorial : ℝ) * (Lower2 i * weights5 i) ^ r) ^ Fintype.card (Fin r → Φ) := hTendstoF.pow _
    have hShiftProd : ShiftChainCondition 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (Lower2 i * weights5 i) ^ r) * (Lower2 i * (3 ^ r / ρ i)) :=
      ((growth_const _).mul hTendstoF).mul (initialExponent.mul hShiftInv4)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (hNegS i b a) ≤ C * 𝒮.J i := fun b a =>
      height_bound_of_growth_and_clear_den (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (Lower2 i * weights5 i) ^ r) * (Lower2 i * (3 ^ r / ρ i)))
        ((hShiftPow.mul ((growth_const 1).add hShiftProd)).mono (hspec.mono fun i hi => by
          have h0 := hMBound i
          have h1 := hRhoPos i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (Lower2 i * weights5 i) ^ r) * (Lower2 i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => hNegS i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with hExpAux3
    have hEIndep : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = hNegS i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, hEAux6, hd, hz⟩ := (hspec.and (hEIndep.and ((det_valuation_le_prod (Fin r) eL).and (levelThetaCoord 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (hNegS i)ᵀ := by
        ext a b
        simp [hExpAux3, hEAux6]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have hPowLe : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have hLin2 : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.logDerivVector v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (nonarch_sum_le_bound2 (Fin r) Finset.univ fun b => eL a b * X.logDerivVector v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.logDerivVector v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, hEIndep, hPowLe, hLin2] with i hi hEAux6 hLe61 hPolyAux6
      intro w f hf haLe4
      rw [hPolyAux6 ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, weightedSections i w ⟨f, hf⟩ b * hNegS i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hEAux6, mul_comm]
        congr 1
        simp [hDef22, admissiblePlaceMatrix, haLe4, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right hLe61 (Real.exp_pos _).le
      · exact le_rfl

end ArithmeticCore.V.AbcCriteria.stages2
