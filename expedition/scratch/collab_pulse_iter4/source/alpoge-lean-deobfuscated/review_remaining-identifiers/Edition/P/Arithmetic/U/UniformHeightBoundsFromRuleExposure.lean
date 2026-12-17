/- Reading edition
Reduces uniform height conductor bounds to simultaneous grade exposure for finite lists of
rule systems, using prime selection and auxiliary polynomial hypotheses.
-/

module
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore
open HeightElimination

theorem RuleSystem.IsGradeExposed.mono {T : RuleSystem} {J₀ Q J₁ Q₁ : ℕ} (h : T.IsGradeExposed J₀ Q) (hIndexJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.IsGradeExposed J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hIndexJ) hJ') y ⟨hy.zero, hy.adm, fun v hV l => le_trans ?_ (hy.small v hV l),
      hy.wt, hy.sum_product_of_injective_placement⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def IntegerVanishingReduction (integerSizeBound : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List RuleSystem, (∀ T ∈ 𝒯, T.WellFormed ∧ T.k ≤ integerSizeBound k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.IsGradeExposed J₀ Q) → PrimeSelectionBound ι κ φ n s k ((J₀ + Q + 1) *
          integerSizeBound k) ((Q + 1) * integerSizeBound k)

def numberFieldVanishingReduction (fieldSizeBound : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ fieldSizeBound k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → PrimeSelectionBound (ι × Fin d) (κ × Fin d) Unit n s (fieldSizeBound k) J₀ Q →
    NumberFieldPrimeSelectionBound d ι κ n s k J₀ ((Q + 1) * fieldSizeBound k)

def ComputableAuxiliaryCertificates : Prop := ∃ (s : ℕ) (estimates_of_tangent_lift kf : ℕ →
    ℕ), Computable estimates_of_tangent_lift ∧ Computable kf ∧
    ∀ l, LocalCertificate s l (estimates_of_tangent_lift l) (kf l)

theorem exists_auxiliary_certificate_family : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, LocalCertificate s l m κ :=
  AuxiliaryTheory.CoordinateModels.WittPolynomials.exists_homogeneous_frobenius_lift_mem

theorem encode_lower_bounds2 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (AuxVar2 r) ≤ requiredDegree d r s l m κ ∧ 7 ≤ requiredDegree d r s l m κ ∧
        d + 1 ≤ requiredDegree d r s l m κ ∧ m + 1 ≤ requiredDegree d r s l m κ := by
  have h1 : m + 1 ≤ baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) := by
    have : m + 1 ≤ baseMultiplicity m := by unfold baseMultiplicity; nlinarith
    nlinarith [Nat.zero_le (degreeStepFactor d κ (d + 1)), Nat.zero_le (baseMultiplicity m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (AuxVar2 r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [requiredDegree, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have hYYLe : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have hXLe : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h4YLe : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem two_le_deg_param (d t : ℕ) : 2 ≤ exponentR d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold exponentR
  nlinarith

theorem height_bound_of_rule_list_exposure {integerSizeBound fieldSizeBound : ℕ → ℕ} {cF : ℕ → ℕ →
    ℕ} (hC : IntegerVanishingReduction integerSizeBound) (hO : numberFieldVanishingReduction fieldSizeBound)
    (hF : IntegralTupleConstruction cF)
    (hA : nullMembershipStatement) (hG : HeightBoundReduction) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc :
        LocalCertificate s (certificateScaleIndex s d t) m κ) :
    ∃ 𝒯 : List RuleSystem, (∀ T ∈ 𝒯, T.WellFormed ∧ T.k ≤ integerSizeBound (fieldSizeBound (requiredDegree d
        (exponentR d t) s (certificateScaleIndex s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.IsGradeExposed J₀ Q) → StatementData.FieldInequalityAt d (1 / (t + 1)) (auxiliaryBound4 cF d t
        ((J₀ + Q + 1) * integerSizeBound (fieldSizeBound (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m κ)))
        (((Q + 1) * integerSizeBound (fieldSizeBound (requiredDegree d (exponentR d t) s
            (certificateScaleIndex s d t) m κ)) + 1) * fieldSizeBound (requiredDegree d (exponentR d t) s
            (certificateScaleIndex s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := encode_lower_bounds2 s (certificateScaleIndex s d t) m κ hd (two_le_deg_param d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hKLeImp : k ≤ fieldSizeBound k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (AuxVar2 (exponentR d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (fieldSizeBound k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans hKLeImp) (h3.trans hKLeImp)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem logarithmic_radical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.logarithmicRadical2 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem bound_of_zero (ε A : ℝ) : StatementData.FieldInequalityAt 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem height_conductor_bound_mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : StatementData.FieldInequalityAt d ε A) :
    StatementData.FieldInequalityAt d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (logarithmic_radical_nonneg x)
  linarith

theorem exists_common_grade_exposure (hM : gradeExposedConj) (𝒯 : List RuleSystem) (h : ∀ T ∈ 𝒯, T.WellFormed) : ∃ J₀ Q,
    ∀ T ∈ 𝒯, T.IsGradeExposed J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem uniform_of_explicit_tower_bounds {integerSizeBound fieldSizeBound : ℕ → ℕ} {cF : ℕ → ℕ →
    ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (hO :
    numberFieldVanishingReduction fieldSizeBound)
    (hF : IntegralTupleConstruction cF) (hA : nullMembershipStatement) (hG : HeightBoundReduction) : StatementData.Uniform3 := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, bound_of_zero _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := exists_auxiliary_certificate_family
  obtain ⟨m, κ, hc⟩ := hs (certificateScaleIndex s d t)
  obtain ⟨𝒯, hT, h⟩ := height_bound_of_rule_list_exposure hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, height_conductor_bound_mono ht.le (h J₀ Q hH)⟩

end ArithmeticCore
