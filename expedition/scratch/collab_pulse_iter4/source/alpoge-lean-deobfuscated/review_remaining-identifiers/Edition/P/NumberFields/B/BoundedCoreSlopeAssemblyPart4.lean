/- Reading edition
Combines coordinate divisibility, lattice expression bounds and normalized error estimates
to derive the core slope inequalities with error 1/(1200m⁶).
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

namespace BoundedCoreSlope

theorem div_le_of_triple_bound {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_le_div_of_triple_bound {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem div_le_of_triple_mul_bound {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_le_add_div_of_le_add {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_le_three_divs_of_le_sum {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_sum_le_of_four_error {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem div_mul_le_cancel_scale {l lm g r σ J : ℝ} (hσ : 0 < σ) (hIndexJ : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hIndexJ)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem normalized_slope_of_nonneg {Γ X io Ψ₁ psiTwo3 e σ J ε : ℝ} (hσ : 0 < σ) (hIndexJ : 0 < J) (hIoNonneg2 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - psiTwo3 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - psiTwo3 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hIndexJ
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have hExpand18 : σ * J * (0 - Ψ₁ / (σ * J) - psiTwo3 / (σ * J) + ε) = -Ψ₁ - psiTwo3 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, hExpand18]
  linarith

theorem normalized_slope_of_degree_bound {mainTerm5 g σ J slopeFactor logP2 integralDeriv len io X Γ Ψ₁ psiTwo3 e e' ε : ℝ} (hσ : 0 < σ) (hIndexJ : 0 < J)
    (hXNonneg14 : 0 ≤ X) (hX1 : X ≤ 1) (hNondegL2 : 0 ≤ mainTerm5) (hG : 0 ≤ slopeFactor) (hTermBound11 : 0 ≤ logP2) (hx : g * σ ≤ slopeFactor + 1)
    (hShiftLift2 : slopeFactor * (mainTerm5 - logP2) ≤ integralDeriv) (hix : integralDeriv * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - psiTwo3 + e)
    (hWeightSum9 : slopeFactor * logP2 + mainTerm5 ≤ e') (hErrSum : e + e' ≤ ε * (σ * J)) :
    (mainTerm5 / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - psiTwo3 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hIndexJ
  have h1 : mainTerm5 * (g * σ) * X ≤ mainTerm5 * (slopeFactor + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hNondegL2) hXNonneg14
  have h2 : slopeFactor * (mainTerm5 - logP2) * X ≤ integralDeriv * X := mul_le_mul_of_nonneg_right hShiftLift2 hXNonneg14
  have h3 : (slopeFactor * logP2 + mainTerm5) * X ≤ slopeFactor * logP2 + mainTerm5 :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hTermBound11) hNondegL2) hX1
  have e1 : mainTerm5 * (slopeFactor + 1) * X = slopeFactor * (mainTerm5 - logP2) * X + (slopeFactor * logP2 + mainTerm5) * X := by ring
  have key : mainTerm5 * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - psiTwo3 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((mainTerm5 / J * g - Γ) * X) = mainTerm5 * (g * σ) * X - Γ * σ * J * X := by field_simp
  have hExpand18 : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - psiTwo3 / (σ * J) + ε) =
      len - Ψ₁ - psiTwo3 + ε * (σ * J) := by field_simp
  rw [eL, hExpand18]
  exact key

section CutParameters
variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

theorem inv_log_pow_div_sig_le (h : K.Admissible6) : K.invLogPow 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds.1
  have hl := h.eventually_lam_pos
  have hQ := h.prime_pow_real_pos 2
  have e : K.invLogPow 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sig_pos hQ, e]
  linarith

theorem four_div_sig_mul_j_le (h : K.Admissible6) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds.1
  have hl := h.eventually_one_le_lam
  have hQ := h.prime_pow_real_pos 2
  have hIndexJ : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.hundred_mul_pow_le_pow (by norm_num : 2 < 60)).trans h.powerBound3
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hHalfJLeSigJ : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.j_pos.le
  rw [div_le_div_iff₀ (mul_pos h.sig_pos h.j_pos) hQ]
  linarith

theorem triple_q_error_le_of_cube {m : ℕ} (h : K.Admissible6) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.Q_lower_bound
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have hMPowSixPos : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [hQEq, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem scaled_errors_le_of_cube {m : ℕ} (h : K.Admissible6) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.invLogPow 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := inv_log_pow_div_sig_le h
  have a2 := four_div_sig_mul_j_le h
  have a3 := triple_q_error_le_of_cube h hQ
  have hσ := h.sig_pos
  have hIndexJ := h.j_pos
  have hc : 0 < K.sig * K.J := mul_pos hσ hIndexJ
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1 : K.invLogPow 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2 : K.invLogPow 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1 hIndexJ.le
    have hScaledSigJLe : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem coordinate_and_rounding_error_le (h : K.Admissible6) : K.Q * K.sig * K.S.logP2 + K.J / 2 ≤ 2 * (K.invLogPow 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.sig_bounds.2, h.eventually_lam_pos]
  have hTermBound11 := h.xs2.2.1
  have hSLe3 : K.S.logP2 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.xs2.1, h.xs2.2.2.1]
  have hQ := h.qpow_pos
  have a1 : K.Q * K.sig * K.S.logP2 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hSLe3 hTermBound11 (mul_nonneg hQ.le h.eventually_lam_pos.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.invLogPow 60 * K.J := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    ring
  have a2 : K.Q * K.invLogPow 60 = K.invLogPow 59 := h.q_mul_invLogPow_succ 59
  have a3 : K.invLogPow 59 ≤ K.invLogPow 2 := h.errorBound_antitone (by norm_num)
  have hOneLeInvLogTwo : 1 ≤ K.invLogPow 2 := h.one_le_invLogPow (by norm_num)
  have hIndexJ := h.j_pos
  have hInvLogJLe : K.invLogPow 59 * K.J ≤ K.invLogPow 2 * K.J := mul_le_mul_of_nonneg_right a3 hIndexJ.le
  have hJLeInvLogTwoJ : K.J ≤ K.invLogPow 2 * K.J := le_mul_of_one_le_left hIndexJ.le hOneLeInvLogTwo
  rw [e, a2] at a1
  linarith

end CutParameters

section CMFieldProperties2
variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : LocalGeodesicModel K dep τ}

theorem generated_stage_value (V : a.WeightedFiltrationData) (x : G.StageDatum dep (ι → K.C → ℤ)) : A.Generated (V.val x) :=
  LocalExpansionData.generated_action _ ((V.fin _ _).2 _)

theorem generated_eval_of_generated {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.Generated (f i)) (x : LatticeExpression α) :
    A.Generated (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact LocalExpansionData.generated_sup ih ih'
  | inf x y ih ih' => exact LocalExpansionData.generated_inf ih ih'

theorem rel_mem_unit_interval (S S' : A.M.Sub Unit) : 0 ≤ ValuedLattice.rel S S' ∧ ValuedLattice.rel S S' ≤ 1 := by
  have h1 : ValuedLattice.val (S ⊓ S') ≤ ValuedLattice.val S := ValuedLattice.strict.monotone inf_le_left
  have h2 : ValuedLattice.val S ≤ ValuedLattice.val (⊤ : A.M.Sub Unit) := ValuedLattice.strict.monotone le_top
  have h3 : ValuedLattice.val (⊥ : A.M.Sub Unit) ≤ ValuedLattice.val (S ⊓ S') := ValuedLattice.strict.monotone bot_le
  have h4 : ValuedLattice.val (⊥ : A.M.Sub Unit) = 0 := CompleteValuedLattice.val_bot
  have h5 : ValuedLattice.val (⊤ : A.M.Sub Unit) = 1 := A.mass2
  unfold ValuedLattice.rel
  constructor <;> linarith

end CMFieldProperties2

section RuleSystem
variable {A : LocalExpansionData} {T : RuleSystem} {K : ValueContext A T.n} {a : LocalGeodesicModel K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def mapStageCoordinates (x : E.LiftedConstraints.FieldInequalityAt T) : G.StageDatum T.dep (T.ι → K.C → ℤ) :=
  G.StageDatum.map (fun v : E.LiftedConstraints.CoordinateFamily T => c v.1) x

def optionalVertexCoordinates (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem generated_mapped_expression_value (V : a.WeightedFiltrationData) (x : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T)) :
    A.Generated (x.eval fun b => V.val (mapStageCoordinates c b)) :=
  generated_eval_of_generated (fun _ => generated_stage_value V _) x

theorem map_stage_zero (hz : c T.o = 0) (s t : SignedDigitExpansion T.dep → ℝ≥0) (β : ℝ) :
    mapStageCoordinates c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.StageDatum T.dep (T.ι → K.C → ℤ))) hz

theorem map_stage_singleton_approx (hz : c T.o = 0) (s : CoordinateModels.InfiniteDepthScaling) (ϖ : T.ι) (g θ : ℝ) :
    mapStageCoordinates c (G.InfiniteDepthScaling.slotSubsetStageDatum T.dep s (0 : E.LiftedConstraints.CoordinateFamily T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.SignedDigitExpansion.slot β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.coordinateCountOverSlots T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.SignedDigitExpansion.slot β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.coordinateCountOverSlots T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.StageDatum T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem optional_coordinates_admissible (hadm : ∀ v, a.IsAdmissibleExtension (c v)) : ∀ o, a.IsAdmissibleExtension (optionalVertexCoordinates c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem mapped_stage_within_bounds {m : ℕ} (hadm : ∀ v, a.IsAdmissibleExtension (c v)) {b : E.LiftedConstraints.FieldInequalityAt T}
    (hb : E.LiftedConstraints.FieldInequalityAt.withinBounds T m b) : a.withinBounds (mapStageCoordinates c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem mapped_expression_within_bounds {m : ℕ} (hadm : ∀ v, a.IsAdmissibleExtension (c v)) {x : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T)}
    (hx : x.everyAtom (E.LiftedConstraints.FieldInequalityAt.withinBounds T m)) : (x.map (mapStageCoordinates c)).everyAtom a.withinBounds :=
  LatticeExpression.everyAtom.compose_sum (q' := a.withinBounds) (g := fun b => LatticeExpression.atom (mapStageCoordinates c b))
    (fun _ hb => mapped_stage_within_bounds hadm hb) hx

theorem mapped_stage_support_cases {m : ℕ} (hz : c T.o = 0) (hLogPowLe4 : ∀ v ∈ T.small, HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (c v)) :
    ∀ (o : Option T.V) (b : E.LiftedConstraints.FieldInequalityAt T), E.LiftedConstraints.FieldInequalityAt.withinBounds T m b → E.LiftedConstraints.FieldInequalityAt.supportedAtVertex T o b →
      (mapStageCoordinates c b).y = optionalVertexCoordinates c o ∨ ((mapStageCoordinates c b).y = 0 ∧ (mapStageCoordinates c b).s ≤ (mapStageCoordinates c b).t) ∨
        (optionalVertexCoordinates c o = 0 ∧ HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (mapStageCoordinates c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, hLogPowLe4 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.LiftedConstraints.FieldInequalityAt.GenericFiberDistBound T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem mapped_atom_count_le_q {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T)}
    (hw : atomCount x ≤ 35 * m ^ 3) :
    atomCount (x.map (mapStageCoordinates c)) ≤ K.Q := by
  rw [CoordinateModels.AuxiliaryEstimate.atomCount_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem mapped_atom_count_sum_le_q {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T)}
    (hw : atomCount x + atomCount x' ≤ 35 * m ^ 3) :
    atomCount (x.map (mapStageCoordinates c)) + atomCount (x'.map (mapStageCoordinates c)) ≤ K.Q := by
  rw [CoordinateModels.AuxiliaryEstimate.atomCount_map, CoordinateModels.AuxiliaryEstimate.atomCount_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end RuleSystem


section CoordinateSetup
variable {A : LocalExpansionData} {T : RuleSystem} {K : ValueContext A T.n} {a : LocalGeodesicModel K T.dep T.τ} {Q' : ℕ} {M : A.CoordPolynomial}
  {y : T.V → T.ι → A.CoordPolynomial} {e : T.V → T.ι → ℕ}

def rulePieceExponent (s : CoordinateModels.InfiniteDepthScaling) (K : ValueContext A T.n) (f : ArithmeticCore.RulePiece T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def rulePiecePower (y : T.V → T.ι → A.CoordPolynomial) (s : CoordinateModels.InfiniteDepthScaling) (K : ValueContext A T.n) (r : ArithmeticCore.Rule2 T.ι T.V)
    (f : ArithmeticCore.RulePiece T.ι T.V) : A.CoordPolynomial :=
  y r.z f.ϖ ^ rulePieceExponent s K f

theorem rule_coordinate_dvd_modulus (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules)
    {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((hWitness.sum_product_of_injective_placement r hr) f hf).1

theorem rule_coordinate_ne_zero (hM : M ≠ 0) (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) {r : ArithmeticCore.Rule2 T.ι T.V}
    (hr : r ∈ T.rules) {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ rule_coordinate_dvd_modulus hWitness hr hf))

theorem rule_piece_power_ne_zero {s : CoordinateModels.InfiniteDepthScaling} (hM : M ≠ 0) (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e)
    {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) :
    rulePiecePower y s K r f ≠ 0 :=
  pow_ne_zero _ (rule_coordinate_ne_zero hM hWitness hr hf)

theorem rule_coordinate_log_norm_le_half_j {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hK : K.Admissible6) (hT : E.LiftedConstraints.satisfiesStageHypotheses T s m)
    (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules)
    {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) : logNorm2 (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hWitness.sum_product_of_injective_placement r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hIndexJ := hK.j_pos
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left hIndexJ.le (by linarith)
  linarith

theorem rule_piece_exponent_bounds (s : CoordinateModels.InfiniteDepthScaling) (K : ValueContext A T.n) (f : ArithmeticCore.RulePiece T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (rulePieceExponent s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ rulePieceExponent s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.CoordPolynomial} {vertexAtPlace : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem coeff_origin_eq_zero (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) (hc : CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hWitness.zero l)

theorem coordinates_zero_of_weight_ne_tau (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) (hc : CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c)
    {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hWitness.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem rule_value_ne_zero_and_dvd (hM : M ≠ 0) (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) (hc : CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c)
    {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ vertexAtPlace) {f : ArithmeticCore.RulePiece T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (rule_coordinate_ne_zero hM hWitness hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end CoordinateSetup

section Laws
variable {A : LocalExpansionData} {T : RuleSystem} {K : ValueContext A T.n} {a : LocalGeodesicModel K T.dep T.τ} {Q' : ℕ} {M m₀ : A.CoordPolynomial}
  {vertexAtPlace : List T.V} {y : T.V → T.ι → A.CoordPolynomial} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem normalized_rule_slope_bound (V : a.WeightedFiltrationData) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (hK : K.Admissible6)
    (hT : E.LiftedConstraints.satisfiesStageHypotheses T s m) (hBase4 : hasAtMostOnePlacement T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hShiftLift2 : divisorPowersControlledAt K a.q M)
    (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ vertexAtPlace ∧ a.HasAlmostFixedWeightedPoint r.ω)
    (hc : CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c) (hAdmissible48 : PairedExpressionRelationBound V) (hLogBound28 : ∀ x : A.CoordPolynomial, 0 ≤ logNorm2 x)
    (hRules : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) (x x' : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T))
    (hx : x.everyAtom (E.LiftedConstraints.FieldInequalityAt.withinBounds T m)) (hx' : x'.everyAtom (E.LiftedConstraints.FieldInequalityAt.withinBounds T m))
    (hw : atomCount x + atomCount x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (mapStageCoordinates c b)) ≤
      V.val (mapStageCoordinates c ⟨0, 0, Pi.single β 1, 0⟩))
    (hCut3 : ((x.eval fun b => V.val (mapStageCoordinates c b)) ⊔ (x'.eval fun b => V.val (mapStageCoordinates c b))) ⊓
      V.val (mapStageCoordinates c (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (mapStageCoordinates c b))) :
    ((r.pl.map fun f => logNorm2 (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        ValuedLattice.rel (x.eval fun b => V.val (mapStageCoordinates c b)) (x'.eval fun b => V.val (mapStageCoordinates c b)) ≤
      (r.pl.map fun f => A.B.relativeHeightAwayFrom a.q (rulePiecePower y s K r f) (x.eval fun b => V.val (mapStageCoordinates c b))
          (x'.eval fun b => V.val (mapStageCoordinates c b)) / (K.sig * K.J)).sum -
        a.latticeValue (c r.z) (x.eval fun b => V.val (mapStageCoordinates c b)) / (K.sig * K.J) -
        a.latticeValue 0 (x'.eval fun b => V.val (mapStageCoordinates c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := coeff_origin_eq_zero hWitness hc
  have hβ' : ∀ β, (x.map (mapStageCoordinates c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [LatticeExpression.eval_map2, ← map_stage_zero hz]
    exact hβ β
  have hEvalSupInf : ((x.map (mapStageCoordinates c)).eval V.val ⊔ (x'.map (mapStageCoordinates c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.SignedDigitExpansion.slot β), r.γ * s.N⟩ ≤ (x'.map (mapStageCoordinates c)).eval V.val := by
    rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2, ← map_stage_zero hz]
    exact hCut3
  have hL := hAdmissible48 (c r.z) r.ω (r.γ * s.N) (x.map (mapStageCoordinates c)) (x'.map (mapStageCoordinates c)) (hc.adm r.z)
    (hS r hr).2 (hRules r hr).1 (coordinates_zero_of_weight_ne_tau hWitness hc hr) (mapped_expression_within_bounds hc.adm hx)
    (mapped_expression_within_bounds hc.adm hx') (mapped_atom_count_sum_le_q hQ hw) hβ' hEvalSupInf
  rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2] at hL
  have hW := generated_mapped_expression_value (c := c) V x
  have hW' := generated_mapped_expression_value (c := c) V x'
  have hIoNonneg2 := (K.S.additionLawsExistIff.twist.pairingNonneg a.q a.Λ _ _ hW hW').1
  have hErrSum := (scaled_errors_le_of_cube hK hQ).1
  have hInvLogTwoJNonneg := mul_nonneg (hK.errorBound_pos 2).le hK.j_pos.le
  have hlen := hBase4 r hr
  rcases hPl2 : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact normalized_slope_of_nonneg hK.sig_pos hK.j_pos hIoNonneg2 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [hPl2]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, hLeQ⟩ := (hRules r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sig_pos.le
    obtain ⟨hCountCondition, hCountBound⟩ := rule_piece_exponent_bounds s K f hx0
    have hCountNonneg : (0 : ℝ) ≤ rulePieceExponent s K f := Nat.cast_nonneg _
    have hTermBound11 := hK.xs2.2.1
    have hFormulaRight := (hShiftLift2 _ (rulePieceExponent s K f) (rule_coordinate_dvd_modulus hWitness hr hf)).2
    have hix := (K.S.additionLawsExistIff.len.index a.q (rulePiecePower y s K r f) _ _ ⊥
      (rule_piece_power_ne_zero hM hWitness hr hf) hW hW').2.2
    have hNondegL2 := rule_coordinate_log_norm_le_half_j hK hT hWitness hr hf
    have hCountMulLe : (rulePieceExponent s K f : ℝ) * K.S.logP2 ≤ K.Q * K.sig * K.S.logP2 :=
      mul_le_mul_of_nonneg_right (hCountCondition.trans (mul_le_mul_of_nonneg_right hLeQ hK.sig_pos.le)) hTermBound11
    have hWeightSum9 := coordinate_and_rounding_error_le hK
    obtain ⟨hXNonneg14, hX1⟩ := rel_mem_unit_interval (x.eval fun b => V.val (mapStageCoordinates c b))
      (x'.eval fun b => V.val (mapStageCoordinates c b))
    exact normalized_slope_of_degree_bound hK.sig_pos hK.j_pos hXNonneg14 hX1 (hLogBound28 _) hCountNonneg hTermBound11 hCountBound hFormulaRight hix hL
      (e' := 2 * (K.invLogPow 2 * K.J)) (by linarith) (by linarith)
  · rw [hPl2] at hlen
    simp at hlen

def core_slope_of_bounded_components (V : a.WeightedFiltrationData) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (hK : K.Admissible6)
    (hT : E.LiftedConstraints.satisfiesStageHypotheses T s m) (hBase4 : hasAtMostOnePlacement T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hShiftLift2 : divisorPowersControlledAt K a.q M)
    (hWitness : AdmissibleRuleCoordinates T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ vertexAtPlace ∧ a.HasAlmostFixedWeightedPoint r.ω)
    (hc : CommonMultiplierCoordinateLift a vertexAtPlace y e m₀ c) (htop : ExpressionRelationValueUpperBound V) (hClosedV : StageRelationValueLowerBound V) (hcon : DepthOneRelativeHeightAwayFromBound V)
    (hAdmissible48 : PairedExpressionRelationBound V) (hLogBound28 : ∀ x : A.CoordPolynomial, 0 ≤ logNorm2 x)
    (hRules : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.LiftedConstraints.LatticeModel2 T s m (fun v l => logNorm2 (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (mapStageCoordinates c b)
  Ψ o S := a.latticeValue (optionalVertexCoordinates c o) S / (K.sig * K.J)
  io S S' := A.B.joinDefectAwayFrom a.q S S' / (K.sig * K.J)
  finiteIndex r f S S' := A.B.relativeHeightAwayFrom a.q (rulePiecePower y s K r f) S S' / (K.sig * K.J)
  ioNonneg x x' := div_nonneg (K.S.additionLawsExistIff.twist.pairingNonneg a.q a.Λ _ _ (generated_mapped_expression_value V x)
      (generated_mapped_expression_value V x')).1 (mul_pos hK.sig_pos hK.j_pos).le
  rel_bound r hr f hf S S' := by
    have hle := (K.S.additionLawsExistIff.len.le a.q (rulePiecePower y s K r f) S S' (rule_piece_power_ne_zero hM hWitness hr hf)).2
    rw [rulePiecePower, (hShiftLift2 _ _ (rule_coordinate_dvd_modulus hWitness hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((hRules r hr).2 f hf).2.1 hK.sig_pos.le
    refine div_mul_le_cancel_scale hK.sig_pos hK.j_pos
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (rel_mem_unit_interval S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (rule_piece_exponent_bounds s K f hx0).1 (hLogBound28 _)
  finiteIndex_triangle r hr f hf S S' S'' := div_le_add_div_of_le_add (mul_pos hK.sig_pos hK.j_pos)
      (K.S.additionLawsExistIff.len.degree_blockSum_ge a.q _ S S' S'' (rule_piece_power_ne_zero hM hWitness hr hf))
  supMono r hr f hf x x' S := div_le_three_divs_of_le_sum (mul_pos hK.sig_pos hK.j_pos)
      (K.S.additionLawsExistIff.len.index a.q _ _ _ S (rule_piece_power_ne_zero hM hWitness hr hf) (generated_mapped_expression_value V x)
        (generated_mapped_expression_value V x')).1
  inf_bound r hr f hf x x' S := div_le_three_divs_of_le_sum (mul_pos hK.sig_pos hK.j_pos)
      (K.S.additionLawsExistIff.len.index a.q _ _ _ S (rule_piece_power_ne_zero hM hWitness hr hf) (generated_mapped_expression_value V x)
        (generated_mapped_expression_value V x')).2.1
  top o x hx hw := by
    have h := htop (optionalVertexCoordinates c o) (x.map (mapStageCoordinates c)) (optional_coordinates_admissible hc.adm o)
      (mapped_expression_within_bounds hc.adm hx) (mapped_atom_count_le_q hQ hw)
    rw [LatticeExpression.eval_map2] at h
    exact div_le_of_triple_bound (mul_pos hK.sig_pos hK.j_pos)
      (mul_nonneg (hK.errorBound_pos 2).le hK.j_pos.le) h (scaled_errors_le_of_cube hK hQ).1
  pairingNonneg o x x' := div_sum_le_of_four_error (mul_pos hK.sig_pos hK.j_pos)
      (K.S.additionLawsExistIff.twist.pairingNonneg a.q (a.mv (optionalVertexCoordinates c o) • a.Λ) _ _ (generated_mapped_expression_value V x)
        (generated_mapped_expression_value V x')).2 (scaled_errors_le_of_cube hK hQ).2
  hFlat8 o b hb hf := neg_le_div_of_triple_bound (mul_pos hK.sig_pos hK.j_pos)
      (mul_nonneg (hK.errorBound_pos 2).le hK.j_pos.le)
      (hClosedV (optionalVertexCoordinates c o) (mapStageCoordinates c b) (optional_coordinates_admissible hc.adm o) (mapped_stage_within_bounds hc.adm hb)
        (mapped_stage_support_cases (coeff_origin_eq_zero hWitness hc) hc.small o b hb hf)) (scaled_errors_le_of_cube hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hPl2⟩ := hRules r hr
    obtain ⟨hFCondition, hg0, hLeQ⟩ := hPl2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sig_pos.le
    obtain ⟨divisor, hdvd⟩ := rule_value_ne_zero_and_dvd hM hWitness hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (rulePieceExponent s K f) (f.g * s.N)
      (G.coordinateCountOverSlots T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.SignedDigitExpansion.slot β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hFCondition divisor hdvd (hShiftLift2 _ _ (rule_coordinate_dvd_modulus hWitness hr hf)).1 hLeQ (rule_piece_exponent_bounds s K f hx0).1
      (rule_piece_exponent_bounds s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← map_stage_singleton_approx (coeff_origin_eq_zero hWitness hc) s f.ϖ f.g r.θ] at h
    exact div_le_of_triple_mul_bound (mul_pos hK.sig_pos hK.j_pos) h (scaled_errors_le_of_cube hK hQ).1
  hRuleConsistent r hr x x' hx hx' _ _ hw hβ hCut3 :=
    normalized_rule_slope_bound V s m hK hT hBase4 hQ hM hShiftLift2 hWitness hS hc hAdmissible48 hLogBound28 hRules hr x x' hx hx' hw hβ hCut3

end Laws

end BoundedCoreSlope

open BoundedCoreSlope in
theorem bounded_core_slope_reduction : houseTransferReduction := by
  intro hAuxInput hFormulaInput A T K a V s m Q' M m₀ vertexAtPlace y e c hK hT hBase4 hQ hM hShiftLift2 hWitness hS hc htop hClosedV hcon
    hAdmissible48
  obtain ⟨-, -, -, hRules, -⟩ := hFormulaInput T K s m hT hQ
  exact ⟨core_slope_of_bounded_components V s m hK hT hBase4 hQ hM hShiftLift2 hWitness hS hc htop hClosedV hcon hAdmissible48
      (fun x => (hAuxInput x x).1) hRules,
    fun x => congrArg ValuedLattice.val (LatticeExpression.eval_map2 V.val (mapStageCoordinates c) x).symm⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
