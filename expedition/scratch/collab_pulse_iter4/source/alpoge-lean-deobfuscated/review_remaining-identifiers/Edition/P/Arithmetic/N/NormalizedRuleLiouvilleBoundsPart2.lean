/- Reading edition
Maps lifted constraints to integer coordinate numerators and combines coprimality,
relation estimates and explicit error bounds to obtain normalized Liouville inequalities
for rule pieces.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependenciesPart2
import P.Arithmetic.V.ValueContextPowerAndErrorArithmeticPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem integerLogHeight_eq_log_natAbs (x : ℤ) : ArithmeticCore.integerLogHeight x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ArithmeticCore.integerLogHeight]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [ArithmeticCore.integerLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem sum_fin_getElem_eq_sum_map {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_getElem_eq_sum_map F l]
    simp

theorem div_le_of_three_mul_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_le_div_of_three_mul_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem div_le_of_le_three_mul {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_le_div_add_div3 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_le_add_div_three {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem add_div_le_add_div_add {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem div_scale_le_of_mul_bound {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (hIndexJ : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hIndexJ), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hIndexJ.ne']
  ring

theorem normalized_sum_sub_le {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ offset20 E ε : ℝ} (hσ : 0 < σ) (hIndexJ : 0 < J)
    (h6 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - offset20 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - offset20 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hIndexJ
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hIndexJ.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := h6.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (offset20 / (σ * J)) = offset20 := mul_div_cancel₀ _ hc.ne'
  have hExpand : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - offset20 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (offset20 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [hExpand, e₁, e₀, eL]
  linarith

theorem normalized_list_sum_sub_le {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ offset20 E ε : ℝ} (hσ : 0 < σ)
    (hIndexJ : 0 < J) (h6 : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - offset20 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - offset20 / (σ * J) + ε := by
  rw [← sum_fin_getElem_eq_sum_map, ← sum_fin_getElem_eq_sum_map]
  exact normalized_sum_sub_le (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ hIndexJ h6 hL hE

section ContextLemmas
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n}

theorem invLogPow_two_div_sig_le (h : K.Admissible6) : K.invLogPow 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds_in_terms_of_lam.1
  have hl := h.eventually_lam_pos
  have hQ := h.prime_pow_real_pos 2
  have e : K.invLogPow 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [ValueContext.Admissible6.inv_log_pow_eq_div]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sig_pos hQ, e]
  linarith

theorem four_div_le_two_div_sq (h : K.Admissible6) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds_in_terms_of_lam.1
  have hl := h.eventually_one_le_lam
  have hQ := h.prime_pow_real_pos 2
  have hIndexJ : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.hundred_mul_q_pow_le_of_lt_real (by norm_num : 2 < 60)).trans h.powerBound3
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hHalfJLeSigJ : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.j_pos.le
  rw [div_le_div_iff₀ (mul_pos h.sig_pos h.j_pos) hQ]
  linarith

theorem three_mul_two_div_sq_le {m : ℕ} (h : K.Admissible6) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.Q_lower_bound
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [hQEq, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem budget_le_sig_mul_J {m : ℕ} (h : K.Admissible6) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.invLogPow 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := invLogPow_two_div_sig_le h
  have a2 := four_div_le_two_div_sq h
  have a3 := three_mul_two_div_sq_le h hQ
  have hσ := h.sig_pos
  have hIndexJ := h.j_pos
  have hc : 0 < K.sig * K.J := mul_pos hσ hIndexJ
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1 : K.invLogPow 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2 : K.invLogPow 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1 hIndexJ.le
    have hScaledSigJLe : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have b1 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end ContextLemmas

section CMFieldProperties2
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : LocalGeodesicModel K dep τ}

theorem LocalGeodesicModel.WeightedFiltrationData.generated_val (V : a.WeightedFiltrationData) (x : G.StageDatum dep (ι → ℤ)) : A.Generated (V.val x) :=
  ArithmeticModel.generated_action _ ((V.fin _ _).2 _)

theorem generated_eval {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.Generated (f i)) (x : LatticeExpression α) : A.Generated (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact ArithmeticModel.generated_sup ih ih'
  | inf x y ih ih' => exact ArithmeticModel.generated_inf ih ih'

end CMFieldProperties2

section RuleSystem
variable {A : ArithmeticModel} {d : DegreeTheory A} (T : RuleSystem) {K : ValueContext d T.n} (a : LocalGeodesicModel K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def numeratorStageDatum (x : LiftedConstraints.FieldInequalityAt T) : G.StageDatum T.dep (T.ι → ℤ) :=
  G.StageDatum.map (fun v : LiftedConstraints.CoordinateFamily T => rescaledVector a.q a.SubmodulesInCoordinateSpan y e v.1) x

def optionVector (o : Option T.V) : T.ι → ℤ := o.elim 0 (rescaledVector a.q a.SubmodulesInCoordinateSpan y e)

variable {T a y e}

theorem generated_eval_numerator_stage (V : a.WeightedFiltrationData) (x : LatticeExpression (LiftedConstraints.FieldInequalityAt T)) :
    A.Generated (x.eval fun b => V.val (numeratorStageDatum T a y e b)) :=
  generated_eval (fun _ => V.generated_val _) x

theorem numerator_stage_zero (hz : rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0) (s t : SignedDigitExpansion T.dep → ℝ≥0) (β : ℝ) :
    numeratorStageDatum T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.StageDatum T.dep (T.ι → ℤ))) hz

theorem numeratorStageDatum_singleton (hz : rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0) (s : CoordinateModels.InfiniteDepthScaling) (ϖ : T.ι) (g θ : ℝ) :
    numeratorStageDatum T a y e (G.InfiniteDepthScaling.slotSubsetStageDatum T.dep s (0 : LiftedConstraints.CoordinateFamily T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.SignedDigitExpansion.slot β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.coordinateCountOverSlots T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o, fun β => if G.SignedDigitExpansion.slot β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.coordinateCountOverSlots T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.StageDatum T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem admissible_optionVector (hadm : ∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)) : ∀ o, a.IsAdmissibleExtension (optionVector T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem numerator_stage_within_bounds {m : ℕ} (hadm : ∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)) {b : LiftedConstraints.FieldInequalityAt T}
    (hb : LiftedConstraints.FieldInequalityAt.withinBounds T m b) : a.withinBounds (numeratorStageDatum T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem map_numerator_every_atom_bounded {m : ℕ} (hadm : ∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)) {x : LatticeExpression (LiftedConstraints.FieldInequalityAt T)}
    (hx : x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m)) : (x.map (numeratorStageDatum T a y e)).everyAtom a.withinBounds :=
  LatticeExpression.everyAtom.compose_sum (q' := a.withinBounds) (g := fun b => LatticeExpression.atom (numeratorStageDatum T a y e b)) (fun _ hb => numerator_stage_within_bounds hadm hb) hx

theorem stageDatum_cases {m : ℕ} (hz : rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0)
    (hLogPowLe4 : ∀ v ∈ T.small, HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)) :
    ∀ (o : Option T.V) (b : LiftedConstraints.FieldInequalityAt T), LiftedConstraints.FieldInequalityAt.withinBounds T m b → LiftedConstraints.FieldInequalityAt.supportedAtVertex T o b →
      (numeratorStageDatum T a y e b).y = optionVector T a y e o ∨
        ((numeratorStageDatum T a y e b).y = 0 ∧ (numeratorStageDatum T a y e b).s ≤ (numeratorStageDatum T a y e b).t) ∨
        (optionVector T a y e o = 0 ∧ HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (numeratorStageDatum T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, hLogPowLe4 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ LiftedConstraints.FieldInequalityAt.GenericFiberDistBound T b) with h | ⟨h0, hst⟩
    · left
      show rescaledVector a.q a.SubmodulesInCoordinateSpan y e b.y.1 = rescaledVector a.q a.SubmodulesInCoordinateSpan y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show rescaledVector a.q a.SubmodulesInCoordinateSpan y e b.y.1 = 0
      rw [h0]
      exact hz

theorem atomCount_map_le {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : LatticeExpression (LiftedConstraints.FieldInequalityAt T)} (hw : atomCount x ≤ 35 * m ^ 3) :
    atomCount (x.map (numeratorStageDatum T a y e)) ≤ K.Q := by
  rw [CoordinateModels.AuxiliaryEstimate.atomCount_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem atomCount_map_add_le {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : LatticeExpression (LiftedConstraints.FieldInequalityAt T)}
    (hw : atomCount x + atomCount x' ≤ 35 * m ^ 3) : atomCount (x.map (numeratorStageDatum T a y e)) + atomCount (x'.map (numeratorStageDatum T a y e)) ≤ K.Q := by
  rw [CoordinateModels.AuxiliaryEstimate.atomCount_map, CoordinateModels.AuxiliaryEstimate.atomCount_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem coordinateNumerator_pos {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < rescaledVector a.q a.SubmodulesInCoordinateSpan y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem natAbs_dvd_coordinateNumerator (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ rescaledVector a.q a.SubmodulesInCoordinateSpan y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end RuleSystem

section ChartLemmas
variable {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {K : ValueContext d T.n} {a : LocalGeodesicModel K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem rule_piece_scaled_weight_nonneg {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (hK : K.Admissible6)
    {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.N_pos.le) hK.sig_pos.le

theorem prime_not_dvd_rule_piece_natAbs (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules)
    {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((hWitness.sum_product_of_injective_placement r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem rule_piece_natAbs_pairwise_coprime (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have hRadius := (hWitness.sum_product_of_injective_placement r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hRadius i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hRadius j i j.2 i.2 h))

theorem rescaledVector_eq_zero_off_target (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → rescaledVector a.q a.SubmodulesInCoordinateSpan y e r.z l = 0 := by
  intro l hl
  rcases hWitness.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [rescaledVector, h0, zero_mul]

end ChartLemmas

section Laws
variable {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {K : ValueContext d T.n} {a : LocalGeodesicModel K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem relation_bound_of_rule_gap (V : a.WeightedFiltrationData) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (hWitness : AdmissibleCoordinates T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω) (hLiouville : hasLiouvilleBound V) (hadm : ∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v))
    (hz : rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : LatticeExpression (LiftedConstraints.FieldInequalityAt T)) (hx : x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m)) (hx' : x'.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m))
    (hw : atomCount x + atomCount x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (numeratorStageDatum T a y e b)) ≤
      V.val (numeratorStageDatum T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hCut3 : ((x.eval fun b => V.val (numeratorStageDatum T a y e b)) ⊔ (x'.eval fun b => V.val (numeratorStageDatum T a y e b))) ⊓
      V.val (numeratorStageDatum T a y e (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (numeratorStageDatum T a y e b))) :
    joinDefectAwayFrom A a.q (x.eval fun b => V.val (numeratorStageDatum T a y e b)) (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * ValuedLattice.rel (x.eval fun b => V.val (numeratorStageDatum T a y e b)) (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) -
        a.latticeValue (rescaledVector a.q a.SubmodulesInCoordinateSpan y e r.z) (x.eval fun b => V.val (numeratorStageDatum T a y e b)) - a.latticeValue 0 (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) + K.invLogPow 2 * K.J := by
  have hβ' : ∀ β, (x.map (numeratorStageDatum T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [LatticeExpression.eval_map2, ← numerator_stage_zero hz]
    exact hβ β
  have hEvalLe : ((x.map (numeratorStageDatum T a y e)).eval V.val ⊔ (x'.map (numeratorStageDatum T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.SignedDigitExpansion.slot β), r.γ * s.N⟩ ≤ (x'.map (numeratorStageDatum T a y e)).eval V.val := by
    rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2, ← numerator_stage_zero hz]
    exact hCut3
  have hL := hLiouville (rescaledVector a.q a.SubmodulesInCoordinateSpan y e r.z) r.ω (r.γ * s.N) (x.map (numeratorStageDatum T a y e))
    (x'.map (numeratorStageDatum T a y e)) (hadm r.z) (hS r hr) hω (rescaledVector_eq_zero_off_target hWitness hr) (map_numerator_every_atom_bounded hadm hx)
    (map_numerator_every_atom_bounded hadm hx') (atomCount_map_add_le hQ hw) hβ' hEvalLe
  rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2] at hL
  exact hL

theorem rule_piece_shifted_sum_le (V : a.WeightedFiltrationData) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (hK : K.Admissible6) (hT : LiftedConstraints.satisfiesStageHypotheses T s m)
    (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) (x x' : LatticeExpression (LiftedConstraints.FieldInequalityAt T)) :
    ∑ i : Fin r.pl.length, (ArithmeticCore.integerLogHeight (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        ValuedLattice.rel (x.eval fun b => V.val (numeratorStageDatum T a y e b)) (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) -
      Preliminaries.weightedShiftedRelation A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (numeratorStageDatum T a y e b))
        (x'.eval fun b => V.val (numeratorStageDatum T a y e b))) ≤
      joinDefectAwayFrom A a.q (x.eval fun b => V.val (numeratorStageDatum T a y e b)) (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) := by
  have h := (infinite_depth_scaling_laws.exact.both_finiteness_of_orthogonality A d a.q _ _ (generated_eval_numerator_stage (y := y) (e := e) V x)
    (generated_eval_numerator_stage (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => rule_piece_scaled_weight_nonneg hT hK hr (List.getElem_mem i.2)) (fun i => prime_not_dvd_rule_piece_natAbs hWitness hr (List.getElem_mem i.2))
    (rule_piece_natAbs_pairwise_coprime hWitness hr)
  simp only [← integerLogHeight_eq_log_natAbs] at h
  exact h

theorem relationValue_diff_le (V : a.WeightedFiltrationData) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (hK : K.Admissible6) (hT : LiftedConstraints.satisfiesStageHypotheses T s m)
    (hQ : K.Q = 100 * m ^ 3) (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω) (hLiouville : hasLiouvilleBound V)
    (hadm : ∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v)) (hz : rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0)
    {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : LatticeExpression (LiftedConstraints.FieldInequalityAt T))
    (hx : x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m)) (hx' : x'.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m)) (hw : atomCount x + atomCount x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (numeratorStageDatum T a y e b)) ≤
      V.val (numeratorStageDatum T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hCut3 : ((x.eval fun b => V.val (numeratorStageDatum T a y e b)) ⊔ (x'.eval fun b => V.val (numeratorStageDatum T a y e b))) ⊓
      V.val (numeratorStageDatum T a y e (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (numeratorStageDatum T a y e b))) :
    ((r.pl.map fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        ValuedLattice.rel (x.eval fun b => V.val (numeratorStageDatum T a y e b)) (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) ≤
      (r.pl.map fun f => Preliminaries.weightedShiftedRelation A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (numeratorStageDatum T a y e b))
        (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) / (K.sig * K.J)).sum -
        a.latticeValue (rescaledVector a.q a.SubmodulesInCoordinateSpan y e r.z) (x.eval fun b => V.val (numeratorStageDatum T a y e b)) / (K.sig * K.J) -
        a.latticeValue 0 (x'.eval fun b => V.val (numeratorStageDatum T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := relation_bound_of_rule_gap V s m hQ hWitness hS hLiouville hadm hz hr hω x x' hx hx' hw hβ hCut3
  have h6 := rule_piece_shifted_sum_le V s m infinite_depth_scaling_laws hK hT hWitness hr x x'
  have hKBound : K.invLogPow 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (budget_le_sig_mul_J hK hQ).1
    have h0 : 0 ≤ K.invLogPow 2 * K.J := mul_nonneg (hK.errorBound_pos 2).le hK.j_pos.le
    linarith
  exact normalized_list_sum_sub_le r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ))
    (fun f => Preliminaries.weightedShiftedRelation A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (numeratorStageDatum T a y e b))
      (x'.eval fun b => V.val (numeratorStageDatum T a y e b)))
    (fun f => f.g * s.N) hK.sig_pos hK.j_pos h6 hL hKBound

def core_slope_of_bounded_components (V : a.WeightedFiltrationData) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (hK : K.Admissible6) (hT : LiftedConstraints.satisfiesStageHypotheses T s m)
    (hQ : K.Q = 100 * m ^ 3) (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω) (htop : hasExpressionValueUpperBound V)
    (hFin5 : hasStageValueLowerBound V) (hcon : hasDepthOneCongruenceBound V) (hLiouville : hasLiouvilleBound V) (hadm : ∀ v, a.IsAdmissibleExtension (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v))
    (hz : rescaledVector a.q a.SubmodulesInCoordinateSpan y e T.o = 0) (hLogPowLe4 : ∀ v ∈ T.small, HasBoundedPrimePowerFactorization K a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v))
    (hRules2 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    LiftedConstraints.LatticeModel2 T s m (fun v l => ArithmeticCore.integerLogHeight (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (numeratorStageDatum T a y e b)
  Ψ o S := a.latticeValue (optionVector T a y e o) S / (K.sig * K.J)
  io S S' := joinDefectAwayFrom A a.q S S' / (K.sig * K.J)
  finiteIndex r f S S' := Preliminaries.weightedShiftedRelation A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  ioNonneg x x' := div_nonneg (infinite_depth_scaling_laws.exact.zilber_pink_of_orthogonal_to_both A d a.q a.Λ _ _ (generated_eval_numerator_stage (y := y) (e := e) V x)
      (generated_eval_numerator_stage (y := y) (e := e) V x')).1 (mul_pos hK.sig_pos hK.j_pos).le
  rel_bound r hr f hf S S' := div_scale_le_of_mul_bound hK.sig_pos hK.j_pos
      (infinite_depth_scaling_laws.steps.1 A (y r.z f.ϖ).natAbs _ S S' (rule_piece_scaled_weight_nonneg hT hK hr hf)).2 (integerLogHeight_eq_log_natAbs _)
  finiteIndex_triangle r hr f hf S S' S'' := div_le_div_add_div3 (mul_pos hK.sig_pos hK.j_pos)
      (infinite_depth_scaling_laws.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (rule_piece_scaled_weight_nonneg hT hK hr hf))
  supMono r hr f hf x x' S := div_le_add_div_three (mul_pos hK.sig_pos hK.j_pos)
      ((infinite_depth_scaling_laws.exact.both_finiteness_of_orthogonality A d a.q _ _ (generated_eval_numerator_stage (y := y) (e := e) V x) (generated_eval_numerator_stage (y := y) (e := e) V x')).2.1
        _ _ S (rule_piece_scaled_weight_nonneg hT hK hr hf) (prime_not_dvd_rule_piece_natAbs hWitness hr hf)).1
  inf_bound r hr f hf x x' S := div_le_add_div_three (mul_pos hK.sig_pos hK.j_pos)
      ((infinite_depth_scaling_laws.exact.both_finiteness_of_orthogonality A d a.q _ _ (generated_eval_numerator_stage (y := y) (e := e) V x) (generated_eval_numerator_stage (y := y) (e := e) V x')).2.1
        _ _ S (rule_piece_scaled_weight_nonneg hT hK hr hf) (prime_not_dvd_rule_piece_natAbs hWitness hr hf)).2
  top o x hx hw := by
    have h := htop (optionVector T a y e o) (x.map (numeratorStageDatum T a y e)) (admissible_optionVector hadm o) (map_numerator_every_atom_bounded hadm hx)
      (atomCount_map_le hQ hw)
    rw [LatticeExpression.eval_map2] at h
    exact div_le_of_three_mul_le (mul_pos hK.sig_pos hK.j_pos) (mul_nonneg (hK.errorBound_pos 2).le hK.j_pos.le) h
      (budget_le_sig_mul_J hK hQ).1
  pairingNonneg o x x' := add_div_le_add_div_add (mul_pos hK.sig_pos hK.j_pos)
      (infinite_depth_scaling_laws.exact.zilber_pink_of_orthogonal_to_both A d a.q (a.mv (optionVector T a y e o) • a.Λ) _ _ (generated_eval_numerator_stage (y := y) (e := e) V x)
        (generated_eval_numerator_stage (y := y) (e := e) V x')).2 (budget_le_sig_mul_J hK hQ).2
  hFlat8 o b hb hf := neg_le_div_of_three_mul_le (mul_pos hK.sig_pos hK.j_pos)
      (mul_nonneg (hK.errorBound_pos 2).le hK.j_pos.le)
      (hFin5 (optionVector T a y e o) (numeratorStageDatum T a y e b) (admissible_optionVector hadm o) (numerator_stage_within_bounds hadm hb)
        (stageDatum_cases hz hLogPowLe4 o b hb hf)) (budget_le_sig_mul_J hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hg⟩ := hRules2 r hr
    obtain ⟨gBound, hg0, hLabelSpec⟩ := hg f hf
    have h := hcon (rescaledVector a.q a.SubmodulesInCoordinateSpan y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.coordinateCountOverSlots T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.SignedDigitExpansion.slot β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) gBound (coordinateNumerator_pos ((hWitness.sum_product_of_injective_placement r hr).1 f hf).1) (natAbs_dvd_coordinateNumerator r.z f.ϖ) hg0 hLabelSpec
      (fun β => by simp only [Finset.mem_singleton])
    rw [← numeratorStageDatum_singleton hz s f.ϖ f.g r.θ] at h
    exact div_le_of_le_three_mul (mul_pos hK.sig_pos hK.j_pos) h (budget_le_sig_mul_J hK hQ).1
  hRuleConsistent r hr x x' hx hx' _ _ hw hβ hCut3 :=
    relationValue_diff_le V s m infinite_depth_scaling_laws hK hT hQ hWitness hS hLiouville hadm hz hr (hRules2 r hr).1 x x' hx hx' hw hβ hCut3

end Laws

theorem distanceStep_holds : DistanceStepReduction := by
  intro infinite_depth_scaling_laws hRules2 hnum A d T K a V s m Q' y e hK hT hQ hQ' hWitness hS htop hFin5 hcon hLiouville
  obtain ⟨-, hadm, hz, hLogPowLe4⟩ := hnum T a Q' y e hK hQ' hWitness
  obtain ⟨-, -, hCongruence⟩ := hRules2 T K s m hT hQ
  exact ⟨core_slope_of_bounded_components V s m infinite_depth_scaling_laws hK hT hQ hWitness hS htop hFin5 hcon hLiouville hadm hz hLogPowLe4 hCongruence,
    fun x => congrArg ValuedLattice.val (LatticeExpression.eval_map2 V.val (numeratorStageDatum T a y e) x).symm⟩

end ArithmeticCore.E.InfiniteDepthScaling
