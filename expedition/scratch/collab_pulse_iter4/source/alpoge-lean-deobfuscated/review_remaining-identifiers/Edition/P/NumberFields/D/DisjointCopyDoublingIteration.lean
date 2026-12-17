/- Reading edition
Pair a state with a renamed copy at each doubling step. The induction
tracks the joint law, Witt representation, size and cardinality bounds,
the error, the counter and the Gram distance up to the prescribed depth.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.B.BoxSumAdditivityOfStepFiltrations
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.L.LatticeFiltrationOperations
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.PrimeCoordinates.B.BoundedDiscreteFiltrationGramExpansion
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2
import P.Auxiliary.L.LocalLawsAndBoxCouplings

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)

namespace DisjointCopySystem

structure admissibleDefect (A : LocalExpansionData) (n : ℕ) where
  V : Type
  R : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  fintypeR : Fintype R
  decEqR : DecidableEq R
  Z : V → IntegerObservable
  z : V → ℝ
  w : R → V → A.CoordPolynomial
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] admissibleDefect.fintypeV admissibleDefect.decEqV admissibleDefect.fintypeR admissibleDefect.decEqR

variable {A : LocalExpansionData} {n : ℕ}

def IsDoublingWitness (K : ValueContext A n) (s : admissibleDefect A n) (p : finiteRenamingGroup × (s.V → IntegerObservable)) : Prop :=
  JointLawApproximation (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.WittRepresentable (Sum.elim s.Z p.2) (blockDiagWeights s.w s.w) (sumWeightVector s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    weightDist K.S (sumWeightVector s.a s.a) 0 = √2 * weightDist K.S s.a 0

open Classical in
def representativeOrZero (K : ValueContext A n) (s : admissibleDefect A n) : finiteRenamingGroup × (s.V → IntegerObservable) :=
  if h : ∃ p, IsDoublingWitness K s p then h.choose else (1, s.Z)

theorem chosen_doubling_witness_spec {K : ValueContext A n} {s : admissibleDefect A n} (h : ∃ p, IsDoublingWitness K s p) :
    IsDoublingWitness K s (representativeOrZero K s) := by
  unfold representativeOrZero
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : ValueContext A n) (s : admissibleDefect A n) : admissibleDefect A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeR := inferInstance
  decEqR := inferInstance
  Z := Sum.elim s.Z (representativeOrZero K s).2
  z := Sum.elim s.z s.z
  w := blockDiagWeights s.w s.w
  a := sumWeightVector s.a s.a
  y := s.y ⊞₂ (representativeOrZero K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def scaledGermValuation (K : ValueContext A n) (s₀ : admissibleDefect A n) : ℕ → admissibleDefect A n
  | 0 => s₀
  | l + 1 => next K (scaledGermValuation K s₀ l)

structure DoublingInvariant (K : ValueContext A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : admissibleDefect A n) : Prop where
  hCoordFamily : JointLawApproximation s.Z s.z 0
  size : ∀ α, K.hXAux ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.WittRepresentable s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.invLogPow 60 + 1)
  left_independent_input_proof : s.c + 1 = 2 ^ (l + 1)
  gram : weightDist K.S s.a 0 = √2 ^ l * g

theorem two_pow_succ_le_four_mul_pow {K : ValueContext A n} (hK : K.Admissible6) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem doubling_invariant_next {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : admissibleDefect A n} (hl : l < K.j₀) (I : DoublingInvariant K N g l s) :
    DoublingInvariant K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_succ_le_four_mul_pow hK hl
    have h₂ := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.left_independent_input_proof]
  obtain ⟨g', Z', hVanish88, hrep, hZSpec⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hCoordFamily I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := chosen_doubling_witness_spec ⟨(g', Z'), hVanish88, hrep, hZSpec⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.invLogPow 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.left_independent_input_proof]
  · change weightDist K.S (sumWeightVector s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem doubling_invariant_iterate {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {N : ℕ} {g : ℝ} {s₀ : admissibleDefect A n}
    (h₀ : DoublingInvariant K N g 0 s₀) : ∀ l ≤ K.j₀, DoublingInvariant K N g l (scaledGermValuation K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => doubling_invariant_next hK hD hl (doubling_invariant_iterate hK hD h₀ l (Nat.le_of_succ_le hl))

theorem scaled_bounds_and_centered_norm_le {K : ValueContext A n} (hK : K.Admissible6) (hM : ValueContextBounds) (hB : ProfileRenaming) (hR : representationMetricEstimates)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : admissibleDefect A n} (hl : l ≤ K.j₀)
    (I : DoublingInvariant K N g l s) :
    K.HasScaledBounds (K.Q ^ 43) s.y ∧ norm2 s.y.centerByFirstMoment ≤ √2 ^ l * g + 2 ^ l * (2 * K.invLogPow 60) := by
  have h₄ := two_pow_succ_le_four_mul_pow hK hl
  have hMomentLow := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 43) (by norm_num)
  have hMomentMid := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 59) (by norm_num)
  have hMomentHigh := hK.hundred_mul_pow_le_pow_nat (i := 57) (j := 60) (by norm_num)
  have hIProp := I.left_independent_input_proof
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hBCard := ((hB K hK).1 s.Z s.z 10 I.hCoordFamily I.size hcard (by norm_num)).1
  have hRSelf := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hBCard I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have hKBound := hK.one_le_invLogPow (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left hKBound h2
  have hErr := I.err
  rw [I.gram] at hRSelf
  linarith [(abs_sub_le_iff.1 hRSelf).1]

end DisjointCopySystem

open DisjointCopySystem in
theorem disjoint_copy_system_of_inputs : DisjointSupportSwaps := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y hVanish88 hsize hcard hrep
  let s₀ : admissibleDefect A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.invLogPow 60, 1⟩
  have h₀ : DoublingInvariant K (K.Q ^ 15 * 2 ^ K.r) (weightDist K.S a 0) 0 s₀ :=
    ⟨hVanish88, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (scaledGermValuation K s₀ l).y, fun l => (representativeOrZero K (scaledGermValuation K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact scaled_bounds_and_centered_norm_le hK hM hB hR le_rfl hl (doubling_invariant_iterate hK hD h₀ l hl)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory MetricCone

private theorem centered_sum_eq_sum_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.centerByFirstMoment ⊞₂ v.centerByFirstMoment = (u ⊞₂ v).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

private theorem quadratic_cross_term_bound {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (hK6 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hNormSq17 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have hMulSLe : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs hK6
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have hAddMulNonneg : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg hK6 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have hKELeK : k * e ≤ k := mul_le_of_le_one_right hK6 e1
  have hKSqESqLeKSq : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hDeltaVLe : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem upper_length_reduction : upperLengthBoundStatement := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hIndexJ hδ hdist hb hX hY
  show (k : ℝ) * A.constrainedValue q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.centerByFirstMoment + k))
  have hX' : -A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X := hX
  have hY' : A.localFiltrationValue q Λ x ≤ Y := hY
  have hLogMulDistLe : Real.log q * dist p Λ ≤ J * (norm2 x.centerByFirstMoment + δ) := hdist
  have hb' : Real.log q * (A.bracket2 q).b x Λ + J * norm2 x.centerByFirstMoment ^ 2 - δ * J * norm2 x.centerByFirstMoment ≤
      Real.log q * (A.bracket2 q).b x p := by
    rw [← inner_self]; exact hb
  have hI : A.isFiniteBasic ((k : ℝ≥0) • Filtration2.indicator2 T) := (LocalExpansionData.isFiniteBasic.indicator2 hT).smul _
  have hIR : LocalModels.IsIntegerStep ((k : ℝ≥0) • Filtration2.indicator2 T) R :=
    ((GrowthScaleModels.BoxAdditivity.isIntegerStep_indicator T).smul k).mono (by simpa using hk)
  have hind : A.localFiltrationValue q p ((k : ℝ≥0) • Filtration2.indicator2 T) = -((k : ℝ) * A.constrainedValue q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have hShiftedValueLe : A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤
      A.localFiltrationValue q p x + A.localFiltrationValue q p ((k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • Filtration2.indicator2 T) R hp hR hx hI hxR hIR
  have hlip : |A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) - A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T)| ≤
      Real.log q * (norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).centerByFirstMoment * dist p Λ) :=
    (hB.distBound2 q p Λ hp hΛ).2.1 _
  have hLipLower := (abs_le.1 hlip).1
  have hxp : A.localFiltrationValue q p x = A.localFiltrationValue q Λ x + Real.log q * ((A.bracket2 q).b x Λ - (A.bracket2 q).b x p) := by
    unfold LocalExpansionData.localFiltrationValue; ring
  have e1 : norm2 (Filtration2.indicator2 T).centerByFirstMoment ≤ 1 := by
    have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
    have bounded2 := (GrowthScaleModels.BoxAdditivity.isIntegerStep_indicator (M := A.M) T).bounded2.norm_le_of_boundedBy
        (Nat.cast_nonneg _) hm.le
    exact (Filtration2.norm_centerByFirstMoment_le hm _).trans (by simpa using bounded2)
  have hV : (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).centerByFirstMoment = x.centerByFirstMoment ⊞₂ (k : ℝ≥0) • (Filtration2.indicator2 T).centerByFirstMoment := by
    rw [← centered_sum_eq_sum_centered, Filtration2.centerByFirstMoment_smul]
  have hNormSq17 : norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).centerByFirstMoment ^ 2 =
      norm2 x.centerByFirstMoment ^ 2 + (k : ℝ) ^ 2 * norm2 (Filtration2.indicator2 T).centerByFirstMoment ^ 2 + 2 *
              ((k : ℝ) * pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment) := by
    rw [hV, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm x.centerByFirstMoment, NNReal.coe_natCast, mul_pow]
  have hcs : pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment ≤ norm2 x.centerByFirstMoment * norm2 (Filtration2.indicator2 T).centerByFirstMoment :=
    (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans_eq (mul_comm _ _))
  set a := norm2 x.centerByFirstMoment
  set v := norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).centerByFirstMoment
  set e := norm2 (Filtration2.indicator2 T).centerByFirstMoment
  set s := pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment
  have a0 : 0 ≤ a := normOf_nonneg _
  have v0 : 0 ≤ v := normOf_nonneg _
  have e0 : 0 ≤ e := normOf_nonneg _
  have hK6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_cross_term_bound a0 v0 e0 e1 hK6 hδ hNormSq17 (by rw [mul_comm]; exact hcs)
  have hScaledKey := mul_le_mul_of_nonneg_left key hIndexJ
  have hScaledDistLe := mul_le_mul_of_nonneg_left hLogMulDistLe v0
  have hValueLe : A.localFiltrationValue q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hNegShiftedValueLe : -A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X + v * (J * (a + δ)) := by linarith
  have hScaledTermLeDifference : (k : ℝ) * A.constrainedValue q p T ≤
      A.localFiltrationValue q p x - A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private theorem modular_action_indicator {A : LocalExpansionData} (g : finiteRenamingGroup) (T : A.M.Sub Unit) :
    A.toEquivariantModel.actOn g (Filtration2.indicator2 T) = Filtration2.indicator2 (A.actOnSub g T) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [A.toEquivariantModel.actOn_step]
  simp only [Filtration2.step_indicator]
  split_ifs <;> simp [LocalExpansionData.actOnSub]

private theorem modular_action_centered {A : LocalExpansionData} (g : finiteRenamingGroup) (y : A.M.F) :
    A.toEquivariantModel.actOn g y.centerByFirstMoment = (A.toEquivariantModel.actOn g y).centerByFirstMoment := by
  show A.toEquivariantModel.actOn g (y.translate2 (-y.firstMoment)) =
    (A.toEquivariantModel.actOn g y).translate2 (-(A.toEquivariantModel.actOn g y).firstMoment)
  rw [A.toEquivariantModel.actOn_shift, A.toEquivariantModel.firstMoment_actOn]

private theorem act_on_sub_inv_cancel {A : LocalExpansionData} (g : finiteRenamingGroup) (S : A.M.Sub Unit) : A.actOnSub g (A.actOnSub g⁻¹ S) = S := by
  simp only [LocalExpansionData.actOnSub]
  rw [← A.act2.mul g g⁻¹ Unit S, mul_inv_cancel, A.act2.one]

theorem local_liouville_inequality_holds : localLiouvilleStatement := by
  intro A C J c param eL eg q Λ p g x x' S K hSpec hS hK hp hIndexJ hc hx' hU hL hg
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have hActInvCancel : A.actOnSub g (A.actOnSub g⁻¹ S) = S := act_on_sub_inv_cancel g S
  have hSInvAct : A.Generated (A.actOnSub g⁻¹ S) := hS.act2 g⁻¹
  have hSKProp := (hSpec.pairingNonneg q p S K hS hK).2
  have hUSup := hU (S ⊔ K) (Or.inl rfl)
  have hUInf := hU (S ⊓ K) (Or.inr rfl)
  have hLK := hL K
  have hLInvActS := hL (A.actOnSub g⁻¹ S)
  have hInvP := (hSpec.inv q g p).1 _ hSInvAct
  have hInvLambda := (hSpec.inv q g Λ).1 _ hSInvAct
  rw [hActInvCancel] at hInvP hInvLambda
  have hgp : (A.bracket2 q).relativeVolume (g • p) = 0 := by rw [(A.height_smul_origin_fixed q g p).1]; exact hp
  have t2 := (hSpec.distBound2 q (g • p) p hgp hp).1 S
  have hLeOfAbs := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, pairing2 (Filtration2.indicator2 T).centerByFirstMoment x.centerByFirstMoment = pairing2 (Filtration2.indicator2 T) x - val T * x.firstMoment :=
      fun T => by
    rw [Filtration2.inner_centerByFirstMoment hm, Filtration2.firstMoment_indicator]
  have hActEvalEq : pairing2 (Filtration2.indicator2 (A.actOnSub g⁻¹ S)).centerByFirstMoment x.centerByFirstMoment = pairing2 (Filtration2.indicator2 S) (g • x) - val S * x.firstMoment := by
    rw [← A.toEquivariantModel.inner_actOn g, modular_action_centered, modular_action_centered, modular_action_indicator, hActInvCancel, Filtration2.inner_centerByFirstMoment hm,
        Filtration2.firstMoment_indicator,
      A.toEquivariantModel.firstMoment_actOn]
    rfl
  have hMonoSup := Filtration2.gram_diff_le_of_inf_step_le (le_sup_right : K ≤ S ⊔ K) hc
  have hMonoInf := Filtration2.le_gram_diff_of_le_step (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x' x
  have hInfInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 (S ⊓ K)) x x'
  have hActionInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x (g • x)
  have hIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_indicator_le_one hm S
  have hInfIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_indicator_le_one hm (S ⊓ K)
  have d1 : norm2 (Filtration2.indicator2 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have d2 : norm2 (Filtration2.indicator2 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg hInfIndicatorNormLeOne
  have d3 : norm2 (Filtration2.indicator2 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have hValMomentSumEq : val (S ⊔ K) * x.firstMoment + val (S ⊓ K) * x.firstMoment = val S * x.firstMoment + val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, ValuedLattice.val_sup_add_val_inf2]
  have hrel := ValuedLattice.rel_eq_val_sup_sub S K
  have hB : pairing2 (Filtration2.indicator2 (S ⊔ K)).centerByFirstMoment x.centerByFirstMoment + pairing2 (Filtration2.indicator2 (S ⊓ K)).centerByFirstMoment x.centerByFirstMoment - pairing2
      (Filtration2.indicator2 K).centerByFirstMoment x.centerByFirstMoment -
      pairing2 (Filtration2.indicator2 (A.actOnSub g⁻¹ S)).centerByFirstMoment x.centerByFirstMoment ≤
               c * ValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hActEvalEq, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hIndexJ
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable JointLawApproximation HasEntropyCost)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem isGeodesicProfile_of_hasEntropyCost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem threshold_le_combined_weight {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.hXAux ≤ z α) (l : σ × K.C) : K.hXAux ≤ K.shiftedHeight z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ freeCoordinateCost K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.xs2.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem bounded_product_expansion_exists : BoundedProductExpansionReduction := by
  intro initialInput hStepStage hBaseStage replicate A n ι _ _ K dep τ hDerivAux hKey
  obtain ⟨hEmbedBound, -, -, -, -, -, -, hDisjointBoxes, hBoxCombine, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have hInitial := initialInput K dep τ hDerivAux.num hKey
  obtain ⟨firstBox, I₁, -, hFirstBox⟩ := hDisjointBoxes (∅ : Finset CoordSlot) (K.shiftedHeight (budget K dep ∘ Sum.inl))
  obtain ⟨secondBox, I₂, hdisj, hSecondBox⟩ := hDisjointBoxes I₁ (K.shiftedHeight (budget K dep ∘ Sum.inr))
  have hCombined := hBoxCombine firstBox (K.shiftedHeight (budget K dep ∘ Sum.inl)) 0 0 secondBox (fun _ _ => 0)
    (K.shiftedHeight (budget K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ hSecondBox hdisj (by intro b x y h; rfl) hFirstBox.1
    (isGeodesicProfile_of_hasEntropyCost hFirstBox) (fun _ => le_rfl) (by simp [AuxiliaryTheory.PrimeCoordinates.prob])
  set Z : LayeredIndex K dep × K.C → IntegerObservable := Sum.elim firstBox secondBox ∘ Equiv.sumProdDistrib _ _ _ with hDataZ
  have hVanish88 : JointLawApproximation Z (K.shiftedHeight (budget K dep)) 0 := by
    have := hEmbedBound _ _ _ hCombined (Equiv.sumProdDistrib (ChainLayerIndex K dep) (IsPlaneNorm dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hDataZ]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hGeodesicLeft : JointLawApproximation (Z ∘ Prod.map Sum.inl id) (K.shiftedHeight (budget K dep ∘ Sum.inl)) 0 :=
    hEmbedBound _ _ _ hVanish88 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hGeodesicTau : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.shiftedHeight (budget K dep ∘ base_proof K dep τ)) 0 :=
    hEmbedBound _ _ _ hVanish88 ⟨Prod.map (base_proof K dep τ) id, hInitial.injective8.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hStepStage K hDerivAux (Z ∘ Prod.map Sum.inl id) (budget K dep ∘ Sum.inl) (activeLayerWeight K dep τ)
    hGeodesicLeft (fun x => (hInitial.size (.inl x)).1) hInitial.card.2.1 hInitial.sum.1
  obtain ⟨yp, hYpSpec, hyp, -⟩ := hStepStage K hDerivAux Z (budget K dep) (action2 K dep τ) hVanish88
    (fun x => (hInitial.size x).1) hInitial.card.1 hInitial.sum.2.1
  have hIntAtom : ∀ α : IsPlaneNorm dep, K.Size2 (IndexIntegrality.int α) ((budget K dep ∘ base_proof K dep τ) α) := fun α => by
    rw [← hInitial.kind.2 α]
    exact (hInitial.size _).1
  choose Θ hΘ using fun ω => hStepStage K hDerivAux (Z ∘ Prod.map (base_proof K dep τ) id) (budget K dep ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) hGeodesicTau hIntAtom hInitial.card.2.2 (hInitial.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → initialWeight2 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hZBound : K.WittRepresentable Z (K.indexedBlockRow _) (initialWeight2 K dep τ) y₀ (K.invLogPow 60) 100 1 :=
    hBaseStage K hDerivAux.num Sum.inl Z _ _ _ _ _ _ hVanish88.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (LayeredIndex K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hInitial.card.1
  obtain ⟨U, h, hU⟩ := replicate K hDerivAux.num Z (K.shiftedHeight (budget K dep)) (K.indexedBlockRow _) (initialWeight2 K dep τ) y₀ hVanish88
    (threshold_le_combined_weight hDerivAux.num fun x => (hInitial.size x).2) hcard hZBound
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    hDisjoint7 := hdisj
    dependsLeft := fun x c => hFirstBox.1 (x, c)
    dependsRight := fun x c => hSecondBox.1 (x, c)
    hCoordFamily := hVanish88
    hFrameFixed2 := hGeodesicTau
    hInitial2 := hy₀
    hBaseWitness := hZBound
    hYp := ⟨hYpSpec, hyp⟩
    hNetwork2 := fun ω => (hΘ ω).2.1
    hNetworkFamily := fun ω => hBaseStage K hDerivAux.num (base_proof K dep τ) Z _ _ _ _ _ _ hVanish88.1 hInitial.injective8
      hInitial.kind.2 (hInitial.weightSpec3 ω).1 (hInitial.weightSpec3 ω).2 (hΘ ω).2.1
    replicate2 := hU }⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
