/- Reading edition
Splits empty and nonempty monomial coordinates, verifies the restricted frame and
reindexing properties, and iterates disjoint copies while preserving the fixed support.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.P.ProductBoxApproximationTransport

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace DisjointCopySystem

structure admissibleDefect (A : LocalExpansionData) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  fintypeR : Fintype R
  decEq3 : DecidableEq R
  Z : V → IntegerObservable
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.CoordPolynomial
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset CoordSlot

attribute [local instance] admissibleDefect.fintypeV admissibleDefect.decEqV admissibleDefect.fintypeR admissibleDefect.decEq3

variable {A : LocalExpansionData} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def IsDisjointCopy (K : ValueContext A n) (Z₀ : 𝒮 → IntegerObservable) (z₀ : 𝒮 → ℝ) (I₀ : Finset CoordSlot) (s : admissibleDefect A n 𝒮)
    (p : finiteRenamingGroup × (s.V → IntegerObservable) × Finset CoordSlot) : Prop :=
  CancelsOnSteps I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set CoordSlot)) ∧
    (∀ P, IsFrameAtPrime P fun α => splitDoubledWeights s.w α ∘ Sum.inr) ∧
    JointLawApproximation (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.WittRepresentable (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (splitDoubledWeights s.w) (sumWeightVector s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    hRelation3 K.S (sumWeightVector s.a s.a) 0 = √2 * hRelation3 K.S s.a 0

open Classical in
def representativeOrZero (K : ValueContext A n) (Z₀ : 𝒮 → IntegerObservable) (z₀ : 𝒮 → ℝ) (I₀ : Finset CoordSlot) (s : admissibleDefect A n 𝒮) :
    finiteRenamingGroup × (s.V → IntegerObservable) × Finset CoordSlot :=
  if h : ∃ p, IsDisjointCopy K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem representative_or_zero_spec {K : ValueContext A n} {Z₀ : 𝒮 → IntegerObservable} {z₀ : 𝒮 → ℝ} {I₀ : Finset CoordSlot}
    {s : admissibleDefect A n 𝒮} (h : ∃ p, IsDisjointCopy K Z₀ z₀ I₀ s p) :
    IsDisjointCopy K Z₀ z₀ I₀ s (representativeOrZero K Z₀ z₀ I₀ s) := by
  unfold representativeOrZero
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem cancels_on_steps_one (I₀ : Finset CoordSlot) : CancelsOnSteps I₀ 1 := by
  unfold CancelsOnSteps
  exact PrimeCoordinates.rename_eq_self_iff.mpr (one_mem _)

theorem chosen_renaming_cancels_on_base (K : ValueContext A n) (Z₀ : 𝒮 → IntegerObservable) (z₀ : 𝒮 → ℝ) (I₀ : Finset CoordSlot)
    (s : admissibleDefect A n 𝒮) : CancelsOnSteps I₀ (representativeOrZero K Z₀ z₀ I₀ s).1 := by
  unfold representativeOrZero
  split
  · next h => exact h.choose_spec.1
  · exact cancels_on_steps_one I₀

def next (K : ValueContext A n) (Z₀ : 𝒮 → IntegerObservable) (z₀ : 𝒮 → ℝ) (I₀ : Finset CoordSlot) (s : admissibleDefect A n 𝒮) :
    admissibleDefect A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeR := inferInstance
  decEq3 := inferInstance
  Z := Sum.elim s.Z (representativeOrZero K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := splitDoubledWeights s.w
  a := sumWeightVector s.a s.a
  y := s.y ⊞₂ (representativeOrZero K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (representativeOrZero K Z₀ z₀ I₀ s).2.2

def scaledGermValuation (K : ValueContext A n) (Z₀ : 𝒮 → IntegerObservable) (z₀ : 𝒮 → ℝ) (I₀ : Finset CoordSlot) (s₀ : admissibleDefect A n 𝒮) :
    ℕ → admissibleDefect A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (scaledGermValuation K Z₀ z₀ I₀ s₀ l)

structure IterationInvariant (K : ValueContext A n) (Z₀ : 𝒮 → IntegerObservable) (z₀ : 𝒮 → ℝ) (I₀ : Finset CoordSlot) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : admissibleDefect A n 𝒮) : Prop where
  hCoordFamily : JointLawApproximation (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.hXAux ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  hDisjoint7 : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set CoordSlot)
  frame : ∀ P, IsFrameAtPrime P fun α => s.w α ∘ Sum.inr
  rep : K.WittRepresentable (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.invLogPow 60 + 1)
  left_independent_input_proof : s.c + 1 = 2 ^ (l + 1)
  gram : hRelation3 K.S s.a 0 = √2 ^ l * g

theorem two_pow_succ_le_four_mul_pow {K : ValueContext A n} (hK : K.Admissible6) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem iteration_invariant_next {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {Z₀ : 𝒮 → IntegerObservable} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset CoordSlot} (hSumNonneg21 : ∀ s, DependsOn (Z₀ s) (I₀ : Set CoordSlot)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : admissibleDefect A n 𝒮} (hl : l < K.j₀) (I : IterationInvariant K Z₀ z₀ I₀ N g l s) :
    IterationInvariant K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_succ_le_four_mul_pow hK hl
    have h₂ := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.left_independent_input_proof]
  obtain ⟨g', Z', I', hk, hdisj, hCoordinateDependence, hframe, hFrame36, hrep, hFrameRep⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.hCoordFamily I.hDisjoint7 hSumNonneg21 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    representative_or_zero_spec ⟨(g', Z', I'), hk, hdisj, hCoordinateDependence, hframe, hFrame36, hrep, hFrameRep⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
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
  · change hRelation3 K.S (sumWeightVector s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [g₁, I.gram, pow_succ]
    ring

theorem iteration_invariant_of_le {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {Z₀ : 𝒮 → IntegerObservable} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset CoordSlot} (hSumNonneg21 : ∀ s, DependsOn (Z₀ s) (I₀ : Set CoordSlot)) {N : ℕ} {g : ℝ}
    {s₀ : admissibleDefect A n 𝒮} (h₀ : IterationInvariant K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, IterationInvariant K Z₀ z₀ I₀ N g l (scaledGermValuation K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => iteration_invariant_next hK hD hSumNonneg21 hl (iteration_invariant_of_le hK hD hSumNonneg21 h₀ l (Nat.le_of_succ_le hl))

theorem target_and_centered_norm_bounds {K : ValueContext A n} (hK : K.Admissible6) (hM : UniversalFiltrationBounds) (hB : ProfileRenaming) (hR : representationMetricEstimates)
    {Z₀ : 𝒮 → IntegerObservable} {z₀ : 𝒮 → ℝ} {I₀ : Finset CoordSlot} (hz₀ : ∀ s, K.hXAux ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : admissibleDefect A n 𝒮} (hl : l ≤ K.j₀) (I : IterationInvariant K Z₀ z₀ I₀ N g l s) :
    K.HasScaledBounds (K.Q ^ 43) s.y ∧ norm2 s.y.centerByFirstMoment ≤ √2 ^ l * g + 2 ^ l * (2 * K.invLogPow 60) := by
  have h₄ := two_pow_succ_le_four_mul_pow hK hl
  have hMomentLow := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 43) (by norm_num)
  have hMomentMid := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 59) (by norm_num)
  have hMomentHigh := hK.hundred_mul_pow_le_pow_nat (i := 57) (j := 60) (by norm_num)
  have hIProp := I.left_independent_input_proof
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have hCardVLe : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have hCardLeScaled : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.hXAux ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have hBoundApply := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.hCoordFamily hsize hcard
    (by norm_num)).1
  have hRelApply := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hBoundApply I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have hKBound := hK.one_le_invLogPow (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left hKBound h2
  have hErr := I.err
  rw [I.gram] at hRelApply
  linarith [(abs_sub_le_iff.1 hRelApply).1]

section Split
variable {K : ValueContext A n} {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ]

def split (K : ValueContext A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem card_coordinate_subtype_le (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem empty_coordinate_frame (P : A.pairConsistencyIndicator) :
    IsFrameAtPrime P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.indexedBlockRow σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.indexedBlockRow σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [ValueContext.indexedBlockRow, ValueContext.row]
    split_ifs <;> simp_all [K.monEmpty]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem adapted_reindex_equiv {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → IntegerObservable) :
    IsAdapted (renameFamily2 1 Z) (map_mem2 (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, renameFamily2 1 Z x ω ≠ map_mem2 (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [renameFamily2, map_mem2, PrimeCoordinates.rename_eq_self_iff.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [IsAdapted, Nat.cast_zero, zero_mul]
  exact (PrimeCoordinates.Locality.prob_eq_zero h).le

theorem coordinate_rows_intertwine_reindex {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    IsRowFormPullback (fun v => v ∘ e.symm) (K.indexedBlockRow σ) (fun α => K.indexedBlockRow σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [tripleForm]
  rw [← Equiv.sum_comp e]
  simp

end Split

end DisjointCopySystem

open DisjointCopySystem in
theorem disjoint_copy_system_of_inputs : DisjointSupportSwaps := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y hFrame36 hcard hdisj hDepthBound3 hCoordinateDependence hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → IntegerObservable := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.flipFirstBlock z s.1
  let s₀ : admissibleDefect A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.flipFirstBlock z x.1, fun α => K.indexedBlockRow σ α ∘ e, a, y, K.invLogPow 60, 1, I⟩
  have hElimZEq : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have hElimSmallZEq : Sum.elim z₀ s₀.z = K.flipFirstBlock z ∘ e := by
    funext x
    cases x <;> rfl
  have hCardMulLe : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have hSumNonneg21 : ∀ s, DependsOn (Z₀ s) (I₀ : Set CoordSlot) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact hDepthBound3 α c hc
  have hStageZero : JointLawApproximation (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [hElimZEq, hElimSmallZEq]
    exact ArithmeticCore.E.CoordIndex.box_approx_restrict Z (K.flipFirstBlock z) 0 hFrame36 e.toEmbedding
  have hStepHolds : K.WittRepresentable (Sum.elim Z₀ s₀.Z) s₀.w a y (K.invLogPow 60) 100 1 := by
    rw [hElimZEq]
    have h := (hRK K hK Z (K.indexedBlockRow σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.indexedBlockRow σ α ∘ e) 1 a y (K.invLogPow 60) 100 0 1 hFrame36.1 (adapted_reindex_equiv e Z) (coordinate_rows_intertwine_reindex e)
      (by simpa using hrep)
    simpa using h
  have h₀ : IterationInvariant K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (hRelation3 K.S a 0) 0 s₀ :=
    { hCoordFamily := hStageZero
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (card_coordinate_subtype_le (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans hCardMulLe
      hDisjoint7 := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact hCoordinateDependence α
      frame := empty_coordinate_frame
      rep := hStepHolds
      err := by simp [s₀]
      left_independent_input_proof := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (scaledGermValuation K Z₀ z₀ I₀ s₀ l).y, fun l => (representativeOrZero K Z₀ z₀ I₀ (scaledGermValuation K Z₀ z₀ I₀ s₀ l)).1,
    fun l => chosen_renaming_cancels_on_base K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact target_and_centered_norm_bounds hK hM hB hR (fun _ => le_max_left _ _)
    ((card_coordinate_subtype_le (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans hCardMulLe) le_rfl hl
    (iteration_invariant_of_le hK hD hSumNonneg21 h₀ l hl)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
