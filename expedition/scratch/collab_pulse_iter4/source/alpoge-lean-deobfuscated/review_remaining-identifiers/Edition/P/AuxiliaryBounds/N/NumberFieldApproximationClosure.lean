/- Reading edition
Proves that number field approximation properties persist under truncation by minimum,
subtraction of thresholds, modulus reduction, capped sums, addition, scaling and finite
sums, with controlled growth of bound and error parameters.
-/

module
public import P.AuxiliaryBounds.H.HasSplitAtThreshold
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.F.FieldApproximantCombination
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem nondegenerate_comp_equiv2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (hE : Uniform2 E) (e : Γ ≃ Δ) :
    Uniform2 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem decreasingProfile_min {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (θ : ℝ≥0) :
    IsDecreasingProfile n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem decreasingProfile_sub {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (θ : ℝ≥0) :
    IsDecreasingProfile n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem sizeBounded_sumElim {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : HasUniformProfileBounds ω S n x)
    (hy : HasUniformProfileBounds ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    HasUniformProfileBounds ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, ?_, hx.2.2⟩
  · cases γ with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases γ with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem sizeBounded_min {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasUniformProfileBounds ω S n a) (θ : ℝ≥0) : HasUniformProfileBounds ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => decreasingProfile_min ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem sizeBounded_sub {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasUniformProfileBounds ω S n a) (θ : ℝ≥0) : HasUniformProfileBounds ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => decreasingProfile_sub ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem sizeParams_sumElim {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q') : w.SizeParams ω S n (Sum.elim q q') := fun γ => by
  cases γ with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem has_sumElim_swap {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n fun P => Sum.elim (x P) (y P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.Has2 ω S n (fun P => Sum.elim (x P) (y P)) β (Sum.elim q q') B e) :
    w.Has2 ω S n (fun P => Sum.elim (y P) (x P)) β (Sum.elim q' q) B e := by
  intro X hX
  let swapSumEquiv : ((γ : σ' ⊕ σ) → ResidueVector w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → ResidueVector w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → SampleDomain → ResidueVector w.D (Sum.elim q q' γ) := fun γ o => swapSumEquiv (fun δ => X δ o) γ
  have hY : Uniform2 fun o γ => Y γ o := nondegenerate_comp_equiv2 hX swapSumEquiv
  have h1 := (h Y hY).reindex3 hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P γ; cases γ <;> rfl
  have e2 : (fun γ o => lift2 (w.galoisConjugateBasis β) (X γ o)) =
      (fun γ o => lift2 (w.galoisConjugateBasis β) (Y γ o)) ∘ (Equiv.sumComm σ σ').symm := by
    funext γ; cases γ <;> rfl
  rw [e1, e2]; exact h1

private theorem has_add_aux {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) (hb : HasUniformProfileBounds ω S n b) (hab : HasUniformProfileBounds ω S n (a + b))
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.SizeParams ω S n q) {B B' e e' : ℝ} (hB : B ≤ G)
    (hB' : B' ≤ G) (he : e ≤ 1) (hOneLeE4 : e' ≤ 1) (h : w.Has2 ω S n a β q B e) (h' : w.Has2 ω S n b β q B' e') :
    w.Has2 ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact Setup2.HasWeightedApprox.add hreg (shift_chain_of_integer_lifts w hS hreg.2.1 ha hq hX) (shift_chain_of_integer_lifts w hS hreg.2.1 hb hq hX)
    (shift_chain_of_integer_lifts w hS hreg.2.1 hab hq hX) hB hB' he hOneLeE4 (h X hX) (h' X hX)

private theorem growthScale_basic_bounds {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hPowLe39 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.1.2.1
  refine ⟨hS, hPowLe39.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem Setup2.Has2.meet2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.SizeParams ω S n q)
    (hPrimeLeQ : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.Has2 ω S n a β q B e) :
    w.Has2 ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hPowLe39, hS', hSBound8⟩ := growthScale_basic_bounds hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have := ω.weightSum3
    simp [hNonzero] at this
  have hSTwentyPos : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have hQPrimeLower : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have hQBoundAtPrime := hPrimeLeQ α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have hOneLePPow : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have hOneLeSTwenty : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have hSFortySplit : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have hDivQFloorLower : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ hSTwentyPos]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have hQPrimePos : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := hQPrimeLower α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := hQPrimePos α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hScaledLe14 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ hSTwentyPos).mp this
  have hq' : w.SizeParams ω S n q' := fun α => by
    refine ⟨?_, hQPrimeLower α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := hScaledLe14 α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (hQPrimePos α).le (one_le_pow₀ hS1)
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hQPrimePos α) hle) hd).trans (hq α).1
  have hSplit15 := Setup2.Has2.split hreg ha hσ hq hq' hScaledLe14 hθ (by linarith) (by linarith) h
  have hst := sizeBounded_sumElim (sizeBounded_min ha θ) (sizeBounded_sub ha θ) (by linarith)
  have hd := Setup2.Has2.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (sizeParams_sumElim hq hq') (by linarith) (by linarith) hSplit15
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem Setup2.Has2.cut2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q') (hScaledLe14 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.Has2 ω S n a β q B e) :
    w.Has2 ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hPowLe39, hS', hSBound8⟩ := growthScale_basic_bounds hreg
  have hSplit15 := Setup2.Has2.split hreg ha hσ hq hq' hScaledLe14 hθ (by linarith) (by linarith) h
  have hThetaAux := has_sumElim_swap (sizeBounded_sumElim (sizeBounded_min ha θ) (sizeBounded_sub ha θ) (by linarith)) hSplit15
  have hst := sizeBounded_sumElim (sizeBounded_sub ha θ) (sizeBounded_min ha θ) (by linarith)
  have hd := Setup2.Has2.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (sizeParams_sumElim hq' hq) (by linarith) (by linarith) hThetaAux
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem Setup2.Has2.shrink_sizes {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q') (hScaledLe14 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.Has2 ω S n a β q B e) : w.Has2 ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := Setup2.Has2.cut2 hreg ha hσ hq hq' hScaledLe14 (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1.1]) hB he h
  simpa only [tsub_zero] using hc

theorem Setup2.Has2.join2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hb : HasUniformProfileBounds ω S n b) (hab : HasUniformProfileBounds ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.SizeParams ω S n q) (hPrimeLeQ : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (hSumLeG2 : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (hOneLeE4 : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.Has2 ω S n a β q B e) (h' : w.Has2 ω S n b β q B' e') :
    w.Has2 ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) β q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, hPowLe39, hS', hSBound8⟩ := growthScale_basic_bounds hreg
  have hs := has_add_aux hreg ha hb hab hq hB hB' he hOneLeE4 h h'
  have hm := Setup2.Has2.meet2 hreg hab hσ hq hPrimeLeQ (θ := 1) (by rw [NNReal.coe_one]; exact hS1) hSumLeG2 hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem Setup2.Has2.add {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hb : HasUniformProfileBounds ω S n b) (hab : HasUniformProfileBounds ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.SizeParams ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (hOneLeE4 : e' ≤ 1)
    (h : w.Has2 ω S n a β q B e) (h' : w.Has2 ω S n b β q B' e') :
    w.Has2 ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact has_add_aux hreg ha hb hab hq hB hB' he hOneLeE4 h h'

theorem Setup2.Has2.smul {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : HasUniformProfileBounds ω S n (c • a)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.SizeParams ω S n q) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.Has2 ω S n a β q B e) :
    w.Has2 ω S n (c • a) β q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact Setup2.HasWeightedApprox.smul hreg (shift_chain_of_integer_lifts w hS hreg.2.1 ha hq hX) hc (shift_chain_of_integer_lifts w hS hreg.2.1 hca hq hX) hB he hce
    (h X hX)

theorem Setup2.Has2.sum2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, HasUniformProfileBounds ω S n (a i)) (hsum : HasUniformProfileBounds ω S n (∑ i ∈ s, a i)) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.SizeParams ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.Has2 ω S n (a i) β q (B i) (e i)) :
    w.Has2 ω S n (∑ i ∈ s, a i) β q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact Setup2.HasWeightedApprox.sum2 hreg s hs (fun i hi => shift_chain_of_integer_lifts w hS hreg.2.1 (ha i hi) hq hX)
    (shift_chain_of_integer_lifts w hS hreg.2.1 hsum hq hX) hB hBs he (fun i hi => h i hi X hX)

end ZeroEstimates.Field.Quantitative2
