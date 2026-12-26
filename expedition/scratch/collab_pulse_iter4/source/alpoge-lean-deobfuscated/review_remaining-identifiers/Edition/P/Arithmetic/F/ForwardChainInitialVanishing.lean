/- Reading edition
Establishes initial forward chain vanishing by constructing denominator-cleared
representatives for products of relation elements and filtered elements, alongside the
transformed product estimates.
-/

import P.Arithmetic.F.ForwardChainWittGraphTransfer
import P.Arithmetic.C.ClearedWittInverseWeightBound
import P.Arithmetic.W.WittDenominatorClearingAndFiltration

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Tagging
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_lift_X_mem_weight_at_most7 {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeFieldClosure p) (X l) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using frobenius_lift_weight_bound (p := p) (K := PrimeFieldClosure p) m
      (X l : MvPolynomial ι (PrimeFieldClosure p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem den_frobenius_power_weight_bound {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (ResidueClosureWittVectors p))
    (hN : den.totalDegree ≤ N) :
    (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p (fun _ : α => n) (PrimeFieldClosure p)) den).coeff 0 ^ p ^ (n - 1) ∈
      weightAtMost p (fun _ : α => n) (PrimeFieldClosure p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := frobeniusCoeff_eval_eq_frobeniusLift (p := p) (K := PrimeFieldClosure p) m (id : α → α) den
  rw [rename_id, iteratedFrobeniusCoeff_apply] at h
  rw [Nat.add_sub_cancel, evalWittPolynomial, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16
      (frobenius_lift_weight_bound (p := p) (K := PrimeFieldClosure p) m
    (map (iteratedFrobeniusCoeff (PrimeFieldClosure p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (total_degree_map_le8 _ den).trans hN

theorem mem_weight_at_most_of_unit_weight {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : WittCoordinatePolynomial (PrimeFieldClosure p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c) : A ∈ weightAtMost p _ (PrimeFieldClosure p) ω (t₀ * c) := by
  refine mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h a ha) h₀)
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end Tagging

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

open ArithmeticCore.UniformSelection.IntegralCoefficientBound (mem_mul_weightAtMost_mono mem_mul_weightAtMost_of_mem3 one_mem_weightAtMost6)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2 (mem_weight_at_most_of_le16 prod_mem_weight_at_most_card_mul2)

private theorem eval_prod_mem_filtration {w : ℝ} : ∀ {L : ℕ} (x : Fin L → WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)),
    (∀ i, D.graphEval2 (x i) ∈ D.localizedEvalSpace w) → D.graphEval2 (∏ i, x i) ∈ D.localizedEvalSpace (L * w)
  | 0, _, _ => by simpa using D.one_mem_filtration_zero2
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.shift_span_mono (le_of_eq (by push_cast; ring))
        (D.filtration_mul_le_add _ _ (Submodule.mul_mem_mul (hx 0)
      (eval_prod_mem_filtration (fun i => x i.succ) fun i => hx i.succ)))

private theorem mul_mem_submodule_filtration {M : Submodule (PrimeFieldClosure p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.localizedEvalSpace a)
    (hy : y ∈ D.localizedEvalSpace b) : x * y ∈ M * D.localizedEvalSpace (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.filtration_mul_le_add a b) : _ ≤ _) h

private theorem mul_mem_succ_power_filtration {M : Submodule (PrimeFieldClosure p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.localizedEvalSpace a) (hy : y ∈ M ^ m * D.localizedEvalSpace b) : x * y ∈ M ^ (m + 1) * D.localizedEvalSpace (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.filtration_mul_le_add a b) : _ ≤ _) h

private theorem pow_le_filtration_of_le {M : Submodule (PrimeFieldClosure p) D.Field} {c : ℝ} (h : M ≤ D.localizedEvalSpace c) :
    ∀ m : ℕ, M ^ m ≤ D.localizedEvalSpace (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.one_mem_filtration_zero2
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (pow_le_filtration_of_le h m) h).trans ((D.filtration_mul_le_add _ _).trans
      (D.shift_span_mono (le_of_eq (by push_cast; ring))))

private theorem exists_prod_sub_pow_mul_mem (M : Submodule (PrimeFieldClosure p) D.Field) {k w : ℝ} (u : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β))
    (hu : u ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1) : ∀ (L : ℕ) (r v : Fin L → WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)),
    (∀ i, r i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) → (∀ i, v i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (k + 1)) →
    (∀ i, D.graphEval2 (u * r i + v i) ∈ D.localizedEvalSpace w) → (∀ i, D.graphEval2 (u * r i) ∈ D.localizedEvalSpace w) →
    (∀ i, D.graphEval2 (v i) ∈ M * D.localizedEvalSpace w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (L * (k + 1) - e),
      D.graphEval2 (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.localizedEvalSpace (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, one_mem_weightAtMost6 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr hv hx hMemWeight3 hUnitMem e m h
    have hx' : ∀ i, u * r i + v i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (k + 1) := fun i =>
      add_mem (mem_weight_at_most_of_le16 (mul_mem_weightAtMost hu (hr i)) (by linarith)) (hv i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := prod_mem_weight_at_most_card_mul2 (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.eval_prod_mem_filtration _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => hv _)
      (fun i => hx _) (fun i => hMemWeight3 _) (fun i => hUnitMem _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => hv _)
      (fun i => hx _) (fun i => hMemWeight3 _) (fun i => hUnitMem _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact mem_weight_at_most_of_le16 (mul_mem_weightAtMost (hr 0) hW₁) (by push_cast; linarith)
    · exact mem_weight_at_most_of_le16 (mul_mem_weightAtMost (hv 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.graphEval2 _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.shift_span_mono (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mul_mem_submodule_filtration h₁ (hMemWeight3 0))
    · rw [map_mul D.graphEval2 (v 0)]
      exact (mul_le_mul' le_rfl (D.shift_span_mono (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mul_mem_succ_power_filtration (hUnitMem 0) h₂)

private theorem parameter_bounds3 {n N T c auxiliaryBound : ℕ} (hT : 1 ≤ T) (hB0 : auxiliaryBound ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * auxiliaryBound * N ≤ (n * N + 1) * T ∧
      n * T - n * auxiliaryBound + (n * auxiliaryBound + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * auxiliaryBound) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have hTLeX : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have hsLeX : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * auxiliaryBound ≤ n * T := Nat.mul_le_mul_left _ hB0
  have hnTLeNX : n * T ≤ n * X := Nat.mul_le_mul_left _ hTLeX
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * auxiliaryBound * N ≤ X := by
    calc n * auxiliaryBound * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have hXLeSX : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have hProdLeX : (n * T - n * auxiliaryBound) * N ≤ X := by
    calc (n * T - n * auxiliaryBound) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem lift_transform_mem_null_succ (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field)
    (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a < D.len) (hPrevBound : D.CoverStage 𝒞 a) {d : ℕ} (hd : d ≤ D.globalWeightBound)
    {A : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)}
    (hA : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 d)
    (hy : D.graphEval2 A ∈ (𝒞 a ⊔ D.differenceChartEquations) ^ ((D.H + 2) ^ a) * D.localizedEvalSpace (D.spanLevel a)) :
    D.liftGraphVars (D.T A) ∈ D.scaledGermValuation (3 * a + 1) := by
  have hn := D.nPos
  have hReindex10 := D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨auxiliaryBound, hB0⟩ : ∃ auxiliaryBound, auxiliaryBound = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.spanLevel a := ⟨_, rfl⟩
  have hConstLeGlobal : auxiliaryBound ≤ D.globalWeightBound := by rw [hB0]; have := D.stage_bound_add_power_cost_le_global ha.le; omega
  have htop : 1 ≤ D.globalWeightBound := by
    have : 0 < D.globalWeightBound := by unfold globalWeightBound baseWeight; positivity
    omega
  have hc := D.transfer_bound_le_c
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, hDegParam, hK1, hK2⟩ := parameter_bounds3 htop hConstLeGlobal hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.globalWeightBound := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN hDegParam hK1 hK2
  have hCLeK : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.cubeLe
  have hGlobalLeB : D.globalWeightBound ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hCLeSpan : 𝒞 a ≤ D.localizedEvalSpace D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have hKLeCast : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hCardLeSucc : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hSupLeSpan : 𝒞 a ⊔ D.differenceChartEquations ≤ D.localizedEvalSpace ((D.N + 1) * D.k : ℕ) :=
    sup_le (hCLeSpan.trans (D.shift_span_mono hKLeCast)) (D.relation_space_le_filtration.trans (D.shift_span_mono hCardLeSucc))
  have hEvalMem : D.graphEval2 A ∈ D.localizedEvalSpace auxiliaryBound := by
    have := (mul_le_mul' (D.pow_le_filtration_of_le hSupLeSpan _) le_rfl : _ ≤ _) hy
    exact D.shift_span_mono (le_of_eq (by rw [hB0]; push_cast; ring)) (D.filtration_mul_le_add _ _ this)
  obtain ⟨clearedNumerator, hQNonneg, hQSpec⟩ := D.exists_bounded_numerator hEvalMem
  have hLower : D.n * auxiliaryBound ≤ D.denominatorExponent3 := Nat.mul_le_mul_left _ hConstLeGlobal
  have hTransfer := D.transfer (b := b) (e := D.n * auxiliaryBound) hb1 (hbc.trans (by nlinarith [hCLeK])) heN
    (mem_weight_at_most_of_le16 hA (by exact_mod_cast hd.trans hGlobalLeB))
    (mem_weight_at_most_of_le16 hQNonneg (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ hConstLeGlobal)) hQSpec.symm
  have hQ := hPrevBound _ hy (clearedNumerator * D.denominatorFrobeniusPower2 ^ (D.denominatorExponent3 - D.n * auxiliaryBound)) (by
    rw [map_mul, hQSpec, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' hLower, pow_add]
    ring)
  have hBaseMem : D.pullLeft D.denominatorFrobeniusPower2 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.N :=
    (D.split_gadget_property_all_levels _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact Tagging.den_frobenius_power_weight_bound hn D.den D.denLe)
  have hE : D.pullLeft D.denominatorFrobeniusPower2 ^ ((D.denominatorExponent3 - D.n * auxiliaryBound) + (D.n * auxiliaryBound + D.n * (2 * b - 1))) *
      D.liftGraphVars (D.T A) ∈ (D.scaledGermValuation (3 * a) ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.pullLeft D.denominatorFrobeniusPower2 ^ ((D.denominatorExponent3 - D.n * auxiliaryBound) + (D.n * auxiliaryBound + D.n * (2 * b - 1))) *
        D.liftGraphVars (D.T A) = (D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * auxiliaryBound + D.n * (2 * b - 1)) * D.liftGraphVars
            (D.T A) -
          D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b)) * D.pullLeft clearedNumerator) * D.pullLeft
              D.denominatorFrobeniusPower2 ^ (D.denominatorExponent3 - D.n * auxiliaryBound) +
        D.pullLeft (clearedNumerator * D.denominatorFrobeniusPower2 ^ (D.denominatorExponent3 - D.n * auxiliaryBound)) * D.pullLeft
            D.denominatorFrobeniusPower2 ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (mem_mul_weightAtMost_mono le_sup_right ?_
      (ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mul_mem_submodule_mul_weight_at_most6 hTransfer (pow_mem_weight_le hBaseMem _)))
      (mem_mul_weightAtMost_mono le_rfl ?_ (ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mul_mem_submodule_mul_weight_at_most6 hQ
          (pow_mem_weight_le hBaseMem _)))
    · rw [denominatorExponent3]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.globalWeightBound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.liftGraphVars (D.T A) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.c := by
    have h1 := D.weightBound8 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine mem_weight_at_most_of_le16 (hReindex10.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have hTMem : D.liftGraphVars (D.T A) ∈ weightAtMost p _ (PrimeFieldClosure p) D.τ D.c := by
    have h0 := Tagging.mem_weight_at_most_of_unit_weight (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.tauBounds _).2) hA
    have h1 := D.weightBound8 (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.tauBounds _) h0
    refine mem_weight_at_most_of_le16 (hReindex10.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1) := by
        have : D.globalWeightBound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.mem_scaledGerm_succ_of_mul_mem (j := 3 * a) (by omega)
      (by rw [denominatorExponent3]; exact hDegParam) le_rfl hBc hTMem hE

theorem lift_transform_prod_mem_null_add_two (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a < D.len)
    (hPrevBound : D.CoverStage 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ weightAtMost p _ (PrimeFieldClosure p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k ∧
      R i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k ∧
      D.graphEval2 (P i - leftVariableFrobeniusPower p (PrimeFieldClosure p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) :
    D.liftGraphVars (D.T (∏ i, P i)) ∈ D.scaledGermValuation (3 * a + 2) := by
  have hn := D.nPos
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have hReindex10 := D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.baseWeight ∧ (D.N + 1) * D.k ≤ D.baseWeight ∧ (D.N + 1) * (D.k + 1) ≤ D.baseWeight := by
    unfold baseWeight
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have hSpanLe : L * D.baseWeight ≤ D.spanLevel a := by
    have h1 := D.stage_bound_succ_add_cost_le ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.baseWeight ≤ D.baseWeight * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have hStageBound := D.stage_bound_add_power_cost_le_global ha.le
  have hLMulLe : L * (D.k + 1) ≤ D.globalWeightBound := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.globalWeightBound + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.transfer_bound_le_c
    have : D.globalWeightBound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have hCLeK : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.cubeLe
  obtain ⟨ub, hubEq⟩ : ∃ ub, ub = leftVariableFrobeniusPower p (PrimeFieldClosure p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← hubEq] at hP
  have hubMem : ub ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 := by
    rw [hubEq, ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.left_variable_eq_lift_X]
    exact Tagging.frobenius_lift_X_mem_weight_at_most7 hn _
  have hTCommPow : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [hubEq, ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.left_variable_frobenius_power_eq_pull, ← map_pow, D.pullCommute]
  have hTubEq : D.liftGraphVars ub = wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (X (D.stageFactor (3 * a + 1))) := by
    have hDecodeShift : D.stageFactor (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [stageFactor, h31, h3a, ↓reduceIte]
    rw [hDecodeShift, hubEq, ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.left_variable_eq_lift_X, liftGraphVars, hReindex10.2.2.2.1, rename_X]
  have hSpanMono : D.localizedEvalSpace D.k ≤ D.localizedEvalSpace D.baseWeight :=
      D.shift_span_mono (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)}, A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c → (D.N + 1) * c ≤
      D.baseWeight →
      D.graphEval2 A ∈ D.localizedEvalSpace D.baseWeight := fun hA hBoundLe =>
    D.shift_span_mono (by exact_mod_cast hBoundLe) (D.graph_eval_mem_filtration hA)
  have hMemWeight3 : ∀ i, ub * R i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    mem_weight_at_most_of_le16 (mul_mem_weightAtMost hubMem (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.exists_prod_sub_pow_mul_mem (𝒞 a ⊔ D.differenceChartEquations) (k := D.k) (w := D.baseWeight) ub hubMem _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (mem_weight_at_most_of_le16 (hP i).2.1 (by linarith))
        (mem_weight_at_most_of_le16 (hMemWeight3 i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (hMemWeight3 i) hw.2.2) (fun i => (mul_le_mul' le_rfl hSpanMono : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have hCastMulLe : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hAMem : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (mem_weight_at_most_of_le16 (prod_mem_weight_at_most_card_mul2 _ fun i => (hP i).2.1)
        (by rw [← hL]; exact hCastMulLe))
      (mem_weight_at_most_of_le16 (mul_mem_weightAtMost (pow_mem_weight_le hubMem e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.lift_transform_mem_null_succ 𝒞 h𝒞 ha hPrevBound hLMulLe hAMem
    ((mul_le_mul' le_rfl (D.shift_span_mono (by rw [← hL]; exact_mod_cast hSpanLe)) : _ ≤ _) hdiff)
  have hMemInter : ∀ x, x ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k' → x ∈ weightAtMost p _ (PrimeFieldClosure p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (X (D.stageFactor (3 * a + 1))) ^ D.to_exp_poly (3 * a + 1)} ⊔
          D.relationSubmodule3 ⊔
        D.scaledGermValuation (3 * a + 1)) * weightAtMost p _ (PrimeFieldClosure p) 1 D.k' → x ∈ D.scaledGermValuation (3 * a + 2) := by
    intro x h1 h2 h3
    unfold scaledGermValuation wittNullSpace
    exact ArithmeticCore.UniformSelection.IntegralCoefficientBound.mem_null_succ5 h1 h2 fun _ => h3
  have hMemGlobal : ∀ {d : ℝ} {F : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)}, F ∈ weightAtMost p _ (PrimeFieldClosure p) 1 d → d ≤ D.globalWeightBound →
      D.liftGraphVars (D.T F) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.weightBound8 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine mem_weight_at_most_of_le16 (hReindex10.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.globalWeightBound + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans hCLeK
    push_cast at this ⊢
    linarith
  refine hMemInter _ (hMemGlobal (prod_mem_weight_at_most_card_mul2 _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.globalWeightBound := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hLMulLe
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.weightBound8 (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.tauBounds _)
      (prod_mem_weight_at_most_card_mul2 _ fun i => (hP i).1)
    refine mem_weight_at_most_of_le16 (hReindex10.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, hTCommPow, map_add, map_mul, map_pow, hTubEq,
      show D.to_exp_poly (3 * a + 1) = e by simp only [to_exp_poly, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (hMemGlobal hW ?_)) (mem_mul_weightAtMost_of_mem3 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.globalWeightBound := by exact_mod_cast hLMulLe
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem exists_cleared_relation_mul {r w : D.Field} (hr : r ∈ D.differenceChartEquations)
    (hw : w ∈ D.localizedEvalSpace D.globalWeightBound) :
    ∃ Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * (r * w) ∧
      D.pullLeft Q ∈ (D.scaledGermValuation 0 ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.globalWeightBound ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.globalWeightBound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound := by
      calc (D.n * D.N + 1) * D.globalWeightBound = 1 * ((D.n * D.N + 1) * D.globalWeightBound) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.globalWeightBound) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.transfer_bound_le_c)
  have hKLeK : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.globalWeightBound := by
      have hw : D.k ≤ D.baseWeight := by
        unfold baseWeight
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold globalWeightBound
      calc D.k ≤ D.baseWeight := hw
        _ ≤ 2 * D.baseWeight := by omega
        _ ≤ 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.globalWeightBound ≤ (D.n * D.N + 1) * D.globalWeightBound := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.cubeLe)))
  obtain ⟨Z, -, hZMem, hZBound⟩ := D.exists_lift_of_mem_differenceChart hr hKLeK
  obtain ⟨O, hO, hOSpec⟩ := D.exists_bounded_numerator hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hZMem, hOSpec, denominatorExponent3]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right hZBound) ?_
  have hMem : D.pullLeft O ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * D.globalWeightBound : ℕ) :=
    ((D.split_gadget_property_all_levels (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 hMem ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem forward_chain_vanishing_zero (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) : D.CoverStage 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.localizedEvalSpace (D.spanLevel 0) ≤ D.localizedEvalSpace D.globalWeightBound :=
    D.shift_span_mono (by
      exact_mod_cast Nat.le_of_add_right_le (D.stage_bound_add_power_cost_le_global (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * y ∧
      D.pullLeft Q' ∈ (D.scaledGermValuation 0 ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.exists_cleared_relation_mul hr (hle hw)) ?_
    rintro x z ⟨xPre, hx, hQx⟩ ⟨zPre, hz, hQz⟩
    exact ⟨xPre + zPre, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end
