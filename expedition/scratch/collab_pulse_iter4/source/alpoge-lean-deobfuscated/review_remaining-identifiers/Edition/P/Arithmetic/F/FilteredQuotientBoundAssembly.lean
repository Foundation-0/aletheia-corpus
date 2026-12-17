/- Reading edition
Combine multiplicativity and monotonicity of the evaluated
weight filtration. Since k ≤ g, the two terms (g+2)⁸k and
the remainder (g+2)¹² fit within the quotient bound (g+2)²⁰.
-/

import P.Arithmetic.W.WittStageChainsAndArithmeticReductions
import P.Arithmetic.W.WeightedWittPeriodEvaluationBounds
import P.Arithmetic.P.PositiveFilteredSpanUnderWittScaling
import P.Arithmetic.P.PeriodEncodingRemainderFiltration
import P.Vojta.W.WeightedSectionsFromQuotientCharts

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget
open ArithmeticCore.V.QuotientClosure (specialize QuotientRepresentation GridBoundary HasTranscendenceBound)
open ArithmeticCore.V.Vojta (Bounded2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
open ArithmeticCore.NumberFields

namespace FilteredQuotientBound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem evaluated_filtration_mul_le (hL : PeriodRepresentation.weightedSpanLawsStatement) (x : η → WittVector p S) (a b : ℝ) :
    PeriodRepresentation.evalSpace p K n x a * PeriodRepresentation.evalSpace p K n x b ≤ PeriodRepresentation.evalSpace p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem submodule_le_mul_filtration (hL : PeriodRepresentation.weightedSpanLawsStatement) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * PeriodRepresentation.evalSpace p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem weightFiltration_mono {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    positiveFilteredSpan p K n k r ≤ positiveFilteredSpan p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans (by exact_mod_cast h))

private theorem pow_eight_sum_le_pow_twenty {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end FilteredQuotientBound

open FilteredQuotientBound in
theorem filtered_quotient_bound_holds : FilteredQuotientBound := by
  intro hL hRegularBound γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g hgDeg den cof num ρ' hn hP hg hsize hb hBound p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  obtain ⟨t, extraPoint, u, hX, hConditions, hu, ht, hRestSpec, hus, hDs, hBetaBound, -, hInvLe⟩ :=
    period_encoding_witt_span_bound hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, hChainStep, hlast⟩ := hchain S t extraPoint hConditions
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
  let J := PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y
  let residueSystem := PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n (fun o : Option ι => o.elim extraPoint t) k
  let filteredSpan := positiveFilteredSpan p (PrimeFieldClosure p) n k fun i => evaluationHom2 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (PrimeFieldClosure p) n _ S y
  have hkLeG : k ≤ g := by omega
  have hkLarge : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := pow_eight_sum_le_pow_twenty hkLeG
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans hkLarge)
  have hgLeK : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans hkLarge)
  have hO : residueSystem ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim extraPoint t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [hRestSpec, ht _]
    simpa using this
  have hρ : ∀ i, evaluationHom2 cS t (𝒜.ρ i) = evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [QuotientClosure.periodWeightedCopyConstruction.eval_witt_polynomial_specialize, hBound (WittVector p S)
      (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-evaluationHom2 cS t (𝒜.ρ i)) * hu
  have hR : filteredSpan ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => positiveFilteredSpan p (PrimeFieldClosure p) n k r) (funext hρ)).le.trans
      ((span_mul_le hL _ _ u hus k).trans (mul_le_mul' (weightFiltration_mono _ (hkLeG.trans hgLeK)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (PrimeFieldClosure p) S, (C ⊔ filteredSpan) * residueSystem ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ filteredSpan) * residueSystem
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((submodule_le_mul_filtration hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (evaluated_filtration_mul_le hL _ _ _)
  have hSubmoduleLe : ∀ C : Submodule (PrimeFieldClosure p) S,
      (C ⊔ filteredSpan) * residueSystem * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((evaluated_filtration_mul_le hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans hkLarge
  refine ⟨𝒞, h0, fun a ha => ⟨(hChainStep a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, hPWeight, hPBound, hRBound, hqBound, hPR⟩ := period_encoding_remainder_mem_filtration hRegularBound 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' hkLarge S x E hE hnum t extraPoint hX hConditions hDs hInvLe (hgDeg a) q
      ((𝒞 a ⊔ filteredSpan) * residueSystem) fun f => (hChainStep a ha).2 f hq
    exact ⟨P, R, hPWeight, hPBound, hRBound, sup_le_sup_left (hSubmoduleLe _) _ hqBound, hSubmoduleLe _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end ArithmeticCore.FixedDegree2
