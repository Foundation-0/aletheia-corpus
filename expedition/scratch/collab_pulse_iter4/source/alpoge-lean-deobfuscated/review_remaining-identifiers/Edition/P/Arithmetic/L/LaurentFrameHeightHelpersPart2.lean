/- Reading edition
Gathers growth-function inequalities, a multiplicative normalization bound, a height
estimate for differences and size monotonicity lemmas, then assembles them to prove the
Laurent frame height relation.
-/

import P.Arithmetic.P.ProjectiveHeightEstimateAssemblyPart2
import P.Vojta.B.BoundedRelationsFromTowerPlaceSumsPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory NumberField Module StatementData Height ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

private theorem thousand_mul_sixth_pow_le_growth {a : ℕ} {G : ℕ → ℕ} (h : IsGrowthFunction a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold baseGrowth
  have hSixteenLe : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hSixteenLe

private theorem param_add_input_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (h : IsGrowthFunction a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem iterate_le_iterate_of_le30 {a : ℕ} {G : ℕ → ℕ} (h : IsGrowthFunction a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (param_add_input_add_two_le_growth h _))

private theorem normalized_option_abs_le_one {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (hBase4 : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, hBase4]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem le_mul_of_reciprocal_bound {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (hIndexJ : Y * z ≤ J) : z ≤ ρ * J := by
  have hRhoNonneg : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY hRhoNonneg) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left hIndexJ hRhoNonneg

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_sub_le {F : Type} [Field F] [NumberField F] (x y : F) :
    StatementData.ht (x - y) ≤ Real.log 2 + StatementData.ht x + StatementData.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold StatementData.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem imported_model_bound_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ImportedModel γ s Φ B} {g g₁ : ℕ} (h : ImportedModelSize g 𝓜) (hg : g ≤ g₁) : ImportedModelSize g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, UnivariateCoefficientBound g q → UnivariateCoefficientBound g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem period_representation_bound_mono6 {γ ι ζ φ : Type} {𝒜 : ArithmeticCore.V.PeriodRepresentation γ ι ζ φ} {g g₁ : ℕ}
    (h : periodRepresentationBound g 𝒜) (hg : g ≤ g₁) : periodRepresentationBound g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, UnivariateCoefficientBound g q → UnivariateCoefficientBound g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem polynomial_size_mono2 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : MonomialChartData Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.Size2 g) (hg : g ≤ g₁) : 𝒞.Size2 g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem imported_model_estimates : ArithmeticCore.UniformExplicitBoundsForm.LaurentFrameAuxiliaryReduction := by
  intro baseLemma sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ hIndexJ hBound75 hI hCoeffBound15 hWitness hu hinf hfin horder
  have hStepFirst := step.1
  set d := finrank ℚ F with hdDef
  obtain ⟨D, hDMem, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with hBEq4
  obtain ⟨hValidFirst, -⟩ := hvalid.2.2
  have hSizeFirst := hsize.1
  set N := G g with hN
  have hGLeN : g ≤ N := (by omega : g ≤ a + g + 2).trans (param_add_input_add_two_le_growth hStepFirst g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (param_add_input_add_two_le_growth hStepFirst g)
  have hSuccLePow : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hBLe : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [hBEq4]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := thousand_mul_sixth_pow_le_growth hStepFirst N
    omega
  set M := G (G N) with hM
  have hGNLeM : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (param_add_input_add_two_le_growth hStepFirst _)
  set E := G (g + b) with hE
  have hELeM : E ≤ M := hStepFirst.1 (by omega)
  have hGLtE : g < E := (by omega : g < a + (g + b) + 2).trans_le (param_add_input_add_two_le_growth hStepFirst _)
  set g' := G M with hg'
  have hMAddLe : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (param_add_input_add_two_le_growth hStepFirst _)
  have hGrowthM := thousand_mul_sixth_pow_le_growth hStepFirst M
  have hMSqLe : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hCardMulLe : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have hSumLe : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have hGIterLe : G g' ≤ G' g := by
    have hIterMono := iterate_le_iterate_of_le30 hStepFirst (by norm_num : 5 ≤ 9) g
    exact hIterMono.trans (step.2 g)
  have hELeG : E ≤ G' g := by
    have hIterThreeLeNine : G^[3] g ≤ G^[9] g := iterate_le_iterate_of_le30 hStepFirst (by norm_num) g
    exact hELeM.trans (hIterThreeLeNine.trans (step.2 g))
  obtain ⟨𝒜, hcov, hLimit, hCoverCard, hPeriod⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (imported_model_bound_mono hvalid.2.2 (by omega)) (polynomial_size_mono2 hsize (by omega)) (by omega)
  have hcov' : periodRepresentationBound g' 𝒜 := period_representation_bound_mono6 hcov ((hStepFirst.1 hg₁).trans (by omega))
  have hReduction : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', VanishesOnIdeal I c' → HasWeightedPeriodRepresentation 𝒜 p n E E c' :=
    fun p _ hp c' hc' => hCoverCard p n E c' (hD b p hp c' hc' (hgen p (hGLtE.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with hgEq3
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [hgEq3]; exact_mod_cast this
  have hQAddOnePos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, hRhoSpec⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (hLimit I hvalid.1) hReduction hSumLe hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ hQAddOnePos.ne').symm)
  obtain ⟨-, hinv, hValidThird, -, -⟩ := hvalid.1 F c t ϑ v hI hCoeffBound15.1 hCoeffBound15.2.1 hCoeffBound15.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have hDiffEq : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI hCoeffBound15.1 hCoeffBound15.2.1 hCoeffBound15.2.2).1
  have hVNeZero : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hScaledNeZero : ∀ f, 𝒞.evalBeta v u f ≠ 0 := fun f => mul_ne_zero (hVNeZero _) (Units.ne_zero _)
  obtain ⟨hD0, hWNeZero, hz, hβ⟩ := hPeriod F c t ϑ v u hCoeffBound15
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, hTotalBound⟩ := baseLemma F
  have hOneLeScale : 1 ≤ logDegreeDiscScale (G' g) F := (hTotalBound (G' g)).1
  have hScaleLe : logDegreeDiscScale (G g') F ≤ logDegreeDiscScale (G' g) F := (hTotalBound (G g')).2.2 _ hGIterLe
  have hOneLeQAdd : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have hOneLePow : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ hOneLeQAdd
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le hOneLePow hOneLeScale
    linarith
  have hJNonneg : 0 ≤ J := by linarith
  have hPowPos : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ hOneLeQAdd hGIterLe
  have hDPos : (0 : ℝ) < d := by rw [hdDef]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hGJLe : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [hgEq3]; linarith) hJNonneg
  have hLowerProd : 1 * (d : ℝ) * J ≤
      negativeLocalLogSum (fun f => evalCoeffPoly c x ϑ (𝒜.β f) / evaluationHom2 c x 𝒜.D) a' b' := by
    have hFunEq : (fun f => evalCoeffPoly c x ϑ (𝒜.β f) / evaluationHom2 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.evalBeta v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [hFunEq, AuxiliaryTower.negative_local_log_sum_pow_mul_pow (fun f : ψ × Φ => 𝒞.evalBeta v u f.1) (fun f => v f.2)
      (fun f => hScaledNeZero _) (fun f => hVNeZero _) b D a' b']
    have hS : negativeLocalLogSum (fun f : ψ × Φ => 𝒞.evalBeta v u f.1) a' b' = negativeLocalLogSum (𝒞.evalBeta v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ negativeLocalLogSum (fun f : ψ × Φ => v f.2) a' b' := by
      have := AuxiliaryTower.selected_local_log_sum_le_sum_log_height sizes v hVNeZero y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := hWitness f
        rw [StatementData.ht, ← hdDef, div_le_iff₀ hDPos] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have hBEq : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [hBEq4]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * negativeLocalLogSum (𝒞.evalBeta v u) f₀ f₁ := by
      rw [hBEq]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * negativeLocalLogSum (𝒞.evalBeta v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * negativeLocalLogSum (𝒞.evalBeta v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * negativeLocalLogSum (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : logDegreeDiscScale (G g') F ≤ ρ * J :=
    le_mul_of_reciprocal_bound hPowPos hXY hρ (by linarith [(hTotalBound (G g')).1])
      ((mul_le_mul_of_nonneg_left hScaleLe (by positivity)).trans hIndexJ)
  have hHtBound : ∀ j, StatementData.ht (c j) ≤ ρ * J :=
    fun j => le_mul_of_reciprocal_bound hPowPos hXY hρ (ht_nonneg _) (hBound75 j)
  have hxC : ∀ l, StatementData.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change StatementData.ht (t i) ≤ C * J
      rw [← hValidThird i]
      exact (hWitness _).trans hGJLe
    · exact (hu j).trans hGJLe
  have hThetaHtLe : StatementData.ht ϑ ≤ C * J := by
    rw [← hDiffEq]
    have h1 := height_sub_le (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := hWitness a₁
    have h4 := hWitness a₂
    rw [hgEq3]
    linarith
  have hEvalNeZero : ∀ f, evalCoeffPoly c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (hScaledNeZero f.1)) (pow_ne_zero _ (hVNeZero f.2)) h1.symm
  have hFinitePlaceLe : ∀ (w : FinitePlace F) i, w (evalCoeffPoly c x ϑ (𝒜.z (b' w) i) / evaluationHom2 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact normalized_option_abs_le_one (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have hInfinitePlaceLe :
      ∀ (w : InfinitePlace F) i, w (evalCoeffPoly c x ϑ (𝒜.z (a' w) i) / evaluationHom2 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact normalized_option_abs_le_one (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, hHNonneg, hHomogMonic, hCoeffBound, hEval⟩ :=
    hRhoSpec F J c x ϑ a' b' hdisc hI hHtBound hxC hThetaHtLe hD0 hWNeZero hEvalNeZero hFinitePlaceLe hInfinitePlaceLe hLowerProd
  exact ⟨H, hHNonneg, hHomogMonic.trans hELeG, fun α => (hCoeffBound α).trans_eq (inv_mul_eq_div _ _), hEval⟩

end ArithmeticCore.UniformExplicitBoundsForm
