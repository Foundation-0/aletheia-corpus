/- Reading edition
Proves closure properties of balanced maps and transfers graded family comparisons through
compatible reweightings and modular translations with an explicit additional error.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ActionTransferLemmas
public import P.Zeta.S.StackedFamilyErrorBounds
public import P.Zeta.S.ShiftAddControlledApprox
public import P.Zeta.M.ModulusChangeCarryEstimates
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.GradedFamilyApprox

variable {w : ZeroEstimates.Setup2}

open Classical in
private theorem balanced_filter_card_mul2 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : isBalancedMap f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem balanced_comp {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : isBalancedMap f) (hg : isBalancedMap g) : isBalancedMap (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := balanced_filter_card_mul2 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem le_congr_eval {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ compositeMap : StructuralData w Γ} {y y' : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = compositeMap.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act compositeMap y' δ := by
  refine ⟨h.1, fun A X hAX => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X hAX

private theorem le_reweight_of_compatible {Γ Δ Θ targetType : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype targetType]
    {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → targetType) (b : targetType → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (reweight ρ φ ξ) (reweight ρ ψ y) δ := by
  have h' := add_le_two_pow h (le_reweight_zero h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine le_congr_eval h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [zero_box]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [zero_box]
    rfl

private theorem modular_shift_injective {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => liftAdd a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [liftAdd] at h'
  exact add_right_cancel h'

private theorem paired_modular_shift_bijective {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (liftAdd p.1 d.1, liftAdd p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (modular_shift_injective d.1 h.1) (modular_shift_injective d.2 h.2)

theorem le_shifted_cut_of_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (hLogBaseQLe : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (a α)) (y : StructuralData w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (liftAdd b.1 d.1, liftAdd b.2 d.2))
      (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ Q' (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)))))
      (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y))))
      (δ₁ + lowDigitSum sc 1 * √(Fintype.card σ)) := by
  classical
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hCardInvPowNonneg : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ hOneLeT (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 hTPos.le
        _ = sc.T ^ 4 := by ring
    have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ hTRootLeT
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hLogBaseQLe α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add hTPos _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := le_comap_right h (isBalancedMap_coord_add_val (Q₀ := q) (Q := q'))
  have hj : isBalancedMap (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => liftAdd p.2.1 p.2.2) :=
    balanced_comp (snd_isBalanced (Φ := Unit)) (isBalancedMap_coord_add_val (Q₀ := Q₀) (Q := Q'))
  have hn : ControlledApprox (reweight 1 Prod.fst (comap2 _ hj (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)))
      (reweight 1 Prod.fst (comap2 Prod.snd snd_isBalanced
        (comap2 _ (isBalancedMap_coord_add_val (Q₀ := Q₀) (Q := Q')) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := ModulusChange2.card_carry_failures_le (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') hOneLeT hq hQ'
  have h2 := TransferCertificate.transfer_le (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (liftAdd p.1 d.1, liftAdd p.2 d.2))
    paired_modular_shift_bijective hj 1 hn (stack_asympMonotone_bound hT hσ hLogBaseQLe J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) hCardInvPowNonneg hτ1
    (by convert hc using 4) h1
  have h3 := le_reweight_of_compatible h2 θ Prod.snd Prod.snd (fun e x => liftAdd x e) (fun e => modular_shift_injective e)
    (fun _ _ => rfl)
  have hPairLe : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (liftAdd b.1 d.1, liftAdd b.2 d.2))
      (liftModulusFamily θ Q' (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)) (liftModulusFamily θ q' y) _ :=
    le_congr_eval h3 (fun A => rfl) (fun X => rfl)
  have h4 := le_reweight_of_compatible hPairLe 2 Prod.fst Prod.fst (fun e x => liftAdd x e) (fun e => modular_shift_injective e)
    (fun _ _ => rfl)
  have h5 := le_reweight_of_compatible h4 2 Prod.snd Prod.snd (fun e x => liftAdd x e) (fun e => modular_shift_injective e)
    (fun _ _ => rfl)
  have hTwoAux := le_smoothing h5 2
  have h7 := le_reweight_of_compatible hTwoAux θ Prod.fst Prod.fst (fun e x => liftAdd x e) (fun e => modular_shift_injective e)
    (fun _ _ => rfl)
  have hThetaAux := le_smoothing h7 θ
  refine le_mono_error2 hThetaAux ?_
  have hb := weight_test_cost_bound hT hCardSigmaNonneg hσ hCardInvPowNonneg le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hf1 : 0 ≤ entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end ZetaTheory.GradedFamilyTransfer
