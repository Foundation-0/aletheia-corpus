import Ising.Shared.HighField.Operator.LimitProj
import Ising.Shared.HighField.Operator.Operator

/-!
# AOO construction, stage S9: periodisation of an interaction

The periodisation (folding) `P_L u` of an interaction `u ∈ X` on the layer torus `(ℤ/L)²` is the
coefficient family

`(P_L u)(A') = Σ_{A ∋ 0} (u_A / |A|) · #{x ∈ (ℤ/L)² : π_L(A) + x = A'}`

(`aooLimitPer`). It is linear in `u`, admissible (`aooTorusInv_aooLimitPer`), and folding does
not increase the norm: `‖P_L u‖_L ≤ ‖u‖` (`aooNormL_aooLimitPer_le`). Sums against the
periodisation unfold as `Σ_{A'} (P_L u)(A') f(A') = Σ_{A ∋ 0} (u_A / |A|) Σ_x f(π_L(A) + x)`
(`aooLimitPer_sum_smul`), and the periodisation of an orbit sum is
`P_L(𝒟 g)(B') = Σ_S g_S · #{x : π_L(S) + x = B'}` for `B' ≠ ∅` (`aooLimitPer_aooDop`).
-/

open Finset

namespace Ising3D

noncomputable section

/-! ### Orbit weights -/

/-- The orbit weight `u_A / |A|` of a rooted set. -/
def aooLimitW (u : AooX) (A : AooRooted) : ℂ :=
  (u : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)

/-- The orbit weights are bounded by the coefficients. -/
theorem norm_aooLimitW_le (u : AooX) (A : AooRooted) :
    ‖aooLimitW u A‖ ≤ ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ := aoo_norm_coef_div_le u A

/-- The orbit weights are additive in the interaction. -/
theorem aooLimitW_sub (u v : AooX) (A : AooRooted) :
    aooLimitW (u - v) A = aooLimitW u A - aooLimitW v A := by
  unfold aooLimitW
  rw [aooX_sub_apply, sub_div]

/-- The orbit weights are homogeneous in the interaction. -/
theorem aooLimitW_smul (c : ℂ) (u : AooX) (A : AooRooted) :
    aooLimitW (c • u) A = c * aooLimitW u A := by
  unfold aooLimitW
  rw [aooX_smul_apply, mul_div_assoc]

/-- The cardinality of a rooted set is a nonzero complex number. -/
theorem aooLimit_card_ne_zero (A : AooRooted) : (A.1.card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨0, A.2⟩)

/-- A series `Σ_{A ∋ 0} (u_A / |A|) g_A` with bounded `g` converges, and its sum is bounded by
`‖u‖ M`. -/
theorem aooLimitW_tsum_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (u : AooX) {g : AooRooted → E} {M : ℝ} (hg : ∀ A, ‖g A‖ ≤ M) :
    Summable (fun A ↦ aooLimitW u A • g A) ∧ ‖∑' A, aooLimitW u A • g A‖ ≤ ‖u‖ * M := by
  have h := aoo_tsum_smul_le (aooX_summable u) (norm_aooLimitW_le u) hg
  rw [← aooX_norm_eq] at h
  exact h

/-! ### Counting translations -/

variable (L : ℕ) [NeZero L]

/-- The number of translations `x` of the layer torus with `π_L(A) + x = A'`. -/
def aooLimitCnt (A : Finset AooL2) (A' : Finset (AooTL L)) : ℕ :=
  (Finset.univ.filter fun x : AooTL L ↦ (aooLimitImg L A).image (· + x) = A').card

/-- The number of sites of the layer torus is `L²`. -/
theorem aooLimit_card_torus : (Fintype.card (AooTL L) : ℝ) = (L : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- There are at most `L²` translations. -/
theorem aooLimitCnt_le (A : Finset AooL2) (A' : Finset (AooTL L)) :
    (aooLimitCnt L A A' : ℝ) ≤ (L : ℝ) ^ 2 := by
  rw [← aooLimit_card_torus]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The norm of the number of translations, as a complex number. -/
theorem norm_aooLimitCnt_le (A : Finset AooL2) (A' : Finset (AooTL L)) :
    ‖(aooLimitCnt L A A' : ℂ)‖ ≤ (L : ℝ) ^ 2 := by
  rw [Complex.norm_natCast]
  exact aooLimitCnt_le L A A'

/-- **Sums against the translation counts**:
`Σ_{A'} #{x : π_L(A) + x = A'} g(A') = Σ_x g(π_L(A) + x)`. -/
theorem aooLimit_sum_cnt_nsmul {E : Type*} [AddCommMonoid E] (A : Finset AooL2)
    (g : Finset (AooTL L) → E) :
    ∑ A' : Finset (AooTL L), aooLimitCnt L A A' • g A' =
      ∑ x : AooTL L, g ((aooLimitImg L A).image (· + x)) := by
  have h1 : ∀ x : AooTL L, g ((aooLimitImg L A).image (· + x)) =
      ∑ A' : Finset (AooTL L), if (aooLimitImg L A).image (· + x) = A' then g A' else 0 := by
    intro x
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A' _ ↦ ?_
  rw [aooLimitCnt, Finset.card_filter, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

omit [NeZero L] in
/-- Translating a set by `x` and comparing with a translate by `y` amounts to translating by
`x - y`. -/
theorem aooLimit_image_add_eq_iff {S A' : Finset (AooTL L)} (x y : AooTL L) :
    S.image (· + x) = A'.image (· + y) ↔ S.image (· + (x - y)) = A' := by
  have hfun : ((· + -y) ∘ (· + x) : AooTL L → AooTL L) = (· + (x - y)) := by
    funext b
    simp only [Function.comp_apply]
    abel
  constructor
  · intro h
    have h1 := congrArg (fun T : Finset (AooTL L) ↦ T.image (· + -y)) h
    rwa [Finset.image_image, hfun, aooTorus_image_add_image_add L (add_neg_cancel y)] at h1
  · intro h
    rw [← h, Finset.image_image]
    refine Finset.image_congr fun b _ ↦ ?_
    simp only [Function.comp_apply]
    abel

/-- The translation counts are invariant under translations of the target. -/
theorem aooLimitCnt_image_add (A : Finset AooL2) (A' : Finset (AooTL L)) (y : AooTL L) :
    aooLimitCnt L A (A'.image (· + y)) = aooLimitCnt L A A' := by
  unfold aooLimitCnt
  refine Finset.card_nbij' (fun x ↦ x - y) (fun x ↦ x + y) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact (aooLimit_image_add_eq_iff L x y).1 hx
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    refine (aooLimit_image_add_eq_iff L (x + y) y).2 ?_
    rwa [add_sub_cancel_right]
  · intro x _
    exact sub_add_cancel x y
  · intro x _
    exact add_sub_cancel_right x y

/-- The translation counts are invariant under translations of the source. -/
theorem aooLimitCnt_aooShiftSet (y : AooL2) (A : Finset AooL2) (A' : Finset (AooTL L)) :
    aooLimitCnt L (aooShiftSet y A) A' = aooLimitCnt L A A' := by
  unfold aooLimitCnt
  have hiff : ∀ x : AooTL L, (aooLimitImg L (aooShiftSet y A)).image (· + x) = A' ↔
      (aooLimitImg L A).image (· + (aooLimitProj L y + x)) = A' := by
    intro x
    rw [aooLimitImg_aooShiftSet, Finset.image_image]
    have hfun : ((· + x) ∘ (· + aooLimitProj L y) : AooTL L → AooTL L) =
        (· + (aooLimitProj L y + x)) := by
      funext b
      simp only [Function.comp_apply]
      abel
    rw [hfun]
  refine Finset.card_nbij' (fun x ↦ aooLimitProj L y + x) (fun x ↦ x - aooLimitProj L y)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact (hiff x).1 hx
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    refine (hiff _).2 ?_
    rwa [add_sub_cancel]
  · intro x _
    exact add_sub_cancel_left _ x
  · intro x _
    exact add_sub_cancel _ x

/-- No translate of the image of a nonempty set is empty. -/
theorem aooLimitCnt_empty {A : Finset AooL2} (hA : A.Nonempty) : aooLimitCnt L A ∅ = 0 := by
  unfold aooLimitCnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  exact ((aooLimitImg_nonempty (L := L) hA).image _).ne_empty h

/-- The empty set has no translate equal to a nonempty set. -/
theorem aooLimitCnt_empty_left {A' : Finset (AooTL L)} (hA' : A'.Nonempty) :
    aooLimitCnt L ∅ A' = 0 := by
  unfold aooLimitCnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  rw [aooLimitImg_empty, Finset.image_empty] at h
  exact hA'.ne_empty h.symm

/-! ### The periodisation -/

/-- **The periodisation** `P_L u` of an interaction on the layer torus:
`(P_L u)(A') = Σ_{A ∋ 0} (u_A / |A|) · #{x : π_L(A) + x = A'}`. -/
def aooLimitPer (u : AooX) (A' : Finset (AooTL L)) : ℂ :=
  ∑' A : AooRooted, aooLimitW u A * (aooLimitCnt L A.1 A' : ℂ)

/-- The series defining the periodisation converges. -/
theorem aooLimitPer_summable (u : AooX) (A' : Finset (AooTL L)) :
    Summable fun A : AooRooted ↦ aooLimitW u A * (aooLimitCnt L A.1 A' : ℂ) :=
  (aooLimitW_tsum_smul_le u (g := fun A : AooRooted ↦ (aooLimitCnt L A.1 A' : ℂ))
    fun A ↦ norm_aooLimitCnt_le L A.1 A').1

/-- The periodisation is additive. -/
theorem aooLimitPer_sub (u v : AooX) :
    aooLimitPer L (u - v) = aooLimitPer L u - aooLimitPer L v := by
  funext A'
  rw [Pi.sub_apply, aooLimitPer, aooLimitPer, aooLimitPer,
    ← (aooLimitPer_summable L u A').tsum_sub (aooLimitPer_summable L v A')]
  refine tsum_congr fun A ↦ ?_
  rw [aooLimitW_sub, sub_mul]

/-- The periodisation is homogeneous. -/
theorem aooLimitPer_smul (c : ℂ) (u : AooX) :
    aooLimitPer L (c • u) = c • aooLimitPer L u := by
  funext A'
  rw [Pi.smul_apply, aooLimitPer, aooLimitPer, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun A ↦ ?_
  rw [aooLimitW_smul, mul_assoc]

/-- The periodisation of the zero interaction vanishes. -/
theorem aooLimitPer_zero : aooLimitPer L (0 : AooX) = 0 := by
  have h := aooLimitPer_smul L 0 (0 : AooX)
  rwa [zero_smul, zero_smul] at h

/-- Each coefficient of the periodisation as a continuous linear functional of the
interaction. -/
def aooLimitPerCLM (A' : Finset (AooTL L)) : AooX →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ aooLimitPer L u A'
      map_add' := fun u v ↦ by
        rw [aooLimitPer, aooLimitPer, aooLimitPer,
          ← (aooLimitPer_summable L u A').tsum_add (aooLimitPer_summable L v A')]
        refine tsum_congr fun A ↦ ?_
        unfold aooLimitW
        rw [aooX_add_apply, add_div, add_mul]
      map_smul' := fun c u ↦ by
        rw [aooLimitPer_smul]
        rfl }
    ((L : ℝ) ^ 2) fun u ↦ by
      rw [mul_comm]
      exact (aooLimitW_tsum_smul_le u (g := fun A : AooRooted ↦ (aooLimitCnt L A.1 A' : ℂ))
        fun A ↦ norm_aooLimitCnt_le L A.1 A').2

/-- The continuous linear functional `aooLimitPerCLM` is the coefficient of the
periodisation. -/
theorem aooLimitPerCLM_apply (A' : Finset (AooTL L)) (u : AooX) :
    aooLimitPerCLM L A' u = aooLimitPer L u A' := rfl

/-- **The periodisation is admissible**: it vanishes at `∅` and is translation invariant. -/
theorem aooTorusInv_aooLimitPer (u : AooX) : AooTorusInv L (aooLimitPer L u) := by
  refine ⟨?_, fun x A' ↦ ?_⟩
  · unfold aooLimitPer
    have h : ∀ A : AooRooted, aooLimitW u A * (aooLimitCnt L A.1 ∅ : ℂ) = 0 := fun A ↦ by
      rw [aooLimitCnt_empty L ⟨0, A.2⟩, Nat.cast_zero, mul_zero]
    simp only [h, tsum_zero]
  · unfold aooLimitPer
    simp only [aooLimitCnt_image_add]

/-- **Sums against the periodisation**:
`Σ_{A'} (P_L u)(A') f(A') = Σ_{A ∋ 0} (u_A / |A|) Σ_x f(π_L(A) + x)`. -/
theorem aooLimitPer_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (u : AooX) (f : Finset (AooTL L) → E) :
    ∑ A' : Finset (AooTL L), aooLimitPer L u A' • f A' =
      ∑' A : AooRooted, aooLimitW u A • ∑ x : AooTL L, f ((aooLimitImg L A.1).image (· + x)) := by
  have h1 : ∀ A' : Finset (AooTL L), aooLimitPer L u A' • f A' =
      ∑' A : AooRooted, (aooLimitW u A * (aooLimitCnt L A.1 A' : ℂ)) • f A' := fun A' ↦
    ((aooLimitPer_summable L u A').tsum_smul_const (f A')).symm
  rw [Finset.sum_congr rfl fun A' _ ↦ h1 A',
    ← Summable.tsum_finsetSum fun A' _ ↦ (aooLimitPer_summable L u A').smul_const (f A')]
  refine tsum_congr fun A ↦ ?_
  rw [← aooLimit_sum_cnt_nsmul L A.1 f, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A' _ ↦ ?_
  rw [mul_smul, Nat.cast_smul_eq_nsmul]

/-- **Folding does not increase the norm**: `‖P_L u‖_L ≤ ‖u‖`. -/
theorem aooNormL_aooLimitPer_le (u : AooX) : aooNormL L (aooLimitPer L u) ≤ ‖u‖ := by
  have hN : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2
  have hsumA : ∀ A' : Finset (AooTL L), Summable fun A : AooRooted ↦
      ‖aooLimitW u A‖ * ((A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ)) := by
    intro A'
    refine Summable.of_nonneg_of_le (fun A ↦ by positivity) (fun A ↦ ?_)
      ((aooX_summable u).mul_right ((A'.card : ℝ) * (L : ℝ) ^ 2))
    exact mul_le_mul (norm_aooLimitW_le u A)
      (mul_le_mul_of_nonneg_left (aooLimitCnt_le L A.1 A') (Nat.cast_nonneg _))
      (by positivity) (norm_nonneg _)
  have h1 : ∀ A' : Finset (AooTL L), (A'.card : ℝ) * ‖aooLimitPer L u A'‖ ≤
      ∑' A : AooRooted, ‖aooLimitW u A‖ * ((A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ)) := by
    intro A'
    have hn : Summable fun A : AooRooted ↦ ‖aooLimitW u A * (aooLimitCnt L A.1 A' : ℂ)‖ :=
      (aooLimitPer_summable L u A').norm
    calc (A'.card : ℝ) * ‖aooLimitPer L u A'‖
        ≤ (A'.card : ℝ) * ∑' A : AooRooted, ‖aooLimitW u A * (aooLimitCnt L A.1 A' : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (Nat.cast_nonneg _)
      _ = ∑' A : AooRooted, ‖aooLimitW u A‖ * ((A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun A ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          ring
  have h2 : ∀ A : AooRooted, ∑ A' : Finset (AooTL L),
      ‖aooLimitW u A‖ * ((A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ)) ≤
        ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * (L : ℝ) ^ 2 := by
    intro A
    have h3 : ∑ A' : Finset (AooTL L), (A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ) =
        (L : ℝ) ^ 2 * ((aooLimitImg L A.1).card : ℝ) := by
      have h4 := aooLimit_sum_cnt_nsmul L A.1 (fun A' : Finset (AooTL L) ↦ (A'.card : ℝ))
      simp only [nsmul_eq_mul, aooTorus_card_image_add, Finset.sum_const, Finset.card_univ] at h4
      rw [← aooLimit_card_torus, ← h4]
      exact Finset.sum_congr rfl fun A' _ ↦ mul_comm _ _
    rw [← Finset.mul_sum, h3]
    have hcard : (1 : ℝ) ≤ A.1.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨0, A.2⟩)
    have hle : ((aooLimitImg L A.1).card : ℝ) ≤ A.1.card := by
      exact_mod_cast aooLimitImg_card_le L A.1
    have hW : ‖aooLimitW u A‖ * (A.1.card : ℝ) =
        ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ := by
      unfold aooLimitW
      rw [norm_div, Complex.norm_natCast, div_mul_cancel₀ _ (by positivity)]
    calc ‖aooLimitW u A‖ * ((L : ℝ) ^ 2 * ((aooLimitImg L A.1).card : ℝ))
        ≤ ‖aooLimitW u A‖ * ((L : ℝ) ^ 2 * (A.1.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hN.le) (norm_nonneg _)
      _ = ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * (L : ℝ) ^ 2 := by
          rw [← hW]
          ring
  rw [aooNormL, div_le_iff₀ hN]
  calc ∑ A' : Finset (AooTL L), (A'.card : ℝ) * ‖aooLimitPer L u A'‖
      ≤ ∑ A' : Finset (AooTL L), ∑' A : AooRooted,
          ‖aooLimitW u A‖ * ((A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ)) :=
        Finset.sum_le_sum fun A' _ ↦ h1 A'
    _ = ∑' A : AooRooted, ∑ A' : Finset (AooTL L),
          ‖aooLimitW u A‖ * ((A'.card : ℝ) * (aooLimitCnt L A.1 A' : ℝ)) :=
        (Summable.tsum_finsetSum fun A' _ ↦ hsumA A').symm
    _ ≤ ∑' A : AooRooted, ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * (L : ℝ) ^ 2 :=
        (summable_sum fun A' _ ↦ hsumA A').tsum_le_tsum h2
          ((aooX_summable u).mul_right _)
    _ = ‖u‖ * (L : ℝ) ^ 2 := by rw [tsum_mul_right, ← aooX_norm_eq]

/-! ### Orbit counting and the periodisation of an orbit sum -/

/-- **Orbit counting, complex version.** For `ψ` with `Σ_B |B| |ψ(B)| < ∞`, the family
`ψ(A + x)` is summable over the rooted sets `A` and the translations `x`, and
`Σ_{A ∋ 0} Σ_x ψ(A + x) = Σ_B |B| ψ(B)`. -/
theorem aooLimit_orbit_tsum {ψ : Finset AooL2 → ℂ}
    (hs : Summable fun B : Finset AooL2 ↦ (B.card : ℝ) * ‖ψ B‖) :
    Summable (fun p : AooRooted × AooL2 ↦ ψ (aooShiftSet p.2 p.1.1)) ∧
      ∑' p : AooRooted × AooL2, ψ (aooShiftSet p.2 p.1.1) = ∑' B, (B.card : ℂ) * ψ B := by
  classical
  have hsum : Summable fun p : AooRooted × AooL2 ↦ ψ (aooShiftSet p.2 p.1.1) :=
    (aooShift_summable_tsum (φ := fun B ↦ ‖ψ B‖) (fun _ ↦ norm_nonneg _) hs).1.of_norm
  refine ⟨hsum, ?_⟩
  set F : Finset AooL2 × AooL2 → ℂ := fun q ↦ if q.2 ∈ q.1 then ψ q.1 else 0 with hF
  have hfib : ∀ B : Finset AooL2, ∑' b, F (B, b) = (B.card : ℂ) * ψ B := by
    intro B
    rw [tsum_eq_sum (s := B) (fun b hb ↦ by simp [hF, hb]),
      Finset.sum_congr rfl (fun b hb ↦ by simp [hF, hb] : ∀ b ∈ B, F (B, b) = ψ B),
      Finset.sum_const, nsmul_eq_mul]
  set Φ : AooRooted × AooL2 → Finset AooL2 × AooL2 :=
    fun p ↦ (aooShiftSet p.2 p.1.1, p.2) with hΦ
  have hinj : Function.Injective Φ := by
    rintro ⟨A, x⟩ ⟨A', x'⟩ h
    have hx : x = x' := congrArg Prod.snd h
    subst hx
    have hA : aooShiftSet x A.1 = aooShiftSet x A'.1 := congrArg Prod.fst h
    exact Prod.ext (Subtype.ext (aooShiftSet_injective_set x hA)) rfl
  have hcomp : ∀ p : AooRooted × AooL2, ψ (aooShiftSet p.2 p.1.1) = F (Φ p) := by
    intro p
    have hmem : p.2 ∈ aooShiftSet p.2 p.1.1 := mem_aooShiftSet.2 (by simpa using p.1.2)
    simp [hF, hΦ, hmem]
  have hrange : ∀ q, q ∉ Set.range Φ → F q = 0 := by
    intro q hq
    by_contra hne
    have hq2 : q.2 ∈ q.1 := by
      by_contra h
      exact hne (by simp [hF, h])
    refine hq ⟨(⟨aooShiftSet (-q.2) q.1, aooShiftSet_neg_mem hq2⟩, q.2), ?_⟩
    simp [hΦ, aooShiftSet_aooShiftSet, aooShiftSet_zero]
  have hFs : Summable F :=
    (hinj.summable_iff hrange).1 (hsum.congr fun p ↦ hcomp p)
  rw [tsum_congr hcomp, hinj.tsum_eq (fun q hq ↦ by_contra fun h ↦ hq (hrange q h)),
    hFs.tsum_prod]
  exact tsum_congr hfib

/-- **Periodisation of an orbit sum**: for an incoming series `g` and `B' ≠ ∅`,
`P_L(𝒟 g)(B') = Σ_S g_S · #{x : π_L(S) + x = B'}`. -/
theorem aooLimitPer_aooDop (g : AooAlg) {B' : Finset (AooTL L)} (hB' : B'.Nonempty) :
    aooLimitPer L (aooDop g) B' = ∑' S : Finset AooL2, g.1 S * (aooLimitCnt L S B' : ℂ) := by
  set ψ : Finset AooL2 → ℂ := fun S ↦ g.1 S * (aooLimitCnt L S B' : ℂ) / (S.card : ℂ) with hψ
  have hψS : ∀ S : Finset AooL2, (S.card : ℂ) * ψ S = g.1 S * (aooLimitCnt L S B' : ℂ) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hψ, aooLimitCnt_empty_left L hB']
    · have hc : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hS)
      simp only [hψ]
      field_simp
  have hs : Summable fun S : Finset AooL2 ↦ (S.card : ℝ) * ‖ψ S‖ := by
    refine Summable.of_nonneg_of_le (fun S ↦ by positivity) (fun S ↦ ?_)
      ((aooAlg_summable_norm g).mul_right ((L : ℝ) ^ 2))
    have h1 : (S.card : ℝ) * ‖ψ S‖ = ‖(S.card : ℂ) * ψ S‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [h1, hψS, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_aooLimitCnt_le L S B') (norm_nonneg _)
  obtain ⟨hsum, htsum⟩ := aooLimit_orbit_tsum hs
  rw [hsum.tsum_prod] at htsum
  rw [aooLimitPer, ← tsum_congr hψS, ← htsum]
  refine tsum_congr fun A ↦ ?_
  have h2 : ∀ y : AooL2, ψ (aooShiftSet y A.1) =
      g.1 (aooShiftSet y A.1) * ((aooLimitCnt L A.1 B' : ℂ) / (A.1.card : ℂ)) := by
    intro y
    simp only [hψ]
    rw [aooLimitCnt_aooShiftSet, aooShiftSet_card, mul_div_assoc]
  rw [tsum_congr h2, tsum_mul_right, aooLimitW, aooDop_apply]
  ring

end

end Ising3D
