import Ising.Shared.HighField.Operator.LimitLocal
import Ising.Shared.HighField.Operator.TorusOp

/-!
# AOO construction, stage S9: the torus side of the comparison

* `aooLimitGamL`: the exact torus moments `Γ_{A'}` in the incoming algebra of the torus, for
  all finite sets (`Γ_∅ = 1`). They do not depend on the pivot selector
  (`aooLimit_aooTorusMoments_eq`) and therefore satisfy the pivot identity for EVERY pivot
  `i' ∈ A'` (`aooLimitGamL_pivot`).
* `aooLimitTau L x`: the translation `(τ_x g)_B = g_{B - x}` of incoming series of the torus,
  and the symmetrisation `aooLimitSymL L = Σ_x τ_x` (the orbit-sum operator of the torus). The
  exact moments and the series `log(1 + α_i)` are translation covariant
  (`aooLimitTau_aooLimitGamL`, `aooLimitTau_aooTorusLogAlpha`).
* For the periodisation `P_L v` of an interaction, the torus one-form is
  `Σ_{A'} (P_L v)(A') Γ_{A'} = Σ_{A ∋ 0} (v_A / |A|) Sym_L(Γ_{π_L(A)})`
  (`aooTorusForm_aooLimitPer`), and the periodisation of an orbit sum is
  `P_L(𝒟 g) = Sym_L(Π_L g)` at the nonempty sets (`aooLimitPer_aooDop_eq_sym`).
-/

open Finset

namespace Ising3D

noncomputable section

variable {L : ℕ} [NeZero L] {w : ℝ} {z : ℂ} {Uh : Finset (AooTL L) → ℂ}

/-! ### The exact torus moments -/

/-- The moments of the torus do not depend on the (valid) pivot selector. -/
theorem aooLimit_aooTorusMoments_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) {p p' : AooTorusNE L → AooTL L}
    (hp : ∀ A, p A ∈ A.1) (hp' : ∀ A, p' A ∈ A.1) (A : AooTorusNE L) :
    aooTorusMoments L w z Uh p A = aooTorusMoments L w z Uh p' A := by
  refine Subtype.ext (aooEv_injective (funext fun n ↦ ?_))
  have hZ := aooZL_ne_zero_of_norm_aooTorusH_le hw0 hw1 hz hH n
  have h1 := aooTorusM_eq_aooZL_mul hw0 hw1 hz hH hp A n
  have h2 := aooTorusM_eq_aooZL_mul hw0 hw1 hz hH hp' A n
  exact mul_left_cancel₀ hZ (h1.symm.trans h2)

variable (L w z Uh) in
/-- The exact moments `Γ_{A'}` of the torus, for all finite sets (`Γ_∅ = 1`). -/
def aooLimitGamL (A' : Finset (AooTL L)) : AooWl1 (Finset (AooTL L)) :=
  if h : A'.Nonempty then aooTorusMoments L w z Uh (aooTorusPivot L) ⟨A', h⟩ else 1

/-- The exact moment of a nonempty set. -/
theorem aooLimitGamL_of_nonempty {A' : Finset (AooTL L)} (h : A'.Nonempty) :
    aooLimitGamL L w z Uh A' = aooTorusMoments L w z Uh (aooTorusPivot L) ⟨A', h⟩ := by
  unfold aooLimitGamL
  simp only [h, ↓reduceDIte]

/-- The exact moment of the empty set is `1`. -/
theorem aooLimitGamL_empty : aooLimitGamL L w z Uh ∅ = 1 := by
  unfold aooLimitGamL
  simp

/-- The exact moments are bounded by `1`. -/
theorem norm_aooLimitGamL_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (A' : Finset (AooTL L)) :
    ‖aooLimitGamL L w z Uh A'‖ ≤ 1 := by
  rcases A'.eq_empty_or_nonempty with rfl | h
  · rw [aooLimitGamL_empty, norm_one]
  · rw [aooLimitGamL_of_nonempty h]
    exact (norm_aooTorusMoments_le hw0 hw1 hz hH _ _).trans (by norm_num)

/-- **Every pivot identity**: for every site `i'` of a set `A'` of the torus,
`Γ_{A'} = Σ_{C'} F_{i', C'} Γ_{(A' \ {i'}) ∪ C'}`. -/
theorem aooLimitGamL_pivot (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) {A' : Finset (AooTL L)} {i' : AooTL L}
    (hi : i' ∈ A') :
    aooLimitGamL L w z Uh A' = ∑ C' : Finset (AooTL L),
      aooWl1Slice (aooTorusRow L w z Uh i') C' * aooLimitGamL L w z Uh (A'.erase i' ∪ C') := by
  classical
  have hne : A'.Nonempty := ⟨i', hi⟩
  obtain ⟨p, hp⟩ : ∃ p : AooTorusNE L → AooTL L,
      p = Function.update (aooTorusPivot L) ⟨A', hne⟩ i' := ⟨_, rfl⟩
  have hpA : p ⟨A', hne⟩ = i' := by rw [hp, Function.update_self]
  have hpv : ∀ A, p A ∈ A.1 := by
    intro A
    by_cases hA : A = ⟨A', hne⟩
    · rw [hA, hpA]
      exact hi
    · rw [hp, Function.update_of_ne hA]
      exact aooTorusPivot_mem L A
  have h := aooTorusMoments_eq hw0 hw1 hz hH p ⟨A', hne⟩
  simp only [hpA] at h
  rw [aooLimitGamL_of_nonempty hne,
    aooLimit_aooTorusMoments_eq hw0 hw1 hz hH (aooTorusPivot_mem L) hpv, h]
  refine Finset.sum_congr rfl fun C' _ ↦ ?_
  have hG : (if h : (A'.erase i' ∪ C').Nonempty then
      aooTorusMoments L w z Uh p ⟨A'.erase i' ∪ C', h⟩ else 1) =
      aooLimitGamL L w z Uh (A'.erase i' ∪ C') := by
    by_cases h1 : (A'.erase i' ∪ C').Nonempty
    · rw [aooLimitGamL_of_nonempty h1]
      simp only [h1, ↓reduceDIte]
      exact aooLimit_aooTorusMoments_eq hw0 hw1 hz hH hpv (aooTorusPivot_mem L) _
    · have h2 := Finset.not_nonempty_iff_eq_empty.1 h1
      simp only [h1, ↓reduceDIte]
      rw [h2, aooLimitGamL_empty]
  rw [hG]

/-! ### Translations of incoming series of the torus -/

variable (L) in
/-- The translation `τ_x` of incoming series of the torus: `(τ_x g)_B = g_{B - x}`. -/
def aooLimitTau (x : AooTL L) :
    AooWl1 (Finset (AooTL L)) →L[ℂ] AooWl1 (Finset (AooTL L)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun B ↦ g.1 (B.image (· + -x)), (hasSum_fintype _).summable⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ by
      rw [one_mul]
      refine le_of_eq ?_
      rw [aooWl1_norm_eq, aooWl1_norm_eq, tsum_fintype, tsum_fintype]
      refine Fintype.sum_bijective (fun B : Finset (AooTL L) ↦ B.image (· + -x))
        (aooTorus_image_add_bijective L (-x)) _ _ fun B ↦ ?_
      rw [aooWt_finset, aooWt_finset, aooTorus_card_image_add]
      rfl

/-- Coefficients of a translated series. -/
theorem aooLimitTau_apply (x : AooTL L) (g : AooWl1 (Finset (AooTL L)))
    (B : Finset (AooTL L)) : (aooLimitTau L x g).1 B = g.1 (B.image (· + -x)) := rfl

/-- Translations do not increase the norm. -/
theorem norm_aooLimitTau_le (x : AooTL L) (g : AooWl1 (Finset (AooTL L))) :
    ‖aooLimitTau L x g‖ ≤ ‖g‖ := by
  have h := (aooLimitTau L x).le_opNorm g
  have h1 : ‖aooLimitTau L x‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-- The values of a translated series: `(τ_x g)(n) = g(n - x)`. -/
theorem aooWl1Eval_aooLimitTau (x : AooTL L) (g : AooWl1 (Finset (AooTL L)))
    (n : Finset (AooTL L)) :
    aooWl1Eval n (aooLimitTau L x g) = aooWl1Eval (n.image (· + -x)) g :=
  (aooTorus_sum_powerset_image_add L (-x) n fun B ↦ g.1 B).symm

variable (L) in
/-- The symmetrisation `Sym_L = Σ_x τ_x` of incoming series of the torus (the orbit-sum operator
of the torus, before restriction to the nonempty sets). -/
def aooLimitSymL : AooWl1 (Finset (AooTL L)) →L[ℂ] AooWl1 (Finset (AooTL L)) :=
  ∑ x : AooTL L, aooLimitTau L x

/-- The symmetrisation is the sum of the translates. -/
theorem aooLimitSymL_apply (g : AooWl1 (Finset (AooTL L))) :
    aooLimitSymL L g = ∑ x : AooTL L, aooLimitTau L x g := by
  simp only [aooLimitSymL, FunLike.coe_sum, Finset.sum_apply]

/-- The symmetrisation has norm at most `L²`. -/
theorem norm_aooLimitSymL_le (g : AooWl1 (Finset (AooTL L))) :
    ‖aooLimitSymL L g‖ ≤ (L : ℝ) ^ 2 * ‖g‖ := by
  rw [aooLimitSymL_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ ↦ norm_aooLimitTau_le x g).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, aooLimit_card_torus]

/-- Coefficients of the symmetrisation. -/
theorem aooLimitSymL_coeff (g : AooWl1 (Finset (AooTL L))) (B : Finset (AooTL L)) :
    (aooLimitSymL L g).1 B = ∑ x : AooTL L, g.1 (B.image (· + -x)) := by
  rw [aooLimitSymL_apply]
  have h := map_sum (aooLimitCoeff B) (fun x : AooTL L ↦ aooLimitTau L x g) Finset.univ
  exact h

/-- The constant coefficient of the symmetrisation is `L²` times the constant coefficient. -/
theorem aooLimitSymL_coeff_empty (g : AooWl1 (Finset (AooTL L))) :
    (aooLimitSymL L g).1 ∅ = (L : ℂ) ^ 2 * g.1 ∅ := by
  rw [aooLimitSymL_coeff]
  simp only [Finset.image_empty, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have h := aooLimit_card_torus L
  exact_mod_cast h

/-! ### Translation covariance on the torus -/

/-- The unnormalised moments of a translation-invariant potential are translation covariant:
`M_{A + x}(n + x) = M_A(n)`. -/
theorem aooLimit_aooTorusM_image_add {U : Finset (AooTL L) → ℂ}
    (hU : ∀ (x : AooTL L) (ξ : Finset (AooTL L)), U (ξ.image (· + x)) = U ξ) (w : ℝ) (z : ℂ)
    (x : AooTL L) (n A : Finset (AooTL L)) :
    aooTorusM L w z U (n.image (· + x)) (A.image (· + x)) = aooTorusM L w z U n A := by
  unfold aooTorusM
  symm
  refine Fintype.sum_bijective (fun ξ : Finset (AooTL L) ↦ ξ.image (· + x))
    (aooTorus_image_add_bijective L x) _ _ fun ξ ↦ ?_
  have hsub : A.image (· + x) ⊆ ξ.image (· + x) ↔ A ⊆ ξ :=
    Finset.image_subset_image_iff (add_left_injective x)
  have hwt : aooTorusWt L w z U (n.image (· + x)) (ξ.image (· + x)) =
      aooTorusWt L w z U n ξ := by
    unfold aooTorusWt
    rw [hU, Finset.prod_image (add_left_injective x).injOn]
    simp only [aooAlphaL_shift]
  simp only [hsub, hwt]

omit [NeZero L] in
/-- Translating a configuration back and forth. -/
theorem aooLimit_image_neg_add (x : AooTL L) (n : Finset (AooTL L)) :
    (n.image (· + -x)).image (· + x) = n :=
  aooTorus_image_add_image_add L (neg_add_cancel x) n

/-- **Translation covariance of the exact moments**: `τ_x Γ_{A'} = Γ_{A' + x}`. -/
theorem aooLimitTau_aooLimitGamL (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hU : AooTorusInv L Uh) (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (x : AooTL L)
    (A' : Finset (AooTL L)) :
    aooLimitTau L x (aooLimitGamL L w z Uh A') = aooLimitGamL L w z Uh (A'.image (· + x)) := by
  rcases A'.eq_empty_or_nonempty with rfl | h
  · rw [Finset.image_empty, aooLimitGamL_empty]
    refine Subtype.ext (funext fun B ↦ ?_)
    rw [aooLimitTau_apply, aooWl1_one_apply, aooWl1_one_apply]
    have hiff : B.image (· + -x) = ⊥ ↔ B = ⊥ := Finset.image_eq_empty
    simp only [hiff]
  · have h' : (A'.image (· + x)).Nonempty := h.image _
    rw [aooLimitGamL_of_nonempty h, aooLimitGamL_of_nonempty h']
    refine Subtype.ext (aooEv_injective (funext fun n ↦ ?_))
    have hZ := aooZL_ne_zero_of_norm_aooTorusH_le hw0 hw1 hz hH n
    have e1 := aooTorusM_eq_aooZL_mul hw0 hw1 hz hH (aooTorusPivot_mem L) ⟨A', h⟩
      (n.image (· + -x))
    have e2 := aooTorusM_eq_aooZL_mul hw0 hw1 hz hH (aooTorusPivot_mem L)
      ⟨A'.image (· + x), h'⟩ n
    have e3 := aooLimit_aooTorusM_image_add (aooPotOf_shift L hU.2) w z x (n.image (· + -x)) A'
    have e4 := aooZL_shift L (aooPotOf_shift L hU.2) w z x (n.image (· + -x))
    rw [aooLimit_image_neg_add] at e3 e4
    have e5 : aooWl1Eval n (aooLimitTau L x
        (aooTorusMoments L w z Uh (aooTorusPivot L) ⟨A', h⟩)) =
        aooWl1Eval (n.image (· + -x)) (aooTorusMoments L w z Uh (aooTorusPivot L) ⟨A', h⟩) :=
      aooWl1Eval_aooLimitTau x _ n
    refine mul_left_cancel₀ hZ ?_
    show aooZL L w z (aooPotOf L Uh) n * aooWl1Eval n (aooLimitTau L x
        (aooTorusMoments L w z Uh (aooTorusPivot L) ⟨A', h⟩)) =
      aooZL L w z (aooPotOf L Uh) n *
        aooWl1Eval n (aooTorusMoments L w z Uh (aooTorusPivot L) ⟨A'.image (· + x), h'⟩)
    rw [e5, ← e2, e3, e1, e4]

/-- **Translation covariance of the series `log(1 + α_i)`**:
`τ_x log(1 + α_i) = log(1 + α_{i + x})`. -/
theorem aooLimitTau_aooTorusLogAlpha (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (x i : AooTL L) :
    aooLimitTau L x (aooTorusLogAlpha L w z i) = aooTorusLogAlpha L w z (i + x) := by
  refine Subtype.ext (aooEv_injective (funext fun n ↦ ?_))
  show aooWl1Eval n (aooLimitTau L x (aooTorusLogAlpha L w z i)) =
    aooWl1Eval n (aooTorusLogAlpha L w z (i + x))
  rw [aooWl1Eval_aooLimitTau, aooWl1Eval_aooTorusLogAlpha hw0 hw1 hz,
    aooWl1Eval_aooTorusLogAlpha hw0 hw1 hz]
  have h := aooAlphaL_shift L w z x i (n.image (· + -x))
  rw [aooLimit_image_neg_add] at h
  rw [h]

/-- The sum of the series `log(1 + α_i)` over the sites of the torus is the symmetrisation of
the series at the origin. -/
theorem aooLimit_sum_aooTorusLogAlpha (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    ∑ i : AooTL L, aooTorusLogAlpha L w z i = aooLimitSymL L (aooTorusLogAlpha L w z 0) := by
  rw [aooLimitSymL_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [aooLimitTau_aooTorusLogAlpha hw0 hw1 hz, zero_add]

/-! ### The torus one-form at a periodisation -/

/-- **The torus one-form at a periodisation**: for an admissible `Uh` in the parameter ball and
an interaction `v`,
`Σ_{A' ≠ ∅} (P_L v)(A') Γ_{A'}(Uh) = Σ_{A ∋ 0} (v_A / |A|) Sym_L(Γ_{π_L(A)}(Uh))`. -/
theorem aooTorusForm_aooLimitPer (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hU : AooTorusInv L Uh) (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (v : AooX) :
    aooTorusForm L w z (aooTorusPivot L) Uh (aooLimitPer L v) =
      ∑' A : AooRooted, aooLimitW v A •
        aooLimitSymL L (aooLimitGamL L w z Uh (aooLimitImg L A.1)) := by
  have h1 : aooTorusForm L w z (aooTorusPivot L) Uh (aooLimitPer L v) =
      ∑ A' : Finset (AooTL L), aooLimitPer L v A' • aooLimitGamL L w z Uh A' := by
    unfold aooTorusForm
    have h2 := aooTorusLog_sum_ne_eq_sum_ite
      (fun A' : Finset (AooTL L) ↦ aooLimitPer L v A' • aooLimitGamL L w z Uh A')
    have h3 : ∀ A : AooTorusNE L, aooLimitPer L v A.1 • aooLimitGamL L w z Uh A.1 =
        aooLimitPer L v A.1 • aooTorusMoments L w z Uh (aooTorusPivot L) A := by
      intro A
      rw [aooLimitGamL_of_nonempty A.2]
    rw [Finset.sum_congr rfl fun A _ ↦ h3 A] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun A' _ ↦ ?_
    split_ifs with hA
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA, (aooTorusInv_aooLimitPer L v).1, zero_smul]
  rw [h1, aooLimitPer_sum_smul]
  refine tsum_congr fun A ↦ ?_
  rw [aooLimitSymL_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [aooLimitTau_aooLimitGamL hw0 hw1 hz hU hH]

/-! ### The periodisation of an orbit sum -/

/-- **The periodisation of an orbit sum is the symmetrised reduction**: for an incoming series
`g` and `B' ≠ ∅`, `P_L(𝒟 g)(B') = (Sym_L Π_L g)_{B'}`. -/
theorem aooLimitPer_aooDop_eq_sym (g : AooAlg) {B' : Finset (AooTL L)} (hB' : B'.Nonempty) :
    aooLimitPer L (aooDop g) B' = (aooLimitSymL L (aooLimitPi L g)).1 B' := by
  classical
  rw [aooLimitPer_aooDop L g hB', aooLimitSymL_coeff]
  have h1 : ∀ x : AooTL L, (aooLimitPi L g).1 (B'.image (· + -x)) =
      ∑' S : Finset AooL2, if aooLimitImg L S = B'.image (· + -x) then g.1 S else 0 := fun x ↦
    aooLimitPush_apply (aooLimitHomIn L) g _
  have hs : ∀ x : AooTL L, Summable fun S : Finset AooL2 ↦
      if aooLimitImg L S = B'.image (· + -x) then g.1 S else 0 := fun x ↦
    aooLimitPush_summable_fibre (aooLimitHomIn L) g (B'.image (· + -x))
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Summable.tsum_finsetSum fun x _ ↦ hs x]
  refine tsum_congr fun S ↦ ?_
  have hiff : ∀ x : AooTL L, aooLimitImg L S = B'.image (· + -x) ↔
      (aooLimitImg L S).image (· + x) = B' := by
    intro x
    constructor
    · intro h
      rw [h, aooLimit_image_neg_add]
    · intro h
      rw [← h, aooTorus_image_add_image_add L (add_neg_cancel x)]
  simp only [hiff]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

end

end Ising3D
