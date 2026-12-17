/- Reading edition
Defines plane model height bounds for curves of genus at least two over number fields,
proves monotone computable upgrades and finite sum comparisons, and combines imported
estimates into computable curve model bounds.
-/

import P.SurfaceInequalities.C.CurveHeightTheoryStatements
import P.SurfaceInequalities.C.ComputableBmyCurveBounds
import P.SurfaceInequalities.B.BmyEffectiveInputStatements

noncomputable section

namespace ArithmeticCore.Vojta

open Module NumberField IsDedekindDomain SmoothCurveData BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.SchemeSetting2

def PlaneModelHeightBound2 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) S (a : ℝ), 2 ≤ C.genus2 →
  C.IsGoodOutside2 S → finrank ℚ F * A (C.genus2 + finrank ℚ F) ≤ a → ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
    Irreducible G ∧ IsBoundedPlanePresentation (8 * C.genus2 - 8) z G ∧ coefficientHeightSum3 G ≤ bound S a a a

theorem PlaneModelHeightBound2.mono {A : ℕ → ℕ} (c : Computable A) (h : PlaneModelHeightBound2 A) :
    ∃ B, Computable B ∧ Monotone B ∧ PlaneModelHeightBound2 B := by
  obtain ⟨B, hBComp, hBMono2, le⟩ := ShiftChainCondition.of_computable c
  refine ⟨B, hBComp, hBMono2, fun F _ _ C S a two good ha => h F C S a two good (le_trans ?_ ha)⟩
  have : A (C.genus2 + finrank ℚ F) ≤ B (C.genus2 + finrank ℚ F) := le _
  gcongr

theorem PlaneModelHeightBound2.to_uniform_model_bound {A : ℕ → ℕ} (c : Computable A) (h : PlaneModelHeightBound2 A) : PlaneModelHeightBound := by
  obtain ⟨B, hBGrowth, hBMono2, h⟩ := h.mono c
  have hBoundSpec := ShiftChainCondition.of_computable hBGrowth
  refine ⟨fun p => 8 * p.1 - 8, fun p => p.2 * B (p.1 + p.2), by fun_prop, by fun_prop, fun g d two =>
    ⟨_, _, rfl, rfl, fun F _ _ C S deg gen good => ?_⟩⟩
  subst gen
  obtain ⟨z, G, -, h1, h2⟩ := h F C S (d * B (C.genus2 + d)) two good (by
    have := hBMono2 (Nat.add_le_add_left deg C.genus2)
    gcongr)
  exact ⟨z, G, h1, h2⟩

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_discr_nonneg44 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem finsum_mem_le_finsum_mem {ι : Type} {P : ι → Prop} (h : {l | P l}.Finite) {f g : ι → ℝ} (le : ∀ l, f l ≤ g l) :
    ∑ᶠ (l) (_ : P l), f l ≤ ∑ᶠ (l) (_ : P l), g l :=
  ((finsum_mem_eq_finite_toFinset_sum f h).trans_le (Finset.sum_le_sum fun l _ => le l)).trans_eq
    (finsum_mem_eq_finite_toFinset_sum g h).symm

theorem boundsWith_mono_epsilon {g d : ℕ} {ε ε' A : ℝ} (le : ε ≤ ε') (h : BoundsWith2 g d ε A) : BoundsWith2 g d ε' A := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  obtain ⟨fin, h₁, h₂, h₃, h₄⟩ := h F E C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  have D : 0 ≤ Δ := e₃ ▸ log_abs_discr_nonneg44
  have n (l) : 0 ≤ N l := e₄ l ▸ Real.log_natCast_nonneg _
  have a : 0 ≤ ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * minNodeCount C l)).toNat * N l :=
    finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) (n l)
  have b : 0 ≤ ∑ᶠ (l) (_ : minNodeCount C l ≠ 0), N l := finsum_nonneg fun l => finsum_nonneg fun _ => n l
  refine ⟨fin, h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans ?_, h₄.trans ?_⟩ <;>
    exact add_le_add (add_le_add (by gcongr) (finsum_mem_le_finsum_mem fin fun l => by have := n l; gcongr)) le_rfl

theorem importedComputableBoundsProof (s : HeightBoundTransfer) (f : ReductionIndexSupportAndVanishing) (h : CombinedExplicitBoundsForm) : ComputableBmyBound := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g d n ε two le => boundsWith_mono_epsilon le (s f g d _ _ two fun F _ _ C Δ N deg gen e e' => ?_)⟩
  obtain rfl : N = _ := funext e'
  subst e
  have := h g d n F C two deg gen
  exact ⟨this.nodal, this.heightBound23, this.squareThickening, this.weighted_local_curve_bound⟩

theorem computable_curve_model_bound (e : LocalInvariantIdentities) (f : ReductionIndexSupportAndVanishing) (h : EffectiveLocalLogNormBound) {A : ℕ → ℕ} (c : Computable A)
    (p : PlaneModelHeightBound2 A) : ComputableCurveModelBound := by
  obtain ⟨B, hBGrowth, hBMono2, p⟩ := p.mono c
  obtain ⟨A, c, h⟩ := h
  refine ⟨fun q => (q.2 * B (q.1 + q.2) + 1) * (A q + 1), Primrec.nat_mul.to_comp.comp (Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp Computable.snd (hBGrowth.comp (Primrec.nat_add.to_comp.comp Computable.fst
      Computable.snd)))) (Computable.succ.comp c), fun g d m F _ _ C two deg gen hm hMAux => ?_⟩
  have e1 : minNodeCount C = nodeSupport2 C := funext fun l => (e F C l).1.symm
  rw [e1] at hMAux ⊢
  have fin := (f F C).1
  have h := h g d m F C two deg gen hm fun l hl => ((e F C l).2.2.1 m).2 (hMAux l hl)
  have D := log_abs_discr_nonneg44 (F := F)
  have a0 : (0 : ℝ) ≤ A (g, d) := Nat.cast_nonneg _
  have hBoundNonneg : (0 : ℝ) ≤ d * B (g + d) := by positivity
  subst gen
  obtain ⟨z, G, h0, h1, h2⟩ := p F C fin.toFinset (d * B (C.genus2 + d)) two
    (fun l hl => ((f F C).2 l).1 (by_contra fun hb => hl (fin.mem_toFinset.2 hb))) (by
      have := hBMono2 (Nat.add_le_add_left deg C.genus2)
      gcongr)
  refine ⟨fin, h.trans ?_, z, G, h0, h1, h2.trans ?_⟩
  · push_cast
    gcongr
    nlinarith [mul_nonneg a0 hBoundNonneg]
  · have := mul_le_mul_of_nonneg_left ((finsum_mem_eq_finite_toFinset_sum _ fin).symm.trans_le h) hBoundNonneg
    unfold bound
    push_cast
    nlinarith [mul_nonneg a0 D]

end ArithmeticCore.Vojta
