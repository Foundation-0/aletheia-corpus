/- Reading edition
Shows local equations are units off the support and transfers logarithmic Weil bounds
between equations with bounded ratios, yielding local Weil estimates on affine opens with
bounded coordinates.
-/

module
public import P.Arithmetic.A.AffineBoundAfterClearingDenominators
public import P.Arithmetic.A.AffineUnitIdealLowerBound

@[expose] public section
namespace ArithmeticCore.Complete2
open Variety2 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2.LocalWeilBoundReduction

variable {k : Type} [Field k] {V : Variety2 k}

private theorem isUnitAt_of_local_equation_off_support {D : V.Divisor2} {U : V.X.affineOpens} {f : V.K} (hf : D.IsEquationOn2 U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.support2) : IsUnitAt2 x f := by
  have hD' : IsUnitAt2 x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.eqn_ne_zero x)] at h

private theorem is_unit_at_div_of_common_local_equation {D : V.Divisor2} {y : V.X} {f g : V.K} (hf : IsUnitAt2 y (f / D.eqn y))
    (hg : IsUnitAt2 y (g / D.eqn y)) : IsUnitAt2 y (f / g) := by
  have h := hf.mul hg.inv2
  rwa [inv_div, div_mul_div_cancel₀ (D.eqn_ne_zero y)] at h

private theorem eval_div_of_is_unit_at {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F) {u v : V.K} (hu : IsUnitAt2 P.pt u)
    (hWitness : IsUnitAt2 P.pt v) : P.value2 (u / v) = P.value2 u * (P.value2 v)⁻¹ := by
  rw [div_eq_mul_inv, P.value_mul7 hu.2.1 hWitness.2.2, P.value_inv2 hWitness]

private theorem abs_log_norm_transfer (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (hWitness : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero hWitness))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero hWitness (inv_ne_zero hu))) hC
  rw [hquot u v hu hWitness] at hB'
  rw [hquot v u hWitness hu] at hC'
  have hLogB := Real.log_nonneg (hbound B)
  have hLogC := Real.log_nonneg (hbound C)
  have hNonzero : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (hNonzero A) (hNonzero B)) (hNonzero C),
    Real.log_mul (hNonzero A) (hNonzero B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem local_weil_bound_reduction : LocalWeilBoundReduction := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases hNonzero : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ hNonzero⟩
  choose nbhd fx numGens generators11 hxU hfx htx hGen21 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, hBound⟩ := hC k V U (fun x => (nbhd x).1) hNonzero hxU
  obtain ⟨M, hM⟩ := exists_large_generator_of_unit_ideal hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have hLiftRel : ∀ x (j : Fin (numGens x)), ∀ y ∈ (nbhd x).1, IsRegularAt2 y (generators11 x j) := fun x j =>
    (htx x (generators11 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (nbhd x).1 → IsUnitAt2 y (f / fx x) := fun x y hy hyx =>
    is_unit_at_div_of_common_local_equation (hf y hy) (hfx x y hyx)
  have hLocal : ∀ x, ∀ y ∈ U.1, y ∈ (nbhd x).1 → IsUnitAt2 y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).inv2
  have hExistsN : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (nbhd (xa a)).1 → IsRegularAt2 y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∈ U.1 →
        IsRegularAt2 P.pt h → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value2 (g a)) →
          w.norm (P.value2 h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := hBound a h hh
    exact bound_of_regular_pow_mul hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT hTBound using fun a (j : Fin (numGens (xa a))) => hExistsN a (generators11 (xa a) j) fun y _ hy => hLiftRel _ j y hy
  choose quotBound hQuotBound2 using fun a => hExistsN a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose invBound hInvBound9 using fun a => hExistsN a (fx (xa a) / f) fun y hy hyx => (hLocal _ y hy hyx).2.1
  choose crossPairing hGenBound6 using fun a => hGen21 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, crossPairing a * quotBound a * invBound a, fun F _ _ _ P w hU hPD hPAux => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w hU hPAux
  have hga : IsUnitAt2 P.pt (g a) := by
    refine P.value_ne_zero_iff_isUnitAt.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (nbhd (xa a)).1 := (hreg a P.pt hU).2.2 hga
  have hfP : IsUnitAt2 P.pt f := isUnitAt_of_local_equation_off_support hf hU hPD
  have hPointProperty : IsUnitAt2 P.pt (fx (xa a)) := isUnitAt_of_local_equation_off_support (hfx _) hPx hPD
  have hPxBound := hGenBound6 a F P w hPx hPD fun j =>
    (hTBound a j F P w hU (hLiftRel _ j _ hPx) hPAux ha).trans (bound_le_bound_prod hL w (NT a) j)
  have hQa := hQuotBound2 a F P w hU (hquot _ _ hU hPx).2.1 hPAux ha
  have hAuxBound := hInvBound9 a F P w hU (hLocal _ _ hU hPx).2.1 hPAux ha
  rw [eval_div_of_is_unit_at P hfP hPointProperty] at hQa
  rw [eval_div_of_is_unit_at P hPointProperty hfP] at hAuxBound
  have hOneLeBound : 1 ≤ w.bound (crossPairing a * quotBound a * invBound a) := ((hL F).2.1 w _ 1).1
  exact (abs_log_norm_transfer hL w (P.value_ne_zero_iff_isUnitAt.2 hfP) (P.value_ne_zero_iff_isUnitAt.2 hPointProperty) hPxBound hQa hAuxBound).trans
    (Real.log_le_log (one_pos.trans_le hOneLeBound) (bound_le_bound_prod hL w (fun a => crossPairing a * quotBound a * invBound a) a))

end ArithmeticCore.Complete2
