/- Reading edition
Establishes uniform local approximation bounds for Weil functions and combines them with
finite-sum estimates to obtain a global height inequality with truncated counting.
-/

import P.Arithmetic.M.MaximizingAtlasChartExistence
import P.Arithmetic.U.UniformAtlasWeilFunctionError
import P.Arithmetic.S.SummedPlaceErrorBounds
import P.Arithmetic.R.RationalPlacesFactsProof
import P.Arithmetic.A.AdjoinBoundedValuesProof
import P.Arithmetic.A.AffinePartitionOfUnity
import P.Arithmetic.L.LocalWeilBoundTransfer
import P.Arithmetic.E.ExplicitHypersurfaceAndDivisorHeightBounds

noncomputable section
namespace ArithmeticCore.VarietyHeights
open NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.Complete2

def HasModulus2 {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s) (D : V.Divisor2)
    (f : Fin (q + 1) → V.K) (l : V.LocalHeight2) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.support2 → (∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value2 (f i)))| ≤ Real.log (w.bound N)

def ExistsWeilModulus : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (D : V.Divisor2)
    (f : Fin (q + 1) → V.K) (l : V.LocalHeight2) (M : ℕ+), D.IsWeilFunction2 l → (∀ i, D.IsEquationOn2 (𝒜.U i) (f i)) →
      ∃ N, ∀ N', HasModulus2 𝒜 D f l M (N * N')

def GlobalTruncatedHeightBound (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s) (K D A : V.Divisor2)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Size2 g →
    K.IsDivisorOf2 (φ • Variety2.wedge2 𝒜.τ) → AlgOfSize2 g 𝒜.τ φ → (∀ i, 𝒜.IsEquation2 g K i (κ i)) →
    D.IsNormalCrossings2 → (∀ i, 𝒜.IsEquation2 g D i (h i)) →
    A.IsBigBy2 m σ → m ≤ g → (∀ l, AlgOfSize2 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IsEquation2 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.support2 → P.pt ∉ D.support2 → P.pt ∉ A.support2 →
    Exceptional2 (G g) (P.value2 ∘ 𝒜.τ) ∨ Exceptional2 (e g j (finrank ℚ F)) (P.value2 ∘ 𝒜.τ) ∨
    ∀ (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2) (S : Finset (IndexSet k)) (N R : ℕ+), HasModulus2 𝒜 K κ lK2 (factorialPNat (G g)) N →
      HasModulus2 𝒜 D h onePlusLogAbsDiscriminant (factorialPNat (G g)) N → HasModulus2 𝒜 A a hLocPair8 (factorialPNat (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      lK2.height2 P + onePlusLogAbsDiscriminant.height2 P ≤ onePlusLogAbsDiscriminant.truncatedCount2 P S + 1 / (j + 1) * hLocPair8.height2 P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem exists_weil_modulus : ExistsWeilModulus := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := AtlasMainInequalityReduction.uniform_atlas_weil_function_error product_formula_properties_hold (local_weil_bound_reduction product_formula_properties_hold
    (adjoin_bounded_values_proof product_formula_properties_hold) affine_partition_of_unity) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (product_formula_properties_hold F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem transfer_truncated_sum_bound {α : Type} {b n kTrue dTrue aTrue lK2 onePlusLogAbsDiscriminant hLocPair8 : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (controlled_approx_of_same_point : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (hFilterSum : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : kTrue.support.Finite ∧ ∀ w, |lK2 w - kTrue w| ≤ b w) (hD : dTrue.support.Finite ∧ ∀ w, |onePlusLogAbsDiscriminant w - dTrue w| ≤ b w)
    (hA : aTrue.support.Finite ∧ ∀ w, |hLocPair8 w - aTrue w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, kTrue w + ∑ᶠ w, dTrue w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (dTrue w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, aTrue w + E) :
    ∑ᶠ w, lK2 w + ∑ᶠ w, onePlusLogAbsDiscriminant w ≤ (∑ᶠ (w : α) (_ : q w), min (onePlusLogAbsDiscriminant w) (n w)) + ε * ∑ᶠ w, hLocPair8 w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have hRestrictedFinsumEq : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (dTrue w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (dTrue w) (n w) := finsum_congr fun w => by
    by_cases zero : dTrue w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := controlled_approx_of_same_point (fun w => ∑ᶠ _ : q w, min (onePlusLogAbsDiscriminant w) (n w)) (fun w => ∑ᶠ _ : q w, min (dTrue w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (controlled_approx_of_same_point _ _ hK.1 hK.2)
  have D := abs_le.1 (controlled_approx_of_same_point _ _ hD.1 hD.2)
  have A := abs_le.1 (controlled_approx_of_same_point _ _ hA.1 hA.2)
  have T := hFilterSum (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, aTrue w - ∑ᶠ w, hLocPair8 w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [hRestrictedFinsumEq] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem support_neg_log_norm_finite {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : IndexSet F → ι) :
    (fun w : IndexSet F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : IndexSet F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((product_formula_properties_hold F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((product_formula_properties_hold F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem max_inv_ne_one {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem bound_ne_one_of_liesOver {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : IndexSet F}
    {v : IndexSet k} (above : w.IsCompatibleOver v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (product_formula_properties_hold F).1 w ((R : ℕ) : F) 0
  refine max_inv_ne_one (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((product_formula_properties_hold k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem global_height_bound_of_local_bounds {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (hWeightRelation2 : AtlasCoordinateBound G)
    (bound : LogDivisorHeightBound e err) : GlobalTruncatedHeightBound G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all hPCondition hPBound hPSpec
  refine (hWeightRelation2 g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H lK2 onePlusLogAbsDiscriminant hLocPair8 S N R hSCondition hNCondition hRCondition unit
  choose c hc using AtlasMainInequalityReduction.exists_isMaximizingPair2 𝒜 P ⟨0, all 0⟩
  have close {E : V.Divisor2} {f : Fin (q + 1) → V.K} {l : V.LocalHeight2} (hl : HasModulus2 𝒜 E f l (factorialPNat (G g)) N)
      (off : P.pt ∉ E.support2) : (fun w : IndexSet F => -Real.log (w.norm (P.value2 (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.value2 (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨support_neg_log_norm_finite (fun i => P.value2 (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := transfer_truncated_sum_bound (b := fun w : IndexSet F => Real.log (w.bound N)) (n := fun w => w.logNorm2)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.IsCompatibleOver v)
    (fun l f hf hl => (AtlasMainInequalityReduction.finite_support_and_finsum_error product_formula_properties_hold N l f hf hl).2)
    (fun w => ((product_formula_properties_hold F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, hWitness, above⟩ : ∃ v ∈ S, w.IsCompatibleOver v :=
        by_contra fun no => hT w hw fun v hWitness above => no ⟨v, hWitness, above⟩
      exact ((product_formula_properties_hold F).2.1 w R R).2.2.2 (bound_ne_one_of_liesOver above (unit v hWitness))).trans
        (AtlasMainInequalityReduction.sum_log_bound_le product_formula_properties_hold R T))
    (close hSCondition hPCondition) (close hNCondition hPBound) (close hRCondition hPSpec) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have hFinrankMul : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold Variety2.LocalHeight2.height2 Variety2.LocalHeight2.truncatedCount2
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [hFinrankMul]
  field_simp
  ring

end ArithmeticCore.VarietyHeights
