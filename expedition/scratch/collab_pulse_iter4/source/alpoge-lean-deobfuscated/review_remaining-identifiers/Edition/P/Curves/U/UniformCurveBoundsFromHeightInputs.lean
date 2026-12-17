/- Reading edition
Combines small models, the plane genus comparison and coordinate estimates to bound
heights for pointed families when 2g + n > 2. Also derives explicit divisor-form
inequalities.
-/

import P.Arithmetic.I.ImportedPlaneCurveHeightTheorem
import P.Curves.P.PlaneGenusViaSmoothModels
import P.Curves.H.HigherGenusBoundsFromSmallModels
import P.Curves.M.MarkedNodalFamiliesAndHeightInputs

namespace ArithmeticCore.SmoothCurveData
open Module NumberField Height

theorem bound_for_all_epsilon_of_reciprocal {g n : ℕ} (h : ∀ s, g + n ≤ s → ∃ B, DivisorFormsAt2 g n s (1 / (s + 1)) B) (d : ℕ) (ε : ℝ)
    (hε : ε > 0) : ∃ B, DivisorFormsAt2 g n d ε B := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := h (k + g + n + d) (by omega)
  refine ⟨B, fun F E _ _ _ _ _ P σ S deg gen good m hm t s a s' a' h₁ h₂ h₃ h₄ =>
    (hB F E P σ S (by omega) gen good m hm t s a s' a' h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (upper_bound2 S ?_ le_rfl) (by positivity))⟩
  refine add_le_add_right (le_trans ?_ hk.le) _
  gcongr
  omega

theorem SmallModel2.irreducible {A : ℕ → ℕ} (h : SmallModel2 A) {g : ℕ} (two : 2 ≤ g) : BoundedIrreduciblePlaneModels g := fun d => by
  refine ⟨8 * g - 8, d * ∑ e ∈ Finset.range (d + 1), (A (g + e) : ℝ), fun F _ _ C S deg gen good => ?_⟩
  obtain ⟨z, G, top, hIrreducible, zero, le, small⟩ := gen ▸ h F C S (gen ▸ two) good
  refine ⟨z, G, ⟨top, hIrreducible.ne_zero, zero, le⟩, hIrreducible, le_trans ?_ (upper_bound2 S (a := finrank ℚ F * A (g + finrank ℚ F))
    (B := finrank ℚ F * A (g + finrank ℚ F)) ?_ ?_)⟩
  · have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
    have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    simp only [StatementData.ht, ← Finset.sum_div, FrobeniusProjectiveFiltration.conductorSize2] at small
    rw [div_le_iff₀ (by positivity)] at small
    refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
    unfold bound
    ring
  all_goals
    gcongr
    exact Finset.single_le_sum (f := fun e => (A (g + e) : ℝ)) (fun _ _ => by positivity) (by simp; omega)

theorem le_of_div_le_affine {x e a b y : ℝ} (he : 0 < e) (hb : 0 ≤ b) (hy : 1 ≤ y) (h : x / e ≤ a * y + b) :
    x ≤ e * (a + b) * y := by
  rw [div_le_iff₀ he] at h
  nlinarith [mul_nonneg he.le (mul_nonneg hb (sub_nonneg.2 hy))]

theorem points_height_bound_of_plane (p : PlaneGenusModelEquivalence) {a b : ℕ → ℕ → ℝ} (pos : ∀ n e, 0 ≤ a n e ∧ 0 ≤ b n e) (h : ∀ (d δ : ℕ) (K : Type)
    [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ), finrank ℚ K = d →
    G.totalDegree ≤ δ → PlaneModel2.IrreducibleWithGenusAtLeastTwo (G.map i) → (∀ m, StatementData.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K,
    MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤ a δ d * (1 + H + Real.log |(discr K : ℝ)|) + b δ d) :
    HigherGenusPlanePointHeight := fun d n => by
  refine ⟨∑ e ∈ Finset.range (d + 1), e * (a n e + b n e), fun E _ _ i G C z P deg two hPresentation hIrreducible tr zero j => ?_⟩
  have one : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
  have D : 0 ≤ Real.log |(discr E : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have H : 0 ≤ coefficientHeightSum3 G := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have e : ![z 0, z 1] = z := by ext k; fin_cases k <;> rfl
  have top := hPresentation.1
  rw [← e, Matrix.range_cons_cons_empty] at top
  have le : G.totalDegree ≤ n := by
    simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ i.injective] using hPresentation.2.2.2
  have := h _ n E i G (coefficientHeightSum3 G) rfl le ((p _).2 ⟨hIrreducible, C, _, _, tr, top, e.symm ▸ hPresentation.2.2.1, two⟩)
    (fun m => (div_le_self (zero_le_logHeight₁ _) one).trans (by
      by_cases hm : m ∈ G.support
      · exact Finset.single_le_sum (f := fun m => logHeight₁ (G.coeff m)) (fun _ _ => zero_le_logHeight₁ _) hm
      · simpa [MvPolynomial.notMem_support_iff.1 hm] using H)) P zero j
  refine (le_of_div_le_affine (by positivity) (pos _ _).2 (by linarith) this).trans (mul_le_mul ?_ (by linarith)
    (by linarith) (Finset.sum_nonneg fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)))
  exact Finset.single_le_sum (f := fun k : ℕ => k * (a n k + b n k))
    (fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)) (by simp; omega)

theorem uniform_statement_of_inputs (w : LogHeightOfCanonicalAndModels) (canonicalHeight7 : CanonicalHeightOfPairHeight) (lines : GenusZeroBoundsOfLineHeight) (bounds4 : GenusOneModelsOfPairHeight)
    (hMarkedModels : MarkedModelsOfPlanePointHeight) (h : EffectiveMixedShimuraModelForm) {A : ℕ → ℕ} (s : SmallModel2 A) (p : PlaneGenusModelEquivalence) (g n : ℕ)
    (hStable17 : 2 < 2 * g + n) : PointedHeight2 g n := by
  have le (s : ℕ) : (1 + 1 / (s + 1) : ℝ) ≤ 1 + 1 :=
    add_le_add_right (div_le_one_of_le₀ (by simp) (by positivity)) _
  obtain rfl | pos := g.eq_zero_or_pos
  · obtain ⟨a, b⟩ := lines n (by omega)
    exact w 0 n (bound_for_all_epsilon_of_reciprocal fun s hs => ⟨_, a s _ _ ((h s).1 n (by omega))⟩) (b fun d =>
      ⟨_, fun F E _ _ _ _ _ P u f α S deg a b c => ((h (n + d)).1 n (by omega) F E P u f α S (by omega) a b c).trans
        (upper_bound2 S ((le _).trans_eq one_add_one_eq_two) le_rfl)⟩)
  refine w g n (bound_for_all_epsilon_of_reciprocal fun s hs => ⟨_, canonicalHeight7 g n s _ _ pos (((h s).2 g pos).2 n hs).1⟩) ?_
  obtain rfl | two : g = 1 ∨ 2 ≤ g := by omega
  · refine bounds4 n fun d => ⟨MilnorWood2.nestedBound2 23 (1 + n + d), fun F _ _ P j I S deg a b c e f => ?_⟩
    obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      (((h (1 + n + d)).2 1 pos).2 n (by omega)).1 F P j I S (by omega) a b c e f
    exact ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (upper_bound2 S (le _) le_rfl) (Nat.cast_nonneg _))⟩
  · exact hMarkedModels g n two (s.irreducible two) (points_height_bound_of_plane p (fun _ _ => ⟨by positivity, by positivity⟩)
      EffectiveMordell2.plane_curve_coordinate_height_bound)

def DivisorForms2 : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt2 0 n s (1 / (s + 1)) (MilnorWood2.nestedBound2 24 s + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt2 g n s (1 / (s + 1)) (MilnorWood2.nestedBound2 23 s + 4 * s)

theorem divisor_forms_of_inputs (canonicalHeight7 : CanonicalHeightOfPairHeight) (lines : GenusZeroBoundsOfLineHeight) (h : EffectiveMixedShimuraModelForm) : DivisorForms2 := fun s n =>
  ⟨fun two le => (lines n two).1 s _ _ ((h s).1 n le), fun g pos le => canonicalHeight7 g n s _ _ pos (((h s).2 g pos).2 n le).1⟩

end ArithmeticCore.SmoothCurveData
