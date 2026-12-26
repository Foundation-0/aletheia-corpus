/- Reading edition
Combines degree bounds for substituted polynomials and parameter chain inequalities with
monotonicity of size bounds to establish the successive product weight descent step.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open MvPolynomial StatementData Height ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt IsTangentVectorAt height2)
variable {F : Type} [Field F]

private theorem bounded_mono144 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem size_mono26 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : RationalPolynomialData σ r} {g g' : ℕ}
    (h : 𝓛.Size2 g) (hg : g ≤ g') : 𝓛.Size2 g' :=
  ⟨h.1.trans hg, fun i => bounded_mono144 (h.2.1 i) hg, fun i => bounded_mono144 (h.2.2 i) hg⟩

private theorem le_growth_self {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem height_sum_nonneg [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ height2 c₀ := by
  unfold height2
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem totalDegree_subst_rename_inr_le {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem dims_pow_le_of_parameter_chain {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem successive_product_step_holds : SuccessiveProductStepStatement := by
  intro hCostSpec a G hG hNF hTLeG hNLe F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha hSize hApprox hH hAux hη hQ
  have hle := le_growth_self hG
  have hCardPowLeA : (card σ + r + 1) ^ (card σ + 1) ≤ a := dims_pow_le_of_parameter_chain hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans hCardPowLeA)
  have hC0Spec := height_sum_nonneg c₀
  have e₀ : 1 ≤ fieldConstant2 F := (hCostSpec F).1 ▸ ((hCostSpec F).2 1).1
  have e₁ : fieldConstant2 F ≤ η := (hCostSpec F).1 ▸ (((hCostSpec F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have hHNonneg : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hGGLeIter : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A hCardPowLeA (fun i => (hρ i).imp fun f hf => hf.1) hSize hApprox with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨extendedLattice, c', A', hS', hSubset42, hs', hh', hRhoLeLam⟩ :=
      hNLe F σ r (G g) 𝓛 c₀ x V A _ hcard (size_mono26 hSize (hle g)) hApprox hR
    refine Or.inr ⟨extendedLattice, c', A', size_mono26 hS' hGGLeIter, hSubset42, hs', hRhoLeLam, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have hSubstDegLe : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (totalDegree_subst_rename_inr_le _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := hTLeG F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK hSubstDegLe hy hl ha (size_mono26 hSize (hle g)) hApprox hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum hAux
    obtain ⟨extendedLattice, c', A', hS', hSubset42, hs', hh', hRhoLeLam⟩ :=
      hNLe F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (size_mono26 hSize ((hle g).trans (hle _))) hApprox hR
    refine Or.inr ⟨extendedLattice, c', A', hS', hSubset42, hs', hRhoLeLam, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end ArithmeticCore.PointBounds2
