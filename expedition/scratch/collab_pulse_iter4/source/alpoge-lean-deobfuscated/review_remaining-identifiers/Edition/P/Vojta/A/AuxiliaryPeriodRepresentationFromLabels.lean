/- Reading edition
Constructs a bounded auxiliary period representation from an imported model and bounded
labels, verifying its compatibility with model relations and coordinate conditions.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.T.TowerPeriodRepresentation
public import P.Arithmetic.S.SmallPolynomialClosure

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.AuxiliaryTower.TowerPeriodRepresentation
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

section Specialization17
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms
variable {σ τ : Type}

private def totalCoeffL1Norm (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, coeffNatAbsSum5 (q.coeff k)

private def TotalCoefficientBound (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ totalCoeffL1Norm q ≤ 2 ^ n

private theorem total_coeff_norm_eq_sum_superset {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : totalCoeffL1Norm q = ∑ k ∈ S, coeffNatAbsSum5 (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, coeff_l1_norm_zero]

private theorem total_coeff_norm_add_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    totalCoeffL1Norm (p + q) ≤ totalCoeffL1Norm p + totalCoeffL1Norm q := by
  classical
  rw [total_coeff_norm_eq_sum_superset (Polynomial.support_add (p := p) (q := q)),
    total_coeff_norm_eq_sum_superset (Finset.subset_union_left (s₂ := q.support)),
    total_coeff_norm_eq_sum_superset (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact coeff_l1_norm_add_le _ _

private theorem total_coeff_norm_sum_le {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    totalCoeffL1Norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, totalCoeffL1Norm (f j) := by
  classical
  refine Finset.induction_on s (by simp [totalCoeffL1Norm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (total_coeff_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem total_coeff_norm_monomial (k : ℕ) (c : MvPolynomial σ ℤ) :
    totalCoeffL1Norm (Polynomial.monomial k c) = coeffNatAbsSum5 c := by
  rw [total_coeff_norm_eq_sum_superset (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem total_coeff_norm_mul_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    totalCoeffL1Norm (p * q) ≤ totalCoeffL1Norm p * totalCoeffL1Norm q := by
  calc totalCoeffL1Norm (p * q)
      = totalCoeffL1Norm (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coeffNatAbsSum5 (p.coeff i) * coeffNatAbsSum5 (q.coeff j) :=
        (total_coeff_norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
          (total_coeff_norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ =>
            (total_coeff_norm_monomial _ _).trans_le (coeff_l1_norm_mul_le _ _)
    _ = totalCoeffL1Norm p * totalCoeffL1Norm q := by rw [totalCoeffL1Norm, totalCoeffL1Norm, Finset.sum_mul_sum]

private theorem coeffL1Norm_rename_le2 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename f P) ≤ coeffNatAbsSum5 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, coeff_l1_norm_monomial]

private theorem bounded_mono97 {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : Bounded2 m P) :
    Bounded2 n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_mul28 {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 m P)
    (hQ : Bounded2 n Q) :
    Bounded2 (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_pow {n : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 n P) (k : ℕ) :
    Bounded2 (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact bounded_mul28 ih hP

private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (coeff_l1_norm_monomial (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem bounded_rename17 {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 n P) :
    Bounded2 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (coeffL1Norm_rename_le2 f P).trans hP.2⟩

private theorem total_coefficient_bound_mono {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : TotalCoefficientBound m q) : TotalCoefficientBound n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem total_coefficient_bound_mul {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : TotalCoefficientBound m p) (hq : TotalCoefficientBound n q) : TotalCoefficientBound (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (total_coeff_norm_mul_le p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem total_coefficient_bound_one : TotalCoefficientBound 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, total_coeff_norm_monomial, coeff_l1_norm_one]; simp

private theorem total_coefficient_bound_pow {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : TotalCoefficientBound n q)
    (k : ℕ) :
    TotalCoefficientBound (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact total_coefficient_bound_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact total_coefficient_bound_mul ih hq

private theorem total_coefficient_bound_C {n : ℕ} {c : MvPolynomial σ ℤ} (hc : Bounded2 n c) :
    TotalCoefficientBound n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, total_coeff_norm_monomial]; exact hc.2

private theorem total_coefficient_bound_map_rename {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : TotalCoefficientBound n q) :
    TotalCoefficientBound n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [total_coeff_norm_eq_sum_superset (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact coeffL1Norm_rename_le2 f _

private theorem total_bound_of_coefficient_bound {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) :
    TotalCoefficientBound (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [total_coeff_norm_eq_sum_superset (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), coeffNatAbsSum5 (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem coefficient_bound_of_total_bound {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : TotalCoefficientBound n q) :
    UnivariateCoefficientBound n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => coeffNatAbsSum5 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq coeff_l1_norm_zero).trans (Nat.zero_le _)

end Specialization17

section Cover
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms
variable {γ Φ B : Type} {s : ℕ}

private theorem scaled_value_polynomial_total_bound {g : ℕ} (𝓜 : ImportedModel γ s Φ B) (hModelProp4 : ∀ f, UnivariateCoefficientBound g (𝓜.el f))
    (f : Φ) :
    TotalCoefficientBound (2 * g) (scaledValuePolynomial 𝓜 f) :=
  total_coefficient_bound_map_rename _ (total_bound_of_coefficient_bound (hModelProp4 f))

private theorem coordinate_numerator_total_bound {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : Bounded2 g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : TotalCoefficientBound m P) :
    TotalCoefficientBound ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (clearedLaurentTerm dl a b k j z P) :=
  total_coefficient_bound_mul (total_coefficient_bound_C (bounded_mul28 (bounded_mul28 (bounded_pow (bounded_rename17 _ hdl) _)
    (bounded_pow (bounded_X _) _)) (bounded_pow (bounded_X _) _))) hP

private theorem coordinate_numerator_size_le_cubic {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem stage_size_le_of_bounded_labels {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, labelBoundedBy g (κ f)) : stageSize κ ≤ g * (g * g + g) :=
  calc stageSize κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem eight_mul_cube_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, hHeightPow⟩, hGRest⟩ := hG
  have hLeG : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hHeightPow b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hHeightPow g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have hEightLe : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul hEightLe hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := hHeightPow _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (hLeG g) (by norm_num)
    _ ≤ G' g := hGRest g

private theorem embedded_interval_period_bound {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ImportedModel γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → FrameExponentData Φ B s) {l D g : ℕ}
    (hModel32 : ImportedModelSize g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, labelBoundedBy g (κ f)) :
    periodRepresentationBound (G' g) (embedInterval 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, hModelProp4, -⟩ := hModel32
  have hb := stage_size_le_of_bounded_labels κ (by omega) (by omega) hκ
  have hM := eight_mul_cube_le_lift hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      TotalCoefficientBound (8 * (g + 2) ^ 3) q → UnivariateCoefficientBound (G' g) q := fun hq =>
    coefficient_bound_of_total_bound (total_coefficient_bound_mono hM hq)
  have hDecomp := scaled_value_polynomial_total_bound 𝓜 hModelProp4
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine bounded_mono97 ?_ (bounded_mul28 (bounded_pow (bounded_rename17 _ hdl) _)
      (bounded_pow (bounded_mul28 (bounded_X _) (bounded_X _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact coefficient_bound_of_total_bound (total_coefficient_bound_mono (by nlinarith)
      (total_coefficient_bound_map_rename _ (total_bound_of_coefficient_bound hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact total_coefficient_bound_mono (coordinate_numerator_size_le_cubic (by omega) hb (by omega) (by nlinarith))
        (coordinate_numerator_total_bound hdl _ _ 1 _ 0 (hDecomp _))
    · exact total_coefficient_bound_mono (coordinate_numerator_size_le_cubic (by omega) hb (by omega) (by nlinarith))
        (coordinate_numerator_total_bound hdl _ _ 2 _ 0 (total_coefficient_bound_mul (hDecomp _) (hDecomp _)))
    · exact total_coefficient_bound_mono (coordinate_numerator_size_le_cubic (by omega) hb (by omega) (by nlinarith))
        (coordinate_numerator_total_bound hdl _ _ 0 _ 1 total_coefficient_bound_one)
    · have := he i
      exact total_coefficient_bound_mono (coordinate_numerator_size_le_cubic (by omega) hb (by omega) (by nlinarith))
        (coordinate_numerator_total_bound hdl _ _ 1 _ (-(κ f).e i) (hDecomp _))
    · have := he i
      exact total_coefficient_bound_mono (coordinate_numerator_size_le_cubic (by omega) hb (by omega) (by nlinarith))
        (coordinate_numerator_total_bound hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (hDecomp _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact total_coefficient_bound_mono (coordinate_numerator_size_le_cubic (by omega) hb (by omega) hm)
      (coordinate_numerator_total_bound hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (total_coefficient_bound_mul (total_coefficient_bound_pow (hDecomp _) l) (total_coefficient_bound_pow (hDecomp         _) D)))

end Cover

section Properties
open AuxiliaryTheory.CoordinateModels.WittPolynomials
variable {γ Φ B : Type} {s : ℕ}

private theorem embedded_interval_compatibility (𝓜 : ImportedModel γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s)
    (l D : ℕ) :
    (∀ I, ModelRelationsHold 𝓜 I → (embedInterval 𝓜 κ l D).Unramified2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ) Q R,
      (κ f).CoordDual 𝓜 l D p n c Q R → (embedInterval 𝓜 κ l D).CoordDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 →
      (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      evaluationHom2 c x (embedInterval 𝓜 κ l D).D ≠ 0 ∧ evalCoeffPoly c x ϑ (embedInterval 𝓜 κ l D).W = 0 ∧
        (∀ f i, evalCoeffPoly c x ϑ ((embedInterval 𝓜 κ l D).z f i) / evaluationHom2 c x (embedInterval 𝓜 κ l D).D =
          (κ f).expTower 𝓜 v u i) ∧
        ∀ f, evalCoeffPoly c x ϑ ((embedInterval 𝓜 κ l D).β f) / evaluationHom2 c x (embedInterval 𝓜 κ l D).D =
          (κ f).evalFrameMonomial 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change evaluationHom2 c x (commonDenominator6 _ _ _) = 0
      rw [eval_params_and_vars_mul_pow, h, zero_pow (by omega), zero_mul])
    have hW' : evalCoeffPoly c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← eval_at_root_map_inl]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * evalCoeffPoly c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change evalCoeffPoly c x Θ (Polynomial.derivative (𝓜.W.map extendByBoolVars)) ≠ 0
    rw [Polynomial.derivative_map, eval_at_root_map_inl]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZSpec hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    have hUnit : IsUnit (evaluationHom2 c' x (embedInterval 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hUnit2 := hUnit
    change IsUnit (evaluationHom2 c' x (commonDenominator6 _ _ _)) at hUnit2
    rw [eval_params_and_vars_mul_pow, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at hUnit2
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hUnit2
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * evalCoeffPoly c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hWitness : ∀ f, evaluationHom2 c' (x ∘ Sum.inl) 𝓜.dl * v f = evalCoeffPoly c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : evalCoeffPoly c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← eval_at_root_map_inl]; exact hW
    have hZ' : Z = (κ f).expTower 𝓜 v u := funext fun i => hUnit.mul_left_cancel ((hZSpec i).trans
      (eval_stage_factor 𝓜 hWitness u hx (κ f) (by omega) (exponent_natAbs_le κ f) i))
    have hβ' : β = (κ f).evalFrameMonomial 𝓜 l D v u := hUnit.mul_left_cancel (hβ.trans
      (eval_stage_polynomial 𝓜 hWitness u hx (κ f) (by omega) (stageIndex_N_le_max κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hWitness
  · intro F _ c t ϑ v u hdl hW hWitness x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl * v f =
        evalCoeffPoly c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hWitness
    have hD : evaluationHom2 c x (embedInterval 𝓜 κ l D).D ≠ 0 := by
      change evaluationHom2 c x (commonDenominator6 _ _ _) ≠ 0
      rw [eval_params_and_vars_mul_pow, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change evalCoeffPoly c x ϑ (𝓜.W.map extendByBoolVars) = 0
      rw [eval_at_root_map_inl]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact eval_stage_factor 𝓜 hv' u hx (κ f) (by omega) (exponent_natAbs_le κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact eval_stage_polynomial 𝓜 hv' u hx (κ f) (by omega) (stageIndex_N_le_max κ f)

end Properties

theorem auxiliary_from_labels_of_lift : auxiliaryFromLabelsStep := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g hModel32 hg hκ
  exact ⟨embedInterval 𝓜 κ l D, embedded_interval_period_bound hG 𝓜 κ hModel32 hg hκ, embedded_interval_compatibility 𝓜 κ l D⟩

end ArithmeticCore.V.Vojta.TransferCertificate
