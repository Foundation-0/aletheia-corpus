/- Reading edition
Proves the kernel series expansion for weighted homogeneous root constraint polynomials
using exponent bounds, Frobenius lift identities and scaled degree calculations.
-/

import P.Arithmetic.W.WittTranslationRemainderBounds
import P.Arithmetic.W.WittCoefficientWeightsAndCancellation
import P.Arithmetic.W.WittRelationSymbolIdentities
import P.Arithmetic.T.TeichmullerScalingOfWittEvaluation
import P.Arithmetic.L.LowWeightTaylorSumFiltration
import P.Arithmetic.W.WeightedComponentsOfRootConstraints
import P.NumberFields.B.BetaWeightDiscountEstimatesPart2

noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget
open ArithmeticCore.Gadget.MonicPolynomialData (lowWeightTaylorSum frobeniusWeight2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace RootConstraintExpansion

section BoundLemmas

theorem positive_exponent_le_base_multiplicity_mul_sub {r : ℕ} (f : RelationIndex3 r) (s l m : ℕ) (hg : 0 < f.multiplicityExponent s l m) :
    (f.multiplicityExponent s l m : ℝ) ≤ (baseMultiplicity m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold RelationIndex3.multiplicityExponent at hg ⊢
  have h1 : f.e + m + 1 ≤ baseMultiplicity m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem relation_exponent_bounds {r : ℕ} (hr : 1 ≤ r) (f : RelationIndex3 r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [RelationIndex3.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [RelationIndex3.e, Option.elim]
    exact ⟨by omega, i.2⟩

end BoundLemmas

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem mul_mem_submodule_mul_weight_at_most2 {I : Submodule (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) (constDepthSucc ι m))} {a b : ℝ} {x H : CoordPolynomial (PrimeFieldClosure p) (constDepthSucc ι m)}
    (hx : x ∈ I * weightAtMost p (constDepthSucc ι m) (PrimeFieldClosure p) 1 a) (hH : H ∈ weightAtMost p (constDepthSucc ι m) (PrimeFieldClosure p) 1 b) :
    H * x ∈ I * weightAtMost p (constDepthSucc ι m) (PrimeFieldClosure p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mul_mem_weightAtMost hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem int_lift_X_pow_eq_frobenius_lift_pow (y : ι) (C : ℕ) :
    frobeniusSymbol p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = wittFrobeniusSubstitution p (constDepthSucc ι m) (PrimeFieldClosure p) (X y) ^ C := by
  simp [frobeniusSymbol, map_pow]

theorem frobenius_lift_x_eq_coeff_zero_pow (y : ι) :
    wittFrobeniusSubstitution p (constDepthSucc ι m) (PrimeFieldClosure p) (X y) = (wittVariables p (constDepthSucc ι m) (PrimeFieldClosure p) y).coeff 0 ^ p ^ m := by
  simp [wittFrobeniusSubstitution, constDepthSucc]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem scaled_degree_sub_add_cancel {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem root_expansion_of_weighted_homogeneous (hr : 1 ≤ r) (f : RelationIndex3 r) (hk : 4 * (r ^ 2 + 2) * depthScaledWeightBound s l m + 1 ≤ k)
    (P : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ rootConstraintSpace p (PrimeFieldClosure p) m (fun j => (periodSlopes j : ResidueClosureWittVectors p)) (r ^ 2) l (baseMultiplicity m) s)
    (hhom : P.IsWeightedHomogeneous (frobeniusWeight2 p (constantDepth 2 (m + 1))) N₀) :
    InWeightedSpanModuloRelations p (m + 1) k RelationIndex3.constraintPolynomial (lossWeight r) (X (.inr (f, 2)) ^ depthScaledWeightBound s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.multiplicityExponent s l m) (fun _ => f.multiplicityExponent s l m * f.lossWeight 0) Finset.univ
      (auxiliaryDegreeAllowance s l m + depthScaledWeightBound s l m * f.lossWeight 2)
      (ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (fun i => wittVariables p (fun _ : Constraint r => m + 1) (PrimeFieldClosure p) (.inl i)) P) := by
  classical
  haveI : CharP (PrimeFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, heSnd⟩ := relation_exponent_bounds hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [InWeightedSpanModuloRelations, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (auxiliaryDegreeAllowance s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((baseMultiplicity m : ℝ) * ((l : ℝ) + s))) = (auxiliaryDegreeAllowance s l m : ℝ) := by
      unfold auxiliaryDegreeAllowance
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ movingDerivativeSupportSpace p (PrimeFieldClosure p) m (periodSlopes f.1 : ResidueClosureWittVectors p) f.e
      ((baseMultiplicity m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 heSnd
  obtain ⟨hAnnihil, hPD⟩ := ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData.DiscountedWeightBound.weighted_homogeneous_weight_bounds hhom
  have hN : N₀ ≤ p ^ m * auxiliaryDegreeAllowance s l m := hPD _ hP0 hPdeg
  have hW := ArithmeticCore.Gadget.MonicPolynomialData.witt_arithmetic_weight_bounds
  obtain ⟨w, hw1, hwMem⟩ := exists_stage_representative_of_log (K := PrimeFieldClosure p) (ι := Constraint r) (m := m) ArithmeticCore.Gadget.MonicPolynomialData.bounded_witt_inverse_numerator
    (wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 2)))
  set c := (wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 2))).coeff 0 ^ (m + 1) with hcEq
  set θ : WittVector p (PrimeFieldClosure p) := (periodSlopes f.1 : ResidueClosureWittVectors p) with hθ
  set L := WittVector.teichmuller p c * wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inl 0) with hLDef
  set U := wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 1)) * w with hUDef2
  set x : CoordinateFamily p (Fin 2) (CombinationSystem p (m + 1) (Constraint r)) :=
    ![L, WittVector.map C θ * L + wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 0)) ^ f.e * U] with hxDef
  set e : CoordinateFamily p (Fin 2) (CombinationSystem p (m + 1) (Constraint r)) := ![0, Flat.symbol p (m + 1) f.constraintPolynomial * w] with heDef
  have hEvalEq : c ^ N₀ * ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (fun i => wittVariables p (fun _ : Constraint r => m + 1) (PrimeFieldClosure p) (.inl i)) P =
      ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (x + e) P := by
    rw [← ArithmeticCore.Gadget.MonicPolynomialData.teichmuller_scaling p (PrimeFieldClosure p) (constantDepth 2 (m + 1)) _
      (fun i => wittVariables p (fun _ : Constraint r => m + 1) (PrimeFieldClosure p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (ev_eq_of_truncate_eq (K := PrimeFieldClosure p) (dep := constantDepth 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * wittVariables p (fun _ : Constraint r => m + 1) (PrimeFieldClosure p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := truncate_teichmuller_mul_variable (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show constantDepth 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have hFrob : frobeniusSymbol p (m + 1) (X (.inr (f, 2)) ^ depthScaledWeightBound s l m : MvPolynomial (Constraint r) ℤ) =
      c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * c ^ N₀ := by
    rw [int_lift_X_pow_eq_frobenius_lift_pow, frobenius_lift_x_eq_coeff_zero_pow, ← pow_add, Nat.sub_add_cancel hN, hcEq, ← pow_mul, ← pow_mul]
    congr 1
    unfold depthScaledWeightBound
    ring
  have hWeightBound : ∀ (ω : Constraint r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ L ∧ CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ (x 1) ∧
      CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY hFBound
    have hn := CoeffWeightBounded2.wittVariables (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inr (f, 2))
    have hMem := hwMem ω _ (hω _) hω hn
    have hc : c ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := pow_mem_weight_le hn.coeff_zero_poly (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (CoeffWeightBounded2.teichmuller2 hW hω hc1 hc).mul hW hω hc1 (hω _) (CoeffWeightBounded2.wittVariables hW hω (.inl 0))
    have hPowBound := (CoeffWeightBounded2.wittVariables (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (CoeffWeightBounded2.wittVariables (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 hMem
    have hWeightNonneg : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := hPowBound.mul hW hω hWeightNonneg (add_nonneg (hω _) hm0) hUc
    have hConstMul := (CoeffWeightBounded2.const (ι := Constraint r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := hConstMul.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg hWeightNonneg (add_nonneg (hω _) hm0)) hY'
    have hConstMulAux := (CoeffWeightBounded2.const (ι := Constraint r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (CoeffWeightBounded2.wittVariables hW hω (.inl 0))
    have hScaled := (CoeffWeightBounded2.wittVariables (p := p) (K := PrimeFieldClosure p) (m := m) hW hω (.inl 1)).sub2 hW hω (hω _) (add_nonneg le_rfl (hω _)) hConstMulAux
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) hScaled
    have hYE := hPowBound.mul hW hω hWeightNonneg (hω _) (CoeffWeightBounded2.wittVariables hW hω (.inr (f, 1)))
    have hZ' := (hnl.sub2 hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg hWeightNonneg (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg hWeightNonneg (hω _))) hm0 hMem
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have hSymbolBound : CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ (Flat.symbol p (m + 1) f.constraintPolynomial * w) := by
      rw [symbol_relation_poly, ← map_intCast (WittVector.map (p := p) (C : PrimeFieldClosure p →+* CombinationSystem p (m + 1) (Constraint r))) (periodSlopes f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact hSymbolBound
  have hX := scaled_degree_sub_add_cancel (p := p) (m := m) hN
  have hQuotNonneg : 0 ≤ ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have hN0Nonneg : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [heSnd]
  have hLeK : ((f.e + 2 * m + 2 : ℕ) : ℝ) * auxiliaryDegreeAllowance s l m ≤ k := by
    have h := Nat.mul_le_mul_right (auxiliaryDegreeAllowance s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * auxiliaryDegreeAllowance s l m = 4 * (r ^ 2 + 2) * depthScaledWeightBound s l m := by
      unfold depthScaledWeightBound
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * auxiliaryDegreeAllowance s l m ≤ k by omega)
  push_cast at hLeK
  have hD0 : (0 : ℝ) ≤ auxiliaryDegreeAllowance s l m := Nat.cast_nonneg _
  have hOneNonneg : ∀ l : Constraint r, (0 : ℝ) ≤ (1 : Constraint r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, hLBound, hXPowEleven, hOneLeZ⟩ := hWeightBound 1 hOneNonneg (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.lossWeight 0 + f.lossWeight 1 = f.lossWeight 2 + 1 := by exact_mod_cast relation_weight_balance2 f
  have hwt : ∀ l : Constraint r, (0 : ℝ) ≤ (lossWeight r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨hWeightLeFour, hMulLe, hWeightAux, hZAux⟩ := hWeightBound (fun l => (lossWeight r l : ℝ)) hwt ((m + 1) * f.lossWeight 2 + 1)
    (by simp only [lossWeight, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [lossWeight, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [lossWeight, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have hWeightClaim : ∀ (ω : Constraint r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ L → CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ (x 1) →
      CoeffWeightBounded2 p (PrimeFieldClosure p) (Constraint r) m ω Λ (e 1) →
      c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * lowWeightTaylorSum p (PrimeFieldClosure p) m P x e ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) ω
        ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have hAnnBound := ArithmeticCore.Gadget.MonicPolynomialData.low_weight_taylor_weight_bound p (PrimeFieldClosure p) (constDepthSucc (Constraint r) m) m ω P x e Λ _ hΛ hω ?_ hAnnihil
    · exact mul_mem_weightAtMost (pow_mem_weight_le hc _) hAnnBound
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, lowWeightTaylorSum p (PrimeFieldClosure p) m P x e =
      wittFrobeniusSubstitution p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.multiplicityExponent s l m * R := by
    by_cases hg : 0 < f.multiplicityExponent s l m
    · have h := exists_factor_frobenius_pow (K := PrimeFieldClosure p) (ι := Constraint r) (m := m) θ f.e
        ((baseMultiplicity m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.multiplicityExponent s l m) hframe
        (positive_exponent_le_base_multiplicity_mul_sub f s l m hg)
      rw [hxDef]
      exact h
    · exact ⟨lowWeightTaylorSum p (PrimeFieldClosure p) m P x e, by rw [show f.multiplicityExponent s l m = 0 by omega, pow_zero, one_mul]⟩
  have hMulEq : c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * lowWeightTaylorSum p (PrimeFieldClosure p) m P x e =
      wittFrobeniusSubstitution p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.multiplicityExponent s l m *
        (c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) 1 (k : ℝ) := by
    have hHouse := hWeightClaim 1 hOneNonneg ((f.e : ℝ) + m + 2) (by positivity) hc1
    have hLBoundFn := hHouse hLBound
    have hPowElevenFn := hLBoundFn hXPowEleven
    have hq3 := hPowElevenFn hOneLeZ
    have h := weight_bound_of_lift_pow_mul (K := PrimeFieldClosure p) (ι := Constraint r) (m := m) (.inr (f, 0)) (f.multiplicityExponent s l m) 1 _ hMulEq hq3
    refine mem_weight_le_of_le h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.multiplicityExponent s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) hQuotNonneg,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hN0Nonneg]
      rw [hX] at h1
      linarith
    linarith
  have hMulMem : c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p)
      (fun l => (lossWeight r l : ℝ)) (((auxiliaryDegreeAllowance s l m + depthScaledWeightBound s l m * f.lossWeight 2 : ℕ) : ℝ) -
        ((f.multiplicityExponent s l m * f.lossWeight 0 : ℕ) : ℝ)) := by
    have h := weight_bound_of_lift_pow_mul (K := PrimeFieldClosure p) (ι := Constraint r) (m := m) (.inr (f, 0)) (f.multiplicityExponent s l m) (fun l => (lossWeight r l : ℝ)) _ hMulEq
      (hWeightClaim _ hwt (((m : ℝ) + 1) * f.lossWeight 2 + 1) (by positivity) hWeightLeFour hMulLe hWeightAux hZAux)
    refine mem_weight_le_of_le h ?_
    simp only [lossWeight, Sum.elim_inr]
    have hsplit : ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.lossWeight 2 : ℝ) / p ^ m) =
        (m + 1) * f.lossWeight 2 * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold depthScaledWeightBound
    push_cast
    have hWtNonneg : (0 : ℝ) ≤ f.lossWeight 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.lossWeight 2 * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.lossWeight 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          auxiliaryDegreeAllowance s l m + (m + 1) * auxiliaryDegreeAllowance s l m * f.lossWeight 2 := by
      have h1 : ((m : ℝ) + 1) * f.lossWeight 2 * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.lossWeight 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.lossWeight 2 * ((((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have hN0LeK : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (auxiliaryDegreeAllowance s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * auxiliaryDegreeAllowance s l m := by nlinarith
    linarith
  have hwCoeffMem : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := hwMem 1 1 zero_le_one hOneNonneg
      (by simpa using CoeffWeightBounded2.wittVariables (p := p) (K := PrimeFieldClosure p) (m := m) hW hOneNonneg (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have hxCoeffMem : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      weightAtMost p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact hLBound
    · exact hXPowEleven
  have hH := translation_remainder_mem_relation_mul (p := p) (ι := Constraint r) (κ := RelationIndex3 r) (m := m) (k := k) RelationIndex3.constraintPolynomial f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) hAnnihil hN0LeK (by positivity) (by positivity) hxCoeffMem hwCoeffMem
  have hScaledErrorMem : c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) *
      (ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (x + e) P - lowWeightTaylorSum p (PrimeFieldClosure p) m P x e) ∈
        truncatedRelationSpace p (m + 1) k RelationIndex3.constraintPolynomial := by
    have h := mul_mem_submodule_mul_weight_at_most2 hH (pow_mem_weight_le hc1 (p ^ m * auxiliaryDegreeAllowance s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => mem_weight_le_of_le hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) hQuotNonneg]
    rw [hX] at h1
    linarith
  unfold InWeightedSpanModuloRelations
  rw [hFrob, mul_assoc, hEvalEq]
  have hEvalMul : c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * (ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (x + e) P - lowWeightTaylorSum p (PrimeFieldClosure p) m P x e) +
        wittFrobeniusSubstitution p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.multiplicityExponent s l m *
          (c ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R) := by
    rw [← hMulEq]
    ring
  rw [hEvalMul]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right hScaledErrorMem
  · refine Submodule.mem_sup_left ?_
    have hPowMem : wittFrobeniusSubstitution p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (X (.inr (f, 0))) ^ f.multiplicityExponent s l m ∈
        Submodule.span (PrimeFieldClosure p) {frobeniusSymbol p (m + 1) (X (.inr (f, 0)) ^ f.multiplicityExponent s l m : MvPolynomial (Constraint r) ℤ)} := by
      rw [int_lift_X_pow_eq_frobenius_lift_pow]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul hPowMem (Submodule.mem_inf.2 ⟨hR1, hMulMem⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end RootConstraintExpansion

end ArithmeticCore.Flat.One
