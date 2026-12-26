/- Reading edition
Shows that a rational subspace spanned by integer vectors with a property admits at most n
independent such vectors spanning it, and uses this to establish the reduction stabilizer
bound.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.PureShimura.A.AffineSubstitutionAndCauchyEstimates
import P.PureShimura.I.IntegralVectorPairingBounds
import P.PureShimura.B.BoundedDomainChartGrowth

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces

theorem right_independent_of_basis_change {n : ℕ} {V : RationalSubspace n} (p : Vec2 n ℤ → Prop) (h : V ≤ Submodule.span ℚ (matrixCentralizer '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → Vec2 n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => matrixCentralizer (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => matrixCentralizer (g l)) := by
  obtain ⟨f, f1, f2, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (matrixCentralizer '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => matrixCentralizer (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, hSpanEq, h.trans f2.ge⟩

open Polynomial in
theorem main3 : reductionStabilizerBound := fun D => by
  obtain ⟨t₀, h0⟩ := DomainOrbitGeometry.exists_point5 D
  obtain ⟨c₁, pj⟩ := consequence_of_common_and_shared t₀
  obtain ⟨A, -, hA⟩ := FunctionalTranscendence.BoundedDomainChart.exists_biadditive_polarization (toBilin' (killingMatrix2 D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := exists_eval_le_pow ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp hSpec ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace hSpec := hSpec.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp hSpec ⊢
  obtain ⟨l, w, hOneLeL, hWidthBound, hDistBound, hWeights⟩ := pj V y Y h sp
  obtain ⟨m, g, hDimBound, g1, -, g2⟩ := right_independent_of_basis_change (fun a => matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ Y) (indicator2 sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, hZEq⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← hZEq] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) hWidthBound)))
  obtain ⟨ν, n1, hNuSpec⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • matrixCentralizer w + ∑ l, (ν l : ℚ) • matrixCentralizer (g l)) P ≠ 0 := by
    by_contra! z
    have := eq_zero_of_vanish_on_grid3 _ _ hSpec z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : Vec2 D.n ℤ, ∑ l, (ν l : ℚ) • matrixCentralizer (g l) = matrixCentralizer s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [matrixCentralizer, Finset.sum_apply], fun i =>
      (rowSchedule (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (hZEq ▸ Nat.mul_le_mul_right _ hDimBound))⟩
  have hsMemV : matrixCentralizer s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at hNuSpec
  have e : ∀ (k : ℤ) (u : Vec2 D.n ℤ), matrixCentralizer (k • u + s) = (k : ℚ) • matrixCentralizer u + matrixCentralizer s := fun k u => funext fun i => by simp [matrixCentralizer]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -bounded_generated_field_properties D (countable_algebraicClosure_rat (matrixCentralizer (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : countable_algebraicClosure_rat (matrixCentralizer (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • countable_algebraicClosure_rat (matrixCentralizer t₀) + countable_algebraicClosure_rat (matrixCentralizer s) :=
      funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]
    have hAAtS := hA (countable_algebraicClosure_rat (matrixCentralizer s)) x
    have hNormSLeZ : ‖countable_algebraicClosure_rat (matrixCentralizer s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast]; exact_mod_cast s2 i
    have hNormProductLe := mul_le_mul_of_nonneg_right (mul_le_mul hK hNormSLeZ (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have hNormXBound := h0 x hx
    have hScaledNormBound := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast hOneLeL : (1 : ℝ) ≤ l) hNormXBound (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at hAAtS
    rw [bounded_generated_field_properties] at hScaledNormBound
    rw [e', bounded_generated_field_properties, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (countable_algebraicClosure_rat (matrixCentralizer s) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, hxSpec⟩ := exists_point3 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ hWidthBound) hsMemV) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, hDistBound x hx, smul_zero]
  · refine ⟨_, x, x1, hxSpec, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (hWeights i) (Int.natCast_nonneg _)

end PureShimura2.GeometricPointStabilizers.bigN
