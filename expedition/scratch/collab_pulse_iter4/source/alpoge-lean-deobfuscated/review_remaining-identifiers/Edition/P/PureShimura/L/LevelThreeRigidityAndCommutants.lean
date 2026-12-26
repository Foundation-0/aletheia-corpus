/- Reading edition
Shows that lattice-preserving maps congruent to the identity modulo three and of finite
order are trivial, deduces commutant stability under powers, and defines a level-three
subgroup preserving the Lie structure.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix

section AuxBounds2
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem pow_preserves_lattice (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem pow_congr_three_lattice (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem map_smul_sub_smul (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem int_smul_mem (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem fixes_lattice_of_pow_coprime_three (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (hPowFix : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have hOrbitDiffSumZero : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, hPowFix x hx, sub_self]
      have hIterateDiffSplit : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have hIterateDiffRescale : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have hScaledIterateDiffMem : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [hIterateDiffRescale j, map_smul_sub_smul, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (pow_congr_three_lattice Λ f hf h1 j x hx)
      have hKSmulDiffEqNegSum : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => hIterateDiffSplit j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at hOrbitDiffSumZero
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left hOrbitDiffSumZero
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [hKSmulDiffEqNegSum, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => hScaledIterateDiffMem j)
      have hScaledDiffMem : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (int_smul_mem Λ a m1) (int_smul_mem Λ b hScaledDiffMem)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem fixes_lattice_of_cube (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have hCubeDiffExpansion : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have hThreeSmulInv : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have hThirdDiffMem : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have hThirdMem : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ hThirdDiffMem
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at hThirdDiffMem hThirdMem
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at hThirdMem
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact hThreeSmulInv _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact hThreeSmulInv _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, map_smul_sub_smul]
      have GeometricPointStabilizers : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, map_smul_sub_smul, a2, map_smul_sub_smul]
      have z := hCubeDiffExpansion x
      rw [GeometricPointStabilizers, E2, a1, h3 x hx, sub_self] at z
      have hWEqNegDiffSubDiff : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, hWEqNegDiffSubDiff, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w hThirdDiffMem)) (ih w' hThirdMem)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem fixes_lattice_of_finite_order (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact fixes_lattice_of_pow_coprime_three Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have hCubeInduction := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (pow_preserves_lattice Λ f hf 3) (pow_congr_three_lattice Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact fixes_lattice_of_cube Λ f sep hf h1 hCubeInduction
end AuxBounds2

section Mat
variable {n : ℕ}

def sandwichMap (A A' : SquareMatrix n ℚ) : SquareMatrix n ℚ →ₗ[ℚ] SquareMatrix n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem sandwich_map_apply (A A' Y : SquareMatrix n ℚ) : sandwichMap A A' Y = A * (Y * A') := rfl

theorem sandwich_map_pow_apply (A A' Y : SquareMatrix n ℚ) (j : ℕ) : (sandwichMap A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (sandwichMap A A') j, Module.End.mul_apply, ih, sandwich_map_apply, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def integralCommutant (H : SquareMatrix n ℚ) : AddSubgroup (SquareMatrix n ℚ) where
  carrier := {Y | (∃ Z : SquareMatrix n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem eq_zero_of_three_divisible (H Y : SquareMatrix n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ integralCommutant H) : Y = 0 := by
  ext i j
  obtain ⟨⟨integralLift, hIntegralLiftEq⟩, -⟩ := h 0
  have e0 : Y i j = (integralLift i j : ℚ) := by simpa using congrFun₂ hIntegralLiftEq i j
  obtain ⟨⟨Z, hScaledLiftEq⟩, -⟩ := h (integralLift i j).natAbs
  have e1 : ((3 : ℚ) ^ (integralLift i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ hScaledLiftEq i j
  have h3 : ((3 : ℚ) ^ (integralLift i j).natAbs) ≠ 0 := by positivity
  have e2 : ((integralLift i j : ℤ) : ℚ) = (3 : ℚ) ^ (integralLift i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (integralLift i j).natAbs) ∣ integralLift i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem commute_of_commute_pow_congr_three (g g' b : SquareMatrix n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : SquareMatrix n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : SquareMatrix n ℤ →+* SquareMatrix n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have hRhoMulInv : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have hRhoInvMul : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have hRhoCongruence : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have hRhoCommuteInv : Commute (ρ g) (ρ g') := hRhoMulInv.trans hRhoInvMul.symm
  have hRhoCommutePow : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have hCommPow : Commute (ρ g') (ρ g ^ m) := hRhoCommuteInv.symm.pow_right m
  have hf : ∀ Y ∈ integralCommutant (ρ g ^ m), sandwichMap (ρ g) (ρ g') Y ∈ integralCommutant (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [sandwich_map_apply, map_mul, map_mul]⟩, hRhoCommutePow.mul_left ((show Commute (ρ Z) _ from hY).mul_left hCommPow)⟩
  have hrel : ∀ Y ∈ integralCommutant (ρ g ^ m), (3 : ℚ)⁻¹ • (sandwichMap (ρ g) (ρ g') Y - Y) ∈ integralCommutant (ρ g ^ m) := by
    intro Y hYMem
    obtain ⟨⟨Z, rfl⟩, hY⟩ := hYMem
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), hRhoMulInv, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [hRhoCongruence]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have hScaledConjugationDiff : (3 : ℚ)⁻¹ • (sandwichMap (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [sandwich_map_apply, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, hScaledConjugationDiff⟩, ?_⟩
    have c1 : Commute (sandwichMap (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ integralCommutant (ρ g ^ m), (sandwichMap (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← hRhoCommuteInv.mul_pow, hRhoMulInv, one_pow]
    rw [sandwich_map_pow_apply, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := fixes_lattice_of_finite_order (integralCommutant (ρ g ^ m)) (eq_zero_of_three_divisible _) m hm (sandwichMap (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have hDCastNonzero : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ integralCommutant (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have hDenDvdD : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hDenDvdD]
  have fx := fix _ hW
  rw [sandwich_map_apply] at fx
  have hScaledXCommutes : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hRhoInvMul, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at hScaledXCommutes
  exact (smul_right_injective _ hDCastNonzero hScaledXCommutes).symm

theorem dual_rat_mul (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem map_dual_cast_mul (φ : Module.Dual ℚ ℂ) (P : SquareMatrix n ℚ) (e : SquareMatrix n ℂ) : (SubdataAndModularForms.hMem8 P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, SubdataAndModularForms.hMem8, map_sum, dual_rat_mul]

theorem map_dual_mul_cast (φ : Module.Dual ℚ ℂ) (P : SquareMatrix n ℚ) (e : SquareMatrix n ℂ) : (e * SubdataAndModularForms.hMem8 P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, SubdataAndModularForms.hMem8, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, dual_rat_mul, mul_comm]

theorem eq_zero_of_dual_maps_zero (M : SquareMatrix n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem commute_of_commute_pow_complex (A : SquareMatrix n ℚ) (m : ℕ) (hA : ∀ X : SquareMatrix n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : SquareMatrix n ℂ) (he : e * SubdataAndModularForms.hMem8 (A ^ m) = SubdataAndModularForms.hMem8 (A ^ m) * e) : e * SubdataAndModularForms.hMem8 A = SubdataAndModularForms.hMem8 A * e := by
  refine sub_eq_zero.1 (eq_zero_of_dual_maps_zero _ fun φ => ?_)
  have h := congrArg (fun M : SquareMatrix n ℂ => M.map φ) he
  simp only [map_dual_cast_mul, map_dual_mul_cast] at h
  have : (e * SubdataAndModularForms.hMem8 A - SubdataAndModularForms.hMem8 A * e).map φ = (e * SubdataAndModularForms.hMem8 A).map φ - (SubdataAndModularForms.hMem8 A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, map_dual_cast_mul, map_dual_mul_cast, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : LieLattice2 n} {S : Submodule ℂ (Vec2 n ℂ)} {e G G' : SquareMatrix n ℂ}

theorem killing_form_invariant_of_hom (hH : PureShimura2.L.harm L G) (h : G * G' = 1) (x y : Vec2 n ℂ) :
    PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L (G *ᵥ x) (G *ᵥ y) = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L x y := by
  have k := hH.killingMatrix2 h
  calc PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * killingMatrix2 L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L x y := by rw [k]

theorem inv_preserves_subspace (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : Vec2 n ℂ) = G *ᵥ (y : Vec2 n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : Vec2 n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem rest_index_conj (hf : PureShimura2.GeometricPointStabilizers.R.RestIndex L S e) (hH : PureShimura2.L.harm L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : PureShimura2.GeometricPointStabilizers.R.RestIndex L S (G * e * G') := by
  have hInverseCondition : PureShimura2.L.harm L G' := hH.inv2 h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have hLeftInverseMulVec : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ PureShimura2.GeometricPointStabilizers.R.monoElt L a b = PureShimura2.GeometricPointStabilizers.R.monoElt L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.monoElt a b
  have hb' : ∀ a b, G' *ᵥ PureShimura2.GeometricPointStabilizers.R.monoElt L a b = PureShimura2.GeometricPointStabilizers.R.monoElt L (G' *ᵥ a) (G' *ᵥ b) := fun a b => hInverseCondition.monoElt a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v hWitness => by
    have := congrArg (G' *ᵥ ·) hWitness; simp only [ev, hLeftInverseMulVec] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L ((G * e * G') *ᵥ a) b = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := killing_form_invariant_of_hom hH h _ _
      _ = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.haStep _ _
      _ = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (killing_form_invariant_of_hom hH h _ _).symm
      _ = PureShimura2.GeometricPointStabilizers.R.bounded_generated_field_properties L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b hb2
    have fb := fix b hb2
    rw [ev, hb', hf.defectIdeal _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc hMem61 => by
        show G *ᵥ PureShimura2.GeometricPointStabilizers.R.monoElt L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, hLeftInverseMulVec, hMem61]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def levelThreeAutSubgroup (D : Datum2) : Subgroup (IntGL D.n) where
  carrier := {γ | PureShimura2.L.harm D.L (PureShimura2.L.hgZero2 ℂ γ) ∧ sameValueAt 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [PureShimura2.L.cast_integral_matrix_mul]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [PureShimura2.L.cast_integral_matrix_one]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.inv2 (PureShimura2.L.cast_integral_matrix_inv_products γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem principal_three_le_aut_subgroup (D : Datum2) : D.level2 3 ≤ levelThreeAutSubgroup D := by
  unfold Datum2.level2
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => PureShimura2.L.cast_matrix_intertwines_ad hγ.1 x, hγ.2⟩

section Main
open PureShimura2.L PureShimura2.LT PureShimura2.E.Estimates31

theorem DiagonalTorsionFromInverse (minLie : F.MinimalLieDomainProperties) : BoundedDiagonalTorsion := by
  intro D U y h
  have s := PureShimura2.GeometricPointStabilizers.R.semisimple_commutantSpan minLie h
  obtain ⟨T, -, a1, -⟩ := s.exists_scaled_trace_projection
  refine ⟨PureShimura2.GeometricPointStabilizers.R.commutantSpan_preserves_flat h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [Datum2.lieCenter, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (PureShimura2.GeometricPointStabilizers.R.le_commutantSpan hx)
    · intro b hb
      simp only [Datum2.lieCenter, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : PureShimura2.GeometricPointStabilizers.toFamily2 D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := PureShimura2.GeometricPointStabilizers.R.toFamily_le_iff.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mem_centralizer_iff3.1 hω,
          ← Matrix.mulVec_mulVec, ad_mul_vec_antisymm, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [ad_mul_vec_antisymm, hx', neg_zero]
  have f := PureShimura2.GeometricPointStabilizers.R.localRelation_iff_minimalProjector.1 he
  have hFixedMem : ∀ a, e *ᵥ a = a → a ∈ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, PureShimura2.GeometricPointStabilizers.R.transpose_killing_comm_iff.2 f.haStep, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ hGammaCond => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.mul_eq_smul_one_of_reverse s (s.sub a (hFixedMem a ha)) x).symm
  · by_contra hNonzero
    push Not at hNonzero
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.eq_zero_of_bracket_zero_on_range s hx fun b hb => by
      have := congrArg (· *ᵥ x) (hNonzero b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.hIdem4 c
      exact f.min V (fun a ha c hc hMem61 => by rw [f.act2 s (s.sub a ha) hMem61]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : SquareMatrix D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => PureShimura2.GeometricPointStabilizers.R.ringEquiv_mem_complexSpan τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U), PureShimura2.GeometricPointStabilizers.R.monoElt D.L a b ∈ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U) := fun b hb => by
      have ha' := ha
      simp only [PureShimura2.GeometricPointStabilizers.lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [ad_mul_vec_antisymm]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.mul_eq_smul_one_of_reverse s N x).symm
  · obtain ⟨z, -, hz⟩ := f.lieCenter s (ω := SubdataAndModularForms.hMem8 ω) (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 hω)) (PureShimura2.GeometricPointStabilizers.R.complex_commutant_preserves_span (mem_centralizer_iff3.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.jet_block_map_eq_top s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨conjugator, hcg⟩ := principal_three_le_aut_subgroup D hγ
    have hG : SubdataAndModularForms.hMem8 (Transfer4.queryKey γ.1) = hgZero2 ℂ γ := by ext i j; simp [SubdataAndModularForms.hMem8, Transfer4.queryKey]
    have gi := cast_integral_matrix_inv_products (R := ℂ) γ
    have hS : ∀ a ∈ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U), hgZero2 ℂ γ *ᵥ a ∈ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U) :=
      PureShimura2.GeometricPointStabilizers.R.conj_mem_degreeBlock fun a ha => by rw [← hG, PureShimura2.GeometricPointStabilizers.R.complexMatrix_mulVec_ratToComplex]; exact PureShimura2.GeometricPointStabilizers.R.mem_degreeBlock2 (hGammaCond a ha)
    have hS' := inv_preserves_subspace hS gi.2
    have it : ∀ j : ℕ, PureShimura2.GeometricPointStabilizers.R.RestIndex D.L (degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U)) (hgZero2 ℂ γ ^ j * e * hgZero2 ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := rest_index_conj ih conjugator gi.1 gi.2 hS hS'
        rwa [show hgZero2 ℂ γ * (hgZero2 ℂ γ ^ j * e * hgZero2 ℂ γ⁻¹ ^ j) * hgZero2 ℂ γ⁻¹ =
          hgZero2 ℂ γ ^ (j + 1) * e * hgZero2 ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (hgZero2 ℂ γ), pow_succ (hgZero2 ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := hgZero2 ℂ γ with hGEq2
    set G' := hgZero2 ℂ γ⁻¹ with hDegreeEq9
    have hc : Commute G' G := gi.2.trans gi.1.symm
    have key : ∀ i m, G ^ i * e * G' ^ i = G ^ (i + m) * e * G' ^ (i + m) → e * G ^ m = G ^ m * e := by
      intro i m hm
      have c1 : G' ^ i * G ^ i = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have c2 : G' ^ m * G ^ m = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have e1 : e = G ^ m * e * G' ^ m := by
        have := congrArg (fun X => G' ^ i * X * G ^ i) hm
        rw [show G' ^ i * (G ^ i * e * G' ^ i) * G ^ i = (G' ^ i * G ^ i) * e * (G' ^ i * G ^ i) by
              simp only [Matrix.mul_assoc],
            show G' ^ i * (G ^ (i + m) * e * G' ^ (i + m)) * G ^ i =
              (G' ^ i * G ^ i) * G ^ m * e * G' ^ m * (G' ^ i * G ^ i) by
              rw [pow_add, add_comm i m, pow_add]; simp only [Matrix.mul_assoc],
            c1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      calc e * G ^ m = (G ^ m * e * G' ^ m) * G ^ m := by rw [← e1]
        _ = G ^ m * e * (G' ^ m * G ^ m) := by simp only [Matrix.mul_assoc]
        _ = G ^ m * e := by rw [c2, Matrix.mul_one]
    let u : ℕ → T := fun j => ⟨G ^ j * e * G' ^ j, (a1 _).2 (it j)⟩
    obtain ⟨i, j, hij, hMapEq28⟩ := Finite.exists_ne_map_eq_of_infinite u
    have hWitness : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val hMapEq28
    obtain ⟨m, hm0, hCommutePow⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact hWitness)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact hWitness.symm)⟩
    have hEntriesDivThree : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using hEntriesDivThree
    have hComplexMatrixPow : SubdataAndModularForms.hMem8 (Transfer4.queryKey γ.1 ^ m) = SubdataAndModularForms.hMem8 (Transfer4.queryKey γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := commute_of_commute_pow_complex (Transfer4.queryKey γ.1) m (fun X hX => commute_of_commute_pow_congr_three γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [hComplexMatrixPow, hG]; exact hCommutePow)
    rw [hG] at this ⊢
    exact this.symm
end Main

end PureShimura2.EffectiveLieBound
