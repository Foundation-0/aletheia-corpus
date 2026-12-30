module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations
open HCone Hadamard

namespace Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)

theorem b_zero (n : v.T.toNormSys.X) : v.b 0 n = 0 := by
  simpa using v.b_smul 0 0 0 n

theorem dist_nu_le (y y' : Fil 𝔏) : dist (v.nu y) (v.nu y') ≤ dist y y' :=
  (v.nu_ray_laws y y').1.trans (Fil.dist_centered_le₂ v.mass_one y y')

theorem b_nu_sub_le (y y' z z' : Fil 𝔏) :
    v.b y (v.nu z) - v.b y' (v.nu z') ≤ dist y y' * nrm z + nrm y' * dist z z' := by
  have vol : ∀ w, v.vol (v.nu w) = 0 := fun w => (v.nu_ray_laws w w).2.1
  have h₁ := (v.nu_ray_laws y y').2.2.2.2 (v.nu z) Chain.o (vol z) v.vol_o
  have h₂ := (v.nu_ray_laws y' 0).2.2.2.2 (v.nu z) (v.nu z') (vol z) (vol z')
  rw [v.b_o, v.b_o, v.dist_nu_o] at h₁
  rw [v.b_zero, v.b_zero] at h₂
  have e₁ : dist y.ctr y'.ctr * nrm z.ctr ≤ dist y y' * nrm z :=
    mul_le_mul (Fil.dist_centered_le₂ v.mass_one y y') (Fil.norm_centered_le v.mass_one z) (nrm_nonneg _) dist_nonneg
  have e₂ : dist y'.ctr (0 : Fil 𝔏).ctr * dist (v.nu z) (v.nu z') ≤ nrm y' * dist z z' :=
    mul_le_mul (Fil.dist_centered_le₂ v.mass_one y' 0) (v.dist_nu_le z z') dist_nonneg (nrm_nonneg _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end Place

namespace Arith
variable {A : Arith}

theorem gainAt_of_not_dvd {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.gainAt ℓ u y z = 0 := by
  rw [gainAt, h, Nat.cast_zero, ((A.pl ℓ).nu_ray_laws z z).2.2.2.1, Place.b_o, mul_zero]

theorem hasSum_gainAt (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.gainAt ℓ u y z) (A.gain u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.gainAt ℓ 0 y z = 0 := fun ℓ => gainAt_of_not_dvd (padicValInt.zero) y z
    simpa only [gain, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [gain_eq_sum hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    gainAt_of_not_dvd (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem gain_sub_le (u : ℤ) (y y' z z' : A.M.F) :
    A.gain u y z - A.gain u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * nrm z + nrm y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSum_gainAt u y z).sub (hasSum_gainAt u y' z'))
    ((hasSum_log_padicValInt u).mul_right _)
  have h := (A.pl ℓ).b_nu_sub_le y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [nrm_smul, HCone.dist_smul, NNReal.coe_natCast] at h
  rw [gainAt, gainAt, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem gain_zero_left (u : ℤ) (z : A.M.F) : A.gain u 0 z = 0 := by
  simp only [gain, gainAt, Place.b_zero, mul_zero, finsum_zero]

theorem abs_gain_le_nrm (u : ℤ) (y z : A.M.F) : |A.gain u y z| ≤ Real.log |(u : ℝ)| * (nrm y * nrm z) := by
  have h₁ := gain_sub_le u y 0 z z
  have h₂ := gain_sub_le u 0 y z z
  rw [gain_zero_left, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [nrm]; linarith, by rw [nrm]; linarith⟩

theorem abs_gain_mul_pow_sub_le {v' u : ℤ} (hv : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.gain (v' * u ^ r) y z - A.gain u y w| ≤
      Real.log |(v' : ℝ)| * (nrm y * nrm z) + Real.log |(u : ℝ)| * (nrm y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.gainAt ℓ (v' * u ^ r) y z - A.gainAt ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (nrm y * nrm z) +
        Real.log ℓ * padicValInt ℓ u * (nrm y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul hv (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [gainAt, gainAt, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have near : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * nrm z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [HCone.dist_smul, ← mul_smul, dist_ray, dist_comm _ w, nrm]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).b_nu_sub_le y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).b_nu_sub_le y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left near (nrm_nonneg y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (hasSum_gainAt (v' * u ^ r) y z).sub (hasSum_gainAt u y w)
  have bound := ((hasSum_log_padicValInt v').mul_right (nrm y * nrm z)).add
    ((hasSum_log_padicValInt u).mul_right (nrm y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end Arith

end AbcFoundations
