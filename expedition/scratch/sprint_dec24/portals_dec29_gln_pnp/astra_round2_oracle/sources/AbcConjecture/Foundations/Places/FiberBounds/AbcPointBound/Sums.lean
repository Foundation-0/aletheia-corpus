module

public import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Places.FiltrationHeights.Mesh
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open HCone Arith

theorem sum_levels (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def primes (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_primes {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ primes u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem disjoint_primes {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (h : u.Coprime v) : Disjoint (primes u) (primes v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((mem_primes hu).1 h₁) ((mem_primes hv).1 h₂))

theorem sum_primes_log {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ primes u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := hasSum_log_padicValInt u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((mem_primes hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : Arith}

theorem gain_eq {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.gain u y z = ∑ ℓ ∈ primes u, A.gainAt ℓ u y z :=
  gain_eq_sum (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (mem_primes hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem nrm_le (hz : HarderNarasimhan.IsIntegerLabel z R) : nrm z ≤ R :=
  (mesh_iff_intLab.2 hz).within.nrm_le R.cast_nonneg A.mass.le

theorem norm_centering_le (hz : HarderNarasimhan.IsIntegerLabel z R) : nrm z.ctr ≤ R :=
  (Fil.norm_centered_le (L := A.M.Sub Unit) A.mass z).trans (nrm_le hz)

theorem abs_mean_le (hz : HarderNarasimhan.IsIntegerLabel z R) : |z.mean| ≤ R :=
  (Fil.abs_mean_le_nrm (L := A.M.Sub Unit) A.mass z).trans (nrm_le hz)

def stepColength (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - FiniteLengthSystem.lg (z.step (R - j))

theorem colg_mem_Icc (j : Fin (2 * R)) : stepColength z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((FiniteLengthSystem.length_mono₂ le_top).trans_eq A.mass), sub_le_self _ (FiniteLengthSystem.length_nonneg₃ _)⟩

theorem sum_stepColength (hz : HarderNarasimhan.IsIntegerLabel z R) : ∑ j, stepColength z R j = R - z.mean := by
  have h := hz.mean_eq
  rw [← Fin.sum_univ_eq_sum_range fun i => FiniteLengthSystem.lg (z.step (R - i)), A.mass] at h
  simp only [stepColength, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def colengthMoment (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), stepColength z R j * j

theorem zero_le_mom : 0 ≤ colengthMoment z R := Finset.sum_nonneg fun j _ => mul_nonneg (colg_mem_Icc j).1 (Nat.cast_nonneg _)

theorem colengthMoment_le : colengthMoment z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (colg_mem_Icc j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem sum_colg_mul_affine (hz : HarderNarasimhan.IsIntegerLabel z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, stepColength z R j * f j = α * (R - z.mean) - β * colengthMoment z R := by
  rw [← sum_stepColength hz, colengthMoment, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem margin_le_of_le_eight_mul_sq {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : mg m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (margin_mono₂ h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [mg]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end AbcPoint
end AbcFoundations
