/- Reading edition
Defines codimension profiles and their moments for integer-step filtrations, bounds norm,
centered norm and mean by the radius, and decomposes logarithms over prime divisors.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.G.GridBoundedFiltrations
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.P.PrimeLogValuationSum
import P.Analytic.P.PairedImportBundleE

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open MetricCone ArithmeticModel

theorem sum_Ioc_eq_sum_fin (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def primeDivisors (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_primeDivisors {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ primeDivisors u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem disjoint_primeDivisors {u v : ℕ} (hu : u ≠ 0) (hWitness : v ≠ 0) (h : u.Coprime v) :
    Disjoint (primeDivisors u) (primeDivisors v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((mem_primeDivisors hu).1 hu') ((mem_primeDivisors hWitness).1 hv'))

theorem sum_log_padicVal_eq_log {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ primeDivisors u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (hasSum_log_mul_padicValInt u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((mem_primeDivisors hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : ArithmeticModel}

theorem sum_local_defect_eq {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.valuationPairingSum u y z = ∑ ℓ ∈ primeDivisors u, A.localValuationPairing ℓ u y z :=
  valuationPairing_eq_finite_sum (by exact_mod_cast hu) y z _ fun _ h =>
    (mem_primeDivisors hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem norm_le_of_boundedBy (hz : LocalModels.IsIntegerStep z R) : norm2 z ≤ R :=
  (grid_bounded_one_iff_integer_step.2 hz).bounded2.norm_le_of_boundedBy R.cast_nonneg A.mass.le

theorem norm_truncation_le (hz : LocalModels.IsIntegerStep z R) : norm2 z.center2 ≤ R :=
  (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass z).trans (norm_le_of_boundedBy hz)

theorem abs_degree_le (hz : LocalModels.IsIntegerStep z R) : |z.mean2| ≤ R :=
  (Filtration2.abs_firstMoment_le_norm_of_mass_one (L := A.M.Sub Unit) A.mass z).trans (norm_le_of_boundedBy hz)

def codimProfile (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - FiniteRankModel.size2 (z.step (R - j))

theorem codimProfile_mem_Icc (j : Fin (2 * R)) : codimProfile z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((FiniteRankModel.dim_mono le_top).trans_eq A.mass), sub_le_self _ (FiniteRankModel.dim_nonneg _)⟩

theorem sum_codimProfile (hz : LocalModels.IsIntegerStep z R) : ∑ j, codimProfile z R j = R - z.mean2 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have W := (grid_bounded_one_iff_integer_step.2 hz).bounded2
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [Filtration2.firstMoment_eq_integral_val_step, integral_eq_sum_ceil_grid one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [codimProfile, ← sum_Ioc_eq_sum_fin R fun a => FiniteRankModel.size2 (z.step a), hc, hm, FiniteRankModel.val_eq_dim,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), mass2]
  · simp [W.high a (by simpa using ha), CompleteValuedLattice.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def profileMoment (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), codimProfile z R j * j

theorem profileMoment_nonneg : 0 ≤ profileMoment z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (codimProfile_mem_Icc j).1 (Nat.cast_nonneg _)

theorem profileMoment_le : profileMoment z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (codimProfile_mem_Icc j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem sum_codimProfile_mul_affine (hz : LocalModels.IsIntegerStep z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, codimProfile z R j * f j = α * (R - z.mean2) - β * profileMoment z R := by
  rw [← sum_codimProfile hz, profileMoment, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem eventually_error_le_mul_scale {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    sizeLogCost m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [sizeLogCost]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold sizeLogCost; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end FourPointHeights
end AuxiliaryTheory
