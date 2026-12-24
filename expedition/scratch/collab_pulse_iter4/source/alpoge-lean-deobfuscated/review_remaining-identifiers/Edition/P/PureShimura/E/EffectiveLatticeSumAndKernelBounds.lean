/- Reading edition
States effectively bounded versions of a summation estimate over injective integer
families and of bounded integer left kernel bases for families of integer matrices.
-/

import P.PureShimura.T.TensorSumsAndPairingAnnihilators
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G.I
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U Filter Topology
open W (FrameworkConditions norm2 isIrreducibleDatum)
open NormedSpace (exp)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear)
open scoped N.NilpotentOrbitDegeneration
open Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
end
theorem lattice_tsum_bound : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (e : ℕ) => ∀ (α p : Type) [Fintype p] (ν : ℕ) (f : α → p → ℤ) (β : α → ℝ) (F : α → ℂ) (K : ℝ), Fintype.card p ≤ ν →
    Injective f → 0 ≤ K → (∀ a, 1 ≤ β a ∧ (∀ i, |(f a i : ℝ)| ≤ β a) ∧ ‖F a‖ * β a ^ (2 * ν) ≤ K) → ‖∑' a, F a‖ ≤ K * 2 ^ (e * ν) := by
  obtain ⟨u, u0, us, ub, he⟩ : ∃ u : ℤ → ℝ, (∀ m, 0 ≤ u m) ∧ Summable u ∧ (∀ (m : ℤ) (b : ℝ), 1 ≤ b → |(m : ℝ)| ≤ b → 1 ≤ b ^ 2 * u m) ∧
      ∑' m, u m < 2 ^ 5 := by
    have hBasel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simpa using this
    have hBaselShift : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
      have := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] at this
      convert this using 2 <;> norm_num
    have hu : HasSum (fun m : ℤ => 4 / ((m.natAbs : ℝ) + 1) ^ 2) (4 * (Real.pi ^ 2 / 6) + 4 * (Real.pi ^ 2 / 6 - 1)) := by
      refine HasSum.of_nat_of_neg_add_one ?_ ?_
      · convert hBasel.mul_left 4 using 1
        funext n
        rw [Int.natAbs_natCast, mul_one_div]
      · convert hBaselShift.mul_left 4 using 1
        funext n
        have e : (-((n : ℤ) + 1)).natAbs = n + 1 := by rw [Int.natAbs_neg]; exact Int.natAbs_natCast (n + 1)
        rw [e, mul_one_div, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    refine ⟨_, fun m => by positivity, hu.summable, fun m b hbLe l => ?_, ?_⟩
    · have a : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [a] at l
      have p : (0 : ℝ) < ((m.natAbs : ℝ) + 1) ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ p, one_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
    · rw [hu.tsum_eq]
      nlinarith [Real.pi_le_four, Real.pi_pos]
  refine ⟨5, fun α p _ ν f β F K l bounds_pull K0 h => ?_⟩
  classical
  have p0 : ∀ g : p → ℤ, 0 ≤ ∏ i, u (g i) := fun g => Finset.prod_nonneg fun _ _ => u0 _
  have k : ∀ s : Finset α, ∑ a ∈ s, ∏ i, u (f a i) ≤ 2 ^ (5 * ν) := fun s => by
    rw [← Finset.sum_image (f := fun g => ∏ i, u (g i)) bounds_pull.injOn]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (f · i)) (Finset.image_subset_iff.2
      fun a m => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ m) fun g _ _ => p0 g).trans ?_
    rw [← Finset.prod_univ_sum _ fun _ => u]
    refine (Finset.prod_le_prod₀ (g := fun _ => 2 ^ 5) (fun _ _ => Finset.sum_nonneg fun _ _ => u0 _) fun i _ =>
      (us.sum_le_tsum _ fun _ _ => u0 _).trans he.le).trans ?_
    rw [Finset.prod_const, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ l)
  refine (tsum_of_norm_bounded ((summable_of_sum_le (fun a => p0 _) k).hasSum.mul_left K) fun a => ?_).trans
    (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun a => p0 _) k) K0)
  have := Finset.prod_le_prod₀ (s := .univ) (fun _ _ => zero_le_one) fun i _ => ub _ _ (h a).1 ((h a).2.1 i)
  rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul] at this
  refine (le_mul_of_one_le_right (norm_nonneg _) this).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (le_trans ?_
    (h a).2.2) (p0 _)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h a).1 (Nat.mul_le_mul_left _ l)) (norm_nonneg _)
theorem bounded_kernel_basis_effective (z : IntegralKernelBasisBounds) (ν : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition ν) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (a ι : Type) [Fintype a] (L : ι → Matrix a a ℤ) (B : ℕ), Fintype.card a ≤ ν →
    (∀ e i j, |L e i j| ≤ B) → ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), d ≤ ν ∧ (∀ i j, |W i j| ≤ (B + 2) ^ c) ∧ (∀ e, W * L e = 0) ∧
      Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ ∀ w : a → ℂ, (∀ e, w ᵥ* (L e).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  choose c hHeightEq5 z using fun m => (z m).ex
  obtain ⟨c', hc⟩ := PureShimuraBounds2.WeightedTensor.boundedStepPoints c ν
  refine ⟨c', fun a ι _ L B l h => ?_⟩
  let q := Fintype.equivFin a
  obtain ⟨v, v1, v2, -⟩ := z _ B (Set.range fun (p : ι × a) i => L p.1 (q.symm i) p.2) (Set.forall_mem_range.2 fun p i => h _ _ _)
  obtain ⟨μ, f, bounds_pull, hs, hi⟩ := exists_linearIndependent' ℂ fun j (k : a) => (v j (q k) : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k i => v (f (e k)) (q i), (Nat.card_le_card_of_injective f bounds_pull).trans ((Nat.card_fin _).trans_le l), fun i j =>
    ((v1 _).1 _).trans (pow_le_pow_right₀ (by omega) (hc ⟨_, l, rfl⟩)), fun i => Matrix.ext fun k j => .trans
      (Fintype.sum_equiv q _ _ fun x => by simp [mul_comm]) ((v1 (f (e k))).2 _ ⟨(i, j), rfl⟩),
    vecMul_injective_iff.2 (hi.comp e e.injective), fun w hw => ?_⟩
  suffices h : w ∈ LinearMap.range (Matrix.map (of fun k i => v (f (e k)) (q i)) (Int.castRingHom ℂ)).vecMulLinear from
    h.imp fun _ => Eq.symm
  rw [range_vecMulLinear]
  change w ∈ Submodule.span ℂ (Set.range (((fun j (k : a) => (v j (q k) : ℂ)) ∘ f) ∘ e))
  rw [e.surjective.range_comp, hs]
  have r : ∀ φ : ℂ →ₗ[ℝ] ℝ, (fun k => (φ (w k) : ℂ)) ∈ Submodule.span ℂ (Set.range fun j (k : a) => (v j (q k) : ℂ)) := fun φ => by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (fun i => φ (w (q.symm i))) (Set.forall_mem_range.2 fun p => by
      have := congrArg φ (congrFun (hw p.1) p.2)
      rw [vecMul, dotProduct, map_sum, Pi.zero_apply, map_zero] at this
      refine (Fintype.sum_equiv q.symm _ _ fun i => ?_).trans this
      rw [mul_comm (w _), map_apply, eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, castIntVec_apply]))
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => t j, funext fun k => ?_⟩
    have := congrFun ht (q k)
    rw [q.symm_apply_apply] at this
    simp [← this]
  convert add_mem (r Complex.reLm) (Submodule.smul_mem _ Complex.I (r Complex.imLm)) using 1
  exact funext fun k => (Complex.re_add_im _).symm.trans (congrArg _ (mul_comm _ _))
variable {D : Datum2} {x y h k z : Vec2 D.n ℝ} {p κ : Type} [Fintype κ] [DecidableEq κ]
end PureShimura2.EntrywiseAnalyticAt.G.I
