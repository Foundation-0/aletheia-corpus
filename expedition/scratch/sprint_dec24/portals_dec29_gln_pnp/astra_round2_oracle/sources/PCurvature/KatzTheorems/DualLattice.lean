import PCurvature.KatzTheorems.HigherDerivatives
import PCurvature.KatzTheorems.Defs
namespace PCurvatureTheory.Katz
open Polynomial
open HahnSeries (single)
open scoped LaurentSeries
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {u : K[X]} {B : Matrix ι ι K[X]}

theorem deep_subst {n : ℕ} : Deep n (subst 1 u) ↔ X ^ n ∣ u := by
  rw [X_pow_dvd_iff, subst_one]
  refine ⟨fun h k hk => by simpa using h k (by omega), fun h k hk => ?_⟩
  rw [PowerSeries.coeff_coe]; split_ifs
  exacts [rfl, by simpa using h _ (by omega)]

theorem regular_of_stable (hu : u ≠ 0) (h : ∀ i, ∃ m, Pi.single i 1 ∈ stable (ratio u B) m) : Regular u B := by
  have h0 (a : K[X]) : Deep 0 (subst 1 a) := (deep_subst (n := 0)).2 (by simp)
  let θ (n : ℕ) (i : ι) := (nabla (ratio u B) ^ n) (Pi.single i 1)
  let N : Submodule K[X] (ι → K[X]) :=
    { carrier := {g | ∀ n i, Deep 0 (∑ j, subst 1 (g j) * θ n i j)}
      zero_mem' := by simp [Deep]
      add_mem' := fun h h' n i k hk => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, HahnSeries.coeff_add, h n i k hk, h' n i k hk, add_zero]
      smul_mem' := fun a g h n i => by simpa [Finset.mul_sum, mul_assoc] using (h0 a).mul (h n i) }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, Pi.single i 1 ∈ stable (ratio u B) (-m) := (Filter.eventually_all.2 fun i =>
    have ⟨a, ha⟩ := h i
    (Filter.eventually_ge_atTop a.natAbs).mono fun m hm => stable_mono ha (by omega)).exists
  have hN (g : ι → K[X]) : (X ^ m : K[X]) • g ∈ N := fun n i => .sum fun j =>
    ((deep_subst.2 (dvd_mul_right _ _)).mul (hm i n j)).mono (by omega)
  have rank : Module.finrank K[X] N = Module.finrank K[X] (ι → K[X]) := le_antisymm N.finrank_le <|
    LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.lsmul K[X] _ (X ^ m)).codRestrict N hN)
      fun _ _ e => smul_right_injective _ (pow_ne_zero m X_ne_zero) (congrArg Subtype.val e)
  let b := (Pi.basisFun K[X] ι).map (LinearEquiv.ofFinrankEq _ _ rank.symm)
  obtain ⟨u', e, hu'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd u hu 0
  generalize rootMultiplicity 0 u = a at e
  rw [map_zero, sub_zero] at e hu'
  have step (g : N) : ∃ g' : N, ∀ j, X ^ a * g'.1 j = ∑ l, B j l * g.1 l - u * (X * derivative (g.1 j)) := by
    let γ j := subst 1 u' * (∑ l, ratio u B j l * subst 1 (g.1 l) - euler (subst 1 (g.1 j)))
    have h1 n i : Deep 0 (∑ j, γ j * θ n i j) := by
      have : ∑ j, γ j * θ n i j = subst 1 u' * (∑ j, subst 1 (g.1 j) * θ (n + 1) i j - euler (∑ j, subst 1 (g.1 j) * θ n i j)) := by
        rw [show θ (n + 1) i = nabla (ratio u B) (θ n i) by simp [θ, pow_succ']]
        simp only [γ, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp only [nabla_apply, map_sum, euler_mul, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_comm, mul_left_comm]; ring_nf
      exact this ▸ (h0 u').mul (m := 0) fun k hk => by rw [HahnSeries.coeff_sub, g.2 _ i k hk, (g.2 n i).euler k hk, sub_zero]
    have h2 j : subst 1 (X ^ a) * γ j = subst 1 (∑ l, B j l * g.1 l - u * (X * derivative (g.1 j))) := by
      have := subst_ne_zero 1 hu
      rw [← mul_assoc, ← map_mul, ← e]
      simp [ratio, euler_subst, div_mul_eq_mul_div, ← Finset.sum_div]; field_simp
    have h3 j : X ^ a ∣ ∑ l, B j l * g.1 l - u * (X * derivative (g.1 j)) := by
      rw [← deep_subst, ← h2]
      simpa [θ, Pi.single_apply] using ((deep_subst (K := K) (n := a)).2 dvd_rfl).mul (h1 0 j)
    choose g' hg using h3
    have h4 j : γ j = subst 1 (g' j) := mul_left_cancel₀ (subst_ne_zero 1 (pow_ne_zero a X_ne_zero)) (by rw [h2, hg, map_mul])
    exact ⟨⟨g', fun n i => by simpa only [h4] using h1 n i⟩, fun j => (hg j).symm⟩
  choose D hD using step
  refine ⟨.of fun j i => (b i).1 j, .of fun l i => b.repr (D (b i)) l, u', fun hd => ?_, by rwa [X_dvd_iff] at hu', Matrix.ext fun j i => ?_⟩
  · obtain ⟨c, hc, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    refine hc (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext (funext fun j => ?_))))
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hd j
  have : ∑ l, (b l).1 j * b.repr (D (b i)) l = (D (b i)).1 j := by
    conv_rhs => rw [← b.sum_repr (D (b i))]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, this]
  linear_combination u' * hD (b i) j + (D (b i)).1 j * e

end PCurvatureTheory.Katz
