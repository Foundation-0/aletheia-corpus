import PCurvature.Basic.Tame.LocalFundamentalMatrix
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Valuation.ValuationRing

noncomputable section
namespace PCurvatureTheory.Tameness
open Polynomial Matrix
open scoped PowerSeries
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

def Lau (K : Type*) [Field K] := FractionRing K⟦X⟧

instance : Field (Lau K) := inferInstanceAs (Field (FractionRing K⟦X⟧))
instance : Algebra K⟦X⟧ (Lau K) := inferInstanceAs (Algebra K⟦X⟧ (FractionRing K⟦X⟧))
instance : IsFractionRing K⟦X⟧ (Lau K) := inferInstanceAs (IsFractionRing K⟦X⟧ (FractionRing K⟦X⟧))
instance : Algebra K (Lau K) := ((algebraMap K⟦X⟧ (Lau K)).comp (algebraMap K K⟦X⟧)).toAlgebra
instance : IsScalarTower K K⟦X⟧ (Lau K) := .of_algebraMap_eq' rfl
instance : CharZero (Lau K) := (RingHom.charZero_iff (algebraMap K (Lau K)).injective).1 inferInstance

def emb : K⟦X⟧ →ₐ[K] Lau K := IsScalarTower.toAlgHom K _ _

theorem emb_injective : Function.Injective (emb (K := K)) := IsFractionRing.injective K⟦X⟧ (Lau K)

@[simp] theorem emb_eq_zero {a : K⟦X⟧} : emb a = 0 ↔ a = 0 := map_eq_zero_iff _ emb_injective

def t : Lau K := emb PowerSeries.X

@[simp] theorem emb_X : emb (PowerSeries.X : K⟦X⟧) = t := rfl

@[simp] theorem emb_C (a : K) : emb (PowerSeries.C a) = algebraMap K _ a := emb.commutes a

theorem emb_rat (e : ℚ) : emb (algebraMap ℚ K⟦X⟧ e) = e := eq_ratCast (emb.toRingHom.comp (algebraMap ℚ K⟦X⟧)) e

theorem emb_coe (p : K[X]) : emb (p : K⟦X⟧) = aeval t p := by
  induction p using Polynomial.induction_on <;> simp_all

theorem t_ne_zero : (t : Lau K) ≠ 0 := emb_eq_zero.not.2 PowerSeries.X_ne_zero

theorem exists_theta : ∃ θ : Derivation K (Lau K) (Lau K), ∀ a, θ (emb a) = t * emb (PowerSeries.derivative a) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Lau K) (nonZeroDivisors K⟦X⟧)
  let D : Derivation K K⟦X⟧ (Lau K) := (Algebra.linearMap K⟦X⟧ (Lau K)).compDer PowerSeries.derivative
  refine ⟨(t : Lau K) • ((D.liftKaehlerDifferential.liftBaseChange (Lau K)).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K K⟦X⟧ (Lau K)).symm.toLinearMap).compDer (KaehlerDifferential.D K _), fun a => ?_⟩
  simp [emb, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, D]

def θ : Derivation K (Lau K) (Lau K) := exists_theta.choose

theorem theta_emb (a : K⟦X⟧) : θ (emb a) = t * emb (PowerSeries.derivative a) := exists_theta.choose_spec a

@[simp] theorem theta_t : θ (t : Lau K) = t := by simpa using theta_emb (PowerSeries.X : K⟦X⟧)

theorem exists_unit {a : K⟦X⟧} (h : a ≠ 0) : ∃ (m : ℕ) (v : K⟦X⟧), IsUnit v ∧ a = PowerSeries.X ^ m * v :=
  ⟨_, _, PowerSeries.isUnit_divided_by_X_pow_order h, PowerSeries.X_pow_order_mul_divXPowOrder.symm⟩

theorem theta_pow (m : ℕ) : θ ((t : Lau K) ^ m) = (m : Lau K) * t ^ m := by
  cases m <;> simp [Derivation.leibniz_pow]
  exact .inl (pow_succ _ _).symm

theorem exists_subst {g : K⟦X⟧} (hg : g ≠ 0) (h0 : PowerSeries.constantCoeff g = 0) :
    ∃ σ : Lau K →ₐ[K] Lau K, σ t = emb g ∧ ∀ x, θ (σ x) = θ (emb g) / emb g * σ (θ x) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hi : Function.Injective (emb.comp (PowerSeries.substAlgHom hs : K⟦X⟧ →ₐ[K] K⟦X⟧)) := by
    refine (injective_iff_map_eq_zero _).2 fun a => not_imp_not.1 fun ha => ?_
    obtain ⟨m, v, hv, rfl⟩ := exists_unit ha
    rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (by simpa [PowerSeries.substAlgHom_X] using hg)) (hv.map _).ne_zero
  obtain ⟨σ, hσ⟩ : ∃ σ : Lau K →ₐ[K] Lau K, ∀ a : K⟦X⟧, σ (emb a) = emb (a.subst g) :=
    ⟨IsFractionRing.liftAlgHom hi, fun a => by
      rw [← PowerSeries.coe_substAlgHom hs]; exact IsFractionRing.lift_algebraMap (K := Lau K) hi a⟩
  have ht : σ t = emb g := by rw [t, hσ, PowerSeries.subst_X hs]
  have hg' : emb g ≠ 0 := by simpa
  have h (a : K⟦X⟧) : θ (σ (emb a)) = θ (emb g) / emb g * σ (θ (emb a)) := by
    simp only [hσ, theta_emb, PowerSeries.derivative_subst hs, map_mul, ht]
    field_simp
  refine ⟨σ, ht, fun x => ?_⟩
  obtain ⟨a, b, -, rfl⟩ : ∃ a b, _ ∧ emb a / emb b = x := IsFractionRing.div_surjective (A := K⟦X⟧) x
  simp only [map_div₀, Derivation.leibniz_div, h, smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  ring

theorem exists_powers {g : K⟦X⟧} (hg : g ≠ 0) : ∃ m : ℚ, ∀ e : ℚ, ∃ w : Lau K, w ≠ 0 ∧ θ w = e * (θ (emb g) / emb g - (m : Lau K)) * w := by
  obtain ⟨m, v, hv, rfl⟩ := exists_unit hg
  obtain ⟨r, hr⟩ : v ∣ PowerSeries.derivative v := hv.dvd
  refine ⟨m, fun e => ?_⟩
  obtain ⟨Y, hY, h0⟩ := Fund.exists_solution (.of fun _ _ : Unit => algebraMap ℚ K⟦X⟧ e * r)
  have h1 : PowerSeries.derivative (Y () ()) = algebraMap ℚ K⟦X⟧ e * r * Y () () := by simpa [mul_apply] using congrFun₂ hY () ()
  refine ⟨emb (Y () ()), emb_eq_zero.not.2 fun h => by simpa [h] using congrFun₂ h0 () (), ?_⟩
  have := t_ne_zero (K := K)
  have := (hv.map emb).ne_zero
  simp only [map_mul, map_pow, emb_X, Derivation.leibniz, theta_pow, theta_emb, h1, hr, emb_rat, smul_eq_mul, Rat.cast_natCast]
  field_simp
  ring

theorem exists_subst_loc (S : Sys K ι) {g : K⟦X⟧} (hg : g ≠ 0) (h0 : PowerSeries.constantCoeff g = 0) :
    ∃ σ : Lau K →ₐ[K] Lau K, σ t = emb g ∧ ∀ x, Loc θ (pull θ S x) → Loc θ (pull θ S (σ x)) := by
  obtain ⟨σ, ht, hσ⟩ := exists_subst hg h0
  obtain ⟨m, hm⟩ := exists_powers hg
  refine ⟨σ, ht, fun x h => ?_⟩
  convert h.subst σ.toRingHom hσ hm using 1
  ext i j
  simp [pull_apply, hσ, aeval_algHom_apply]
  ring

theorem puiseux_iff {u : K[X]} (hu : u ≠ 0) (B : Matrix ι ι K[X]) :
    Puiseux u B ↔ Loc θ ((aeval (t : Lau K) u)⁻¹ • B.map (aeval (t : Lau K))) := by
  have hu' : aeval (t : Lau K) u ≠ 0 := by simpa [← emb_coe] using hu
  have hd (H : Matrix ι ι K⟦X⟧) : (H.map emb).det = emb H.det := ((emb (K := K)).toRingHom.map_det H).symm
  have key : Puiseux u B ↔ ∃ (H : Matrix ι ι K⟦X⟧) (e : ι → ℚ), (H.map emb).det ≠ 0 ∧
      ∀ i j, θ (H.map emb i j) + H.map emb i j * e j = ((aeval (t : Lau K) u)⁻¹ • B.map (aeval (t : Lau K)) * H.map emb) i j := by
    refine exists₂_congr fun H e => and_congr (by simp [hd]) (Matrix.ext_iff.symm.trans (forall₂_congr fun i j => ?_))
    rw [← emb_injective.eq_iff]
    simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply, mul_diagonal, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hu']
    simp only [mul_apply, map_apply, map_sum, map_mul, map_add, emb_coe, emb_rat, emb_X, theta_emb]
  rw [key, loc_iff]
  refine ⟨fun ⟨H, h⟩ => ⟨_, h⟩, fun ⟨H, e, hH, h⟩ => ?_⟩
  obtain ⟨m, G, hG⟩ : ∃ (m : ℕ) (G : Matrix ι ι K⟦X⟧), G.map emb = (t : Lau K) ^ m • H := by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K⟦X⟧) fun ij : ι × ι => H ij.1 ij.2
    choose G hG using hd
    obtain ⟨m, v, hv, hd⟩ := exists_unit (nonZeroDivisors.ne_zero d.2)
    obtain ⟨w, hw⟩ := hv.exists_left_inv
    refine ⟨m, .of fun i j => w * G (i, j), Matrix.ext fun i j => ?_⟩
    have h1 : emb (G (i, j)) = emb d.1 * H i j := (hG (i, j)).trans (Algebra.smul_def _ _)
    have h2 := congrArg emb hw
    simp only [map_apply, of_apply, map_mul, h1, hd, map_pow, emb_X, Matrix.smul_apply, smul_eq_mul, map_one] at h2 ⊢
    linear_combination t ^ m * H i j * h2
  refine ⟨G, fun i => e i - m, by simp [hG, hH, t_ne_zero], fun i j => ?_⟩
  simp only [hG, Matrix.mul_smul, Matrix.smul_apply, ← h, smul_eq_mul, Derivation.leibniz, theta_pow]
  push_cast
  ring

theorem puiseux_taylor (S : Sys K ι) (s : K) :
    Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a) ↔ Loc θ (pull θ S (t + algebraMap K (Lau K) s)) := by
  rw [puiseux_iff (by simpa using S.q_ne_zero)]
  refine iff_of_eq (congrArg _ (Matrix.ext fun i j => ?_))
  simp [pull_apply, taylor_apply, aeval_comp]
  ring

theorem puiseux_reflect (S : Sys K ι) :
    Puiseux (reflect S.deg S.q) (S.A.map fun a => -reflect S.deg (X * a)) ↔ Loc θ (pull θ S (t : Lau K)⁻¹) := by
  have ht := t_ne_zero (K := K)
  have h (p : K[X]) (hp : p.natDegree ≤ S.deg) : aeval (t : Lau K) (reflect S.deg p) = t ^ S.deg * aeval t⁻¹ p := by
    let _ := invertibleOfNonzero (inv_ne_zero ht)
    rw [aeval_def, aeval_def, ← eval₂_reflect_mul_pow _ t⁻¹ _ p hp, invOf_eq_inv, inv_inv, inv_pow]
    field_simp
  rw [puiseux_iff (by simpa using S.q_ne_zero)]
  refine iff_of_eq (congrArg _ (Matrix.ext fun i j => ?_))
  have h1 := h (X * S.A i j) ((natDegree_mul_le_of_le natDegree_X_le le_rfl).trans (by have := S.natDegree_A_lt i j; omega))
  simp only [pull_apply, Matrix.smul_apply, map_apply, map_neg, h1, h _ S.natDegree_q_lt.le, Derivation.leibniz_inv, theta_t, smul_eq_mul,
    map_mul, aeval_X]
  field_simp

theorem loc_of_tame {S : Sys K ι} (h : S.Tame) (x : Lau K) : Loc θ (pull θ S x) := by
  have h1 (a : K⟦X⟧) : Loc θ (pull θ S (emb a)) := by
    by_cases ha : a - PowerSeries.C (PowerSeries.constantCoeff a) = 0
    · exact loc_const S (by rw [sub_eq_zero.1 ha]; simp)
    · obtain ⟨σ, ht, hσ⟩ := exists_subst_loc S ha (by simp)
      simpa [ht] using hσ _ ((puiseux_taylor S _).1 (h.2.1 (PowerSeries.constantCoeff a)))
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger K⟦X⟧ x
  · exact ha ▸ h1 a
  obtain rfl : x = (emb a)⁻¹ := inv_eq_iff_eq_inv.1 ha.symm
  by_cases h0 : a = 0
  · exact loc_const S (by simp [h0])
  by_cases hc : PowerSeries.constantCoeff a = 0
  · obtain ⟨σ, ht, hσ⟩ := exists_subst_loc S h0 hc
    simpa [ht] using hσ _ ((puiseux_reflect S).1 h.2.2)
  · rw [inv_eq_of_mul_eq_one_right (b := emb a⁻¹) (by rw [← map_mul, PowerSeries.mul_inv_cancel _ hc, map_one])]
    exact h1 _

theorem tame_of_loc {S : Sys K ι} (hq : S.q.Splits) (h : ∀ x : Lau K, (∀ p : K[X], p ≠ 0 → aeval x p ≠ 0) → Loc θ (pull θ S x)) : S.Tame := by
  have h1 (x : Lau K) : Loc θ (pull θ S x) := by
    by_cases hx : θ x = 0
    exacts [loc_const S hx, h x (aeval_ne_zero hx)]
  exact ⟨hq, fun s => (puiseux_taylor S s).2 (h1 _), (puiseux_reflect S).2 (h1 _)⟩

end PCurvatureTheory.Tameness
