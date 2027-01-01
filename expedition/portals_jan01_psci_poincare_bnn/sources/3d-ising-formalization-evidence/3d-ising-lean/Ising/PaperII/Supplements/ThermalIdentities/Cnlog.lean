import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Foundations.CriticalPoint
import Ising.Shared.Criticality.Magnetization.MagContinuity
import Ising.PaperII.Numerics.Estimates.IntervalArithmetic
import Ising.PaperII.Arithmetic.FoldedAlgebra.Definitions
import Ising.PaperII.Results.MagneticField.Recovery
import Ising.PaperII.Arithmetic.FoldedAlgebra.Series
import Ising.PaperII.Pressure.LeeYang.Definitions
import Ising.PaperII.Pressure.LeeYang.Fixed
import Ising.PaperII.Pressure.TreeExpansion.Finite
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.Supplements.Appendices.Extract

/-!
# Paper II, revision `fc27c1f`: new claims of the appendices (file `P2FCCnlog`)

Statements designed on 17 December 2026 from the appendices of revision `fc27c1f`; see the
section comment below for the source lines and the proof route.
-/

open Polynomial Filter Topology Asymptotics MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

noncomputable section

namespace Ising3D

/-! ### Helpers: the change of variable `s ↔ t` and `y ↔ v²` -/

/-- `p2E_QF` commutes with ring maps. -/
private theorem p2FC_aux_cn_QF_map {A B : Type*} [CommRing A] [CommRing B] (L : ℕ) [NeZero L]
    (f : A →+* B) (a : A) : p2E_QF L (f a) = (p2E_QF L a).map f := by
  rw [p2E_QF, p2E_QF, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · simp
  · simp

/-- A power series with finitely many nonzero coefficients, substituted. -/
private theorem p2FC_aux_cn_subst_mk {K : Type*} [CommRing K] (N : ℕ) (c : ℕ → K)
    (hc : ∀ j, N < j → c j = 0) {a : K⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    (PowerSeries.mk c).subst a = ∑ j ∈ Finset.range (N + 1), PowerSeries.C (c j) * a ^ j := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hmk : PowerSeries.mk c =
      ∑ j ∈ Finset.range (N + 1), PowerSeries.C (c j) * PowerSeries.X ^ j := by
    ext n
    rw [PowerSeries.coeff_mk, map_sum]
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hc n (by simp at h; omega)
  rw [hmk, ← PowerSeries.coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
  congr 1
  rw [PowerSeries.coe_substAlgHom hs, PowerSeries.subst_C]
  rfl


/-- The expansion hypothesis of `p2FC_Cnlog` as an identity of power series in `t`. -/
private theorem p2FC_aux_cn_series {K : Type} [Field K] (L : ℕ) [NeZero L] (U : ℕ → ℤ[X])
    (hUfin : ∀ j, 3 * L ^ 3 < j → U j = 0)
    (hU : ∀ {F : Type} [Field F] (t v : F), 1 + t ≠ 0 →
      (p2E_QF L (v ^ 2)).eval t / (1 + t) ^ (L ^ 3) =
        ∑ j ∈ Finset.range (3 * L ^ 3 + 1), aeval v (U j) * (t / (1 + t) ^ 2) ^ j) (v : K) :
    ((p2E_QF L (v ^ 2) : K[X]) : K⟦X⟧) = (1 + PowerSeries.X) ^ (L ^ 3) *
      (PowerSeries.mk fun j ↦ aeval v (U j)).subst (p2C_sSer K) := by
  set ι := algebraMap K⟦X⟧ (FractionRing K⟦X⟧) with hι
  have hinj : Function.Injective ι := IsFractionRing.injective K⟦X⟧ (FractionRing K⟦X⟧)
  have hu : (1 + PowerSeries.X : K⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  have h1 : 1 + ι PowerSeries.X ≠ 0 := by
    rw [← map_one ι, ← map_add]
    exact (map_ne_zero_iff ι hinj).2 hu
  have h := hU (ι PowerSeries.X) (ι (PowerSeries.C v)) h1
  have hL : (p2E_QF L (ι (PowerSeries.C v) ^ 2)).eval (ι PowerSeries.X) =
      ι ((p2E_QF L (v ^ 2) : K[X]) : K⟦X⟧) := by
    rw [← map_pow, ← map_pow, ← RingHom.comp_apply, p2FC_aux_cn_QF_map, eval_map,
      ← Polynomial.eval₂_C_X_eq_coe, hom_eval₂]
  have hs : ι (p2C_sSer K) = ι PowerSeries.X / (1 + ι PowerSeries.X) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1), ← map_one ι, ← map_add, ← map_pow, ← map_mul,
      p2C_sSer_rel]
  have ha : ∀ j, eval₂ (Int.castRingHom _) (ι (PowerSeries.C v)) (U j) =
      ι (PowerSeries.C (aeval v (U j))) := by
    intro j
    have e : ∀ x : K, ι (PowerSeries.C x) = (ι.comp PowerSeries.C) x := fun _ ↦ rfl
    rw [e, e, aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  rw [hL, ← hs] at h
  simp_rw [aeval_def, algebraMap_int_eq, ha] at h
  rw [div_eq_iff (pow_ne_zero _ h1)] at h
  simp_rw [← map_pow, ← map_mul] at h
  rw [← map_sum, ← map_one ι, ← map_add, ← map_pow, ← map_mul] at h
  rw [hinj h, mul_comm, p2FC_aux_cn_subst_mk (3 * L ^ 3) _
    (fun j hj ↦ by rw [hUfin j hj, map_zero]) (p2C_sSer_constantCoeff K)]


/-- The formal logarithm of `(1 + t)^V G(s(t))`. -/
private theorem p2FC_aux_cn_log {K : Type*} [Field K] [CharZero K] (V : ℕ) {G : K⟦X⟧}
    (hG : PowerSeries.constantCoeff G = 1) :
    PowerSeries.logOf ((1 + PowerSeries.X) ^ V * G.subst (p2C_sSer K)) =
      (V : K) • PowerSeries.log K + (PowerSeries.logOf G).subst (p2C_sSer K) := by
  have h0 := p2C_sSer_constantCoeff K
  have h1 : PowerSeries.constantCoeff (1 + PowerSeries.X : K⟦X⟧) = 1 := by simp
  have h2 : PowerSeries.constantCoeff (G.subst (p2C_sSer K) : K⟦X⟧) = 1 := by
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := K) h0 G).trans hG
  rw [p2C_logOf_mul (by rw [map_pow, h1, one_pow]) h2, p2C_logOf_pow h1,
    PowerSeries.logOf_one_add_X, p2C_logOf_subst hG h0]

/-- The fold logarithm `p2S_fold` (item 4) after the change of coefficients `y ↦ v²`. -/
private theorem p2FC_aux_cn_fold {K : Type*} [Field K] [CharZero K] (L : ℕ) [NeZero L]
    (φ : RatFunc ℚ →+* K) (v : K) (hφ : φ RatFunc.X = v ^ 2) :
    ∃ 𝓕 : K⟦X⟧, (∀ n, 1 ≤ n → PowerSeries.coeff n 𝓕 = φ (p2C_BV L n) / n) ∧
      ((L : K) ^ 3)⁻¹ • PowerSeries.logOf ((p2E_QF L (v ^ 2) : K[X]) : K⟦X⟧) =
        PowerSeries.log K -
          (𝓕.subst (PowerSeries.C (1 - v ^ 2) * p2C_sSer K) : K⟦X⟧) := by
  obtain ⟨-, -, -, N, 𝓕, 𝓑, -, ⟨h𝓕, -, -⟩, hlog⟩ := p2S_fold.{0} L
  refine ⟨PowerSeries.map φ 𝓕, fun n hn ↦ ?_, ?_⟩
  · have hn0 : n ≠ 0 := by omega
    simp only [PowerSeries.coeff_map, h𝓕, PowerSeries.coeff_mk, hn0, ↓reduceIte, map_div₀,
      map_natCast]
  have hQ : (p2C_QE L).map φ = p2E_QF L (v ^ 2) := by
    rw [p2C_QE, Polynomial.map_map, p2E_QF]
    congr 1
    refine Polynomial.ringHom_ext (fun a ↦ by simp) ?_
    simp [p2C_iota, p2C_iotaQ_X, hφ]
  have hc :
      PowerSeries.constantCoeff ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero]
  have hs : PowerSeries.HasSubst
      (((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hc, map_one, sub_self])
  have hlogmap : PowerSeries.map φ
      (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) =
      PowerSeries.logOf ((p2E_QF L (v ^ 2) : K[X]) : K⟦X⟧) := by
    have h1 := PowerSeries.map_subst hs (h := φ) (PowerSeries.log (RatFunc ℚ))
    rw [PowerSeries.map_log, map_sub, map_one] at h1
    rw [← hQ, polynomial_map_coe, PowerSeries.logOf_eq, PowerSeries.logOf_eq]
    exact h1
  have hximap : PowerSeries.map φ (𝓕.subst p2C_xiE : (RatFunc ℚ)⟦X⟧) =
      (PowerSeries.map φ 𝓕).subst (PowerSeries.C (1 - v ^ 2) * p2C_sSer K) := by
    have h1 := PowerSeries.map_subst (h := φ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' p2C_xiE_constantCoeff) 𝓕
    have h2 : PowerSeries.map φ p2C_xiE = PowerSeries.C (1 - v ^ 2) * p2C_sSer K := by
      rw [p2C_xiE, map_mul, PowerSeries.map_C, p2C_sSer_map, map_sub, map_one, hφ]
    rw [← h2]
    exact h1
  have h := congrArg (PowerSeries.map φ) hlog
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, map_inv₀, map_pow, map_natCast,
    ← PowerSeries.smul_eq_C_mul, hlogmap, map_sub, PowerSeries.map_log, hximap] at h
  exact h


/-- Substituting `s` into `𝓕(a X)` gives `𝓕(a s)`. -/
private theorem p2FC_aux_cn_rescale_subst {K : Type*} [CommRing K] (a : K) (f : K⟦X⟧)
    {s : K⟦X⟧} (hs : PowerSeries.constantCoeff s = 0) :
    (PowerSeries.rescale a f).subst s = f.subst (PowerSeries.C a * s) := by
  have hs' : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero' hs
  have ha : PowerSeries.HasSubst (a • PowerSeries.X : K⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply ha hs',
    PowerSeries.subst_smul hs', PowerSeries.subst_X hs', PowerSeries.smul_eq_C_mul]

/-- The logarithm of `U(s)`: `[sⁿ] log U = -V (1 - v²)ⁿ φ(B_n)/n` for `n ≥ 1`. -/
private theorem p2FC_aux_cn_coeff {K : Type} [Field K] [CharZero K] (L : ℕ) [NeZero L]
    (U : ℕ → ℤ[X])
    (hU0 : U 0 = 1) (hUfin : ∀ j, 3 * L ^ 3 < j → U j = 0)
    (hU : ∀ {F : Type} [Field F] (t v : F), 1 + t ≠ 0 →
      (p2E_QF L (v ^ 2)).eval t / (1 + t) ^ (L ^ 3) =
        ∑ j ∈ Finset.range (3 * L ^ 3 + 1), aeval v (U j) * (t / (1 + t) ^ 2) ^ j)
    (φ : RatFunc ℚ →+* K) (v : K) (hφ : φ RatFunc.X = v ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf (PowerSeries.mk fun j ↦ aeval v (U j))) =
      -((L : K) ^ 3 * ((1 - v ^ 2) ^ n * (φ (p2C_BV L n) / n))) := by
  set G : K⟦X⟧ := PowerSeries.mk fun j ↦ aeval v (U j) with hGdef
  have hG : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hGdef, PowerSeries.coeff_mk, hU0,
      map_one]
  obtain ⟨𝓕, hcoef, hfold⟩ := p2FC_aux_cn_fold L φ v hφ
  have hlog := p2FC_aux_cn_log (L ^ 3) hG
  rw [← p2FC_aux_cn_series L U hUfin hU v, Nat.cast_pow] at hlog
  rw [hlog, ← p2FC_aux_cn_rescale_subst _ _ (p2C_sSer_constantCoeff K)] at hfold
  have hV : (L : K) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hCC : PowerSeries.C ((L : K) ^ 3)⁻¹ * PowerSeries.C ((L : K) ^ 3) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hV, map_one]
  have hsub : (PowerSeries.logOf G).subst (p2C_sSer K) =
      ((-(L : K) ^ 3) • PowerSeries.rescale (1 - v ^ 2) 𝓕).subst (p2C_sSer K) := by
    rw [PowerSeries.subst_smul
      (PowerSeries.HasSubst.of_constantCoeff_zero' (p2C_sSer_constantCoeff K))]
    simp only [PowerSeries.smul_eq_C_mul, map_neg] at hfold ⊢
    linear_combination PowerSeries.C ((L : K) ^ 3) * hfold -
      (PowerSeries.C ((L : K) ^ 3) * PowerSeries.log K +
        (PowerSeries.logOf G).subst (p2C_sSer K)) * hCC
  have hinj : PowerSeries.logOf G = (-(L : K) ^ 3) • PowerSeries.rescale (1 - v ^ 2) 𝓕 := by
    refine IsingGalois.chRc_aux_subst_injective (φ := PowerSeries.invOfUnit
      ((1 + PowerSeries.X) ^ 2) 1) (by simp) ?_
    exact hsub
  rw [hinj, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, hcoef n hn, smul_eq_mul]
  ring


/-- The change of variable `y ↦ v²` on `ℚ(y)`, as a ring map `ℚ(y) → ℚ(v)`. -/
private def p2FC_aux_cn_sq : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom ((algebraMap ℚ[X] (RatFunc ℚ)).comp (expand ℚ 2 : ℚ[X] →+* ℚ[X]))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective ℚ).comp (expand_injective two_pos)))

/-- `p2FC_aux_cn_sq` on polynomials is `p ↦ p(v²)`. -/
private theorem p2FC_aux_cn_sq_algebraMap (p : ℚ[X]) :
    p2FC_aux_cn_sq (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (p.comp (X ^ 2)) := by
  rw [p2FC_aux_cn_sq, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply, ← expand_eq_comp_X_pow]
  rfl

/-- `p2FC_aux_cn_sq` sends `y` to `v²`. -/
private theorem p2FC_aux_cn_sq_X : p2FC_aux_cn_sq RatFunc.X = RatFunc.X ^ 2 := by
  rw [← RatFunc.algebraMap_X, p2FC_aux_cn_sq_algebraMap, X_comp, map_pow]

/-! ## Statements (appendix B, l.103-113)

Route: substitute `s = t/(1 + t)²` (`p2C_sSer`) into `mk U`, compare with `p2C_fold_log`
(`V⁻¹ log Q_V = log(1 + t) - 𝓕_V((1 - y)s)`) and invert the substitution (`s = t + O(t²)`);
coefficients of `𝓕_V` from `p2S_fold` item 4; `p2K_BVpoly_spec` for the second clause and for
`(1 - y)^n p2C_BV = p2E_BVnum`. Moderate-hard (formal substitution bookkeeping). -/

/-- **(eq:Cnlog) at finite volume, in the variable `s`** (B:103-113). On the periodic cube of
side `L ≥ 3` let `U_V(p, v) = Q_V(t, v²)/(1 + t)^V = Σ_j U_{V,j}(v) s^j`, `s = t/(1 + t)²` (the
expansion of `p2X_U_expansion`, which characterizes the `U_{V,j}`). Then for every `n ≥ 1`
(no relation between `n` and `L`)
`C_{V,n}(v²) := -(n/V) [s^n] log U_V = (1 - v²)^n B_{V,n}(v²)`, where `(1 - y)^n B_{V,n}(y)` is
the binomial transform `p2E_BVnum` of `-H_m[Q_V]/V` and `B_{V,n} = p2K_BVpoly`. -/
theorem p2FC_Cnlog (L : ℕ) [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 1 ≤ n) (U : ℕ → ℤ[X])
    (hU0 : U 0 = 1) (hUfin : ∀ j, 3 * L ^ 3 < j → U j = 0)
    (hU : ∀ {F : Type} [Field F] (t v : F), 1 + t ≠ 0 →
      (p2E_QF L (v ^ 2)).eval t / (1 + t) ^ (L ^ 3) =
        ∑ j ∈ Finset.range (3 * L ^ 3 + 1), aeval v (U j) * (t / (1 + t) ^ 2) ^ j) :
    -(((n : ℚ) / (L : ℚ) ^ 3) • PowerSeries.coeff n
        (PowerSeries.logOf (PowerSeries.mk fun j ↦ (U j).map (Int.castRingHom ℚ)))) =
      (p2E_BVnum L n).comp (X ^ 2) ∧
    (p2E_BVnum L n).comp (X ^ 2) = (1 - X ^ 2) ^ n * (p2K_BVpoly L n).comp (X ^ 2) := by
  obtain ⟨hB, -, -⟩ := p2K_BVpoly_spec L hL n hn
  refine ⟨?_, by rw [hB, mul_comp, pow_comp, sub_comp, one_comp, X_comp]⟩
  set ι := algebraMap ℚ[X] (RatFunc ℚ) with hι
  have hmk : PowerSeries.map ι (PowerSeries.mk fun j ↦ (U j).map (Int.castRingHom ℚ)) =
      PowerSeries.mk fun j ↦ eval₂ (Int.castRingHom _) (RatFunc.X : RatFunc ℚ) (U j) := by
    ext j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.map,
      hom_eval₂, hι, RatFunc.algebraMap_X]
    congr 1
    exact RingHom.ext_int _ _
  have hc : PowerSeries.constantCoeff
      (PowerSeries.mk fun j ↦ (U j).map (Int.castRingHom ℚ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hU0,
      Polynomial.map_one]
  have hs : PowerSeries.HasSubst
      ((PowerSeries.mk fun j ↦ (U j).map (Int.castRingHom ℚ)) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hc, map_one, sub_self])
  have hlogmap := PowerSeries.map_subst hs (h := ι) (PowerSeries.log ℚ[X])
  rw [PowerSeries.map_log, map_sub, map_one] at hlogmap
  have key : ι (PowerSeries.coeff n
      (PowerSeries.logOf (PowerSeries.mk fun j ↦ (U j).map (Int.castRingHom ℚ)))) =
      -((L : RatFunc ℚ) ^ 3 *
        ((1 - RatFunc.X ^ 2) ^ n * (p2FC_aux_cn_sq (p2C_BV L n) / (n : RatFunc ℚ)))) := by
    rw [← p2FC_aux_cn_coeff L U hU0 hUfin hU p2FC_aux_cn_sq RatFunc.X p2FC_aux_cn_sq_X n hn]
    simp only [aeval_def, algebraMap_int_eq]
    rw [← hmk, ← PowerSeries.coeff_map, PowerSeries.logOf_eq, PowerSeries.logOf_eq]
    exact congrArg (PowerSeries.coeff n) hlogmap
  have hden : ι ((1 - X) ^ n) ≠ 0 :=
    (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℚ)).2 (pow_ne_zero n (by
      intro h
      have := congrArg (eval 0) h
      simp at this))
  have hBV : ι (p2E_BVnum L n) = p2C_BV L n * ι ((1 - X) ^ n) := by
    rw [p2E_BV_eq_div L n, div_mul_cancel₀ _ hden]
  have hn0 : (n : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL0 : (L : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  apply RatFunc.algebraMap_injective ℚ
  rw [← hι, map_neg, Polynomial.smul_eq_C_mul, map_mul, key, hι, RatFunc.algebraMap_C,
    ← hι, ← p2FC_aux_cn_sq_algebraMap, hBV, map_mul, hι, map_pow, map_sub, map_one,
    RatFunc.algebraMap_X, map_pow, map_sub, map_one, p2FC_aux_cn_sq_X, map_div₀, map_natCast,
    map_pow, map_natCast]
  field_simp

end Ising3D

end
