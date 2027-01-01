import Ising.Shared.ClosedForms.Onsager.Closure
import Ising.PaperII.Cubic.FiniteGraphs.Formal

/-!
# One angle: polynomials in `z^{±1}` over `ℂ⟦t⟧` and the constant term (stage NoGoB, part B2)

Tools for the formal Jensen formula with one angle. Series in one coupling `t` with
Laurent-polynomial coefficients in one angle `z` are the elements of
`PowerSeries (onsager_Angle 1)`.

* `noGoB_z`, `noGoB_zInv`: the angle variable `z` and its inverse.
* `noGoB_evalAt u`: the ring homomorphism `ℂ⟦t⟧[w] → ℂ[z^{±1}]⟦t⟧`, `q ↦ q(t, u)`, for a Laurent
  polynomial `u`; it is used with `u = z` and `u = z⁻¹`.
* `noGoB_ct`: the constant term in `z`, coefficientwise in `t` (the torus mean).
* `noGoB_ct_evalAt`: the constant term of `q(t, z^d)`, `d ≠ 0`, is `q(t, 0)`.
* `noGoB_ct_log_evalAt`: the constant term of `log q(t, z^d)` is `log q(t, 0)`; a series in
  nonnegative powers of `z^d` has the logarithm of its value at `0` as mean of its logarithm.
* `noGoB_eval₂_injective`: `ℂ[w] → ℂ[z^{±1}]`, `w ↦ z^d`, is injective.
* `noGoB_evalAt_reverse`: `q(t, z) = z^{deg q} · q^{rev}(t, z⁻¹)`.
* `noGoB_log_mul`: `log(g₁ g₂) = log g₁ + log g₂` for the logarithm `(log ℂ).subst`.
* `noGoB_rename_torusMean`, `noGoB_rename_log`: the passage from the single coupling variable
  of `Fin 1` to the variable of a one-variable power series.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## The angle variable -/

/-- The angle variable `z` as a Laurent polynomial in one angle. -/
def noGoB_z : onsager_Angle 1 := AddMonoidAlgebra.single (Finsupp.single 0 1) 1

/-- The inverse `z⁻¹` of the angle variable. -/
def noGoB_zInv : onsager_Angle 1 := AddMonoidAlgebra.single (Finsupp.single 0 (-1)) 1

/-- `z · z⁻¹ = 1`. -/
theorem noGoB_z_mul_zInv : noGoB_z * noGoB_zInv = 1 := by
  rw [noGoB_z, noGoB_zInv, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
    add_neg_cancel, Finsupp.single_zero, mul_one]
  rfl

/-- The substitution `q ↦ q(t, u)` of a Laurent polynomial `u` for the variable of a polynomial
with coefficients in `ℂ⟦t⟧`; the result is a series in `t` with Laurent-polynomial
coefficients. -/
def noGoB_evalAt (u : onsager_Angle 1) : Polynomial ℂ⟦X⟧ →+* PowerSeries (onsager_Angle 1) :=
  Polynomial.eval₂RingHom (PowerSeries.map (algebraMap ℂ (onsager_Angle 1))) (PowerSeries.C u)

/-- The constant term in the angle, coefficientwise in `t`: the torus mean of a series in one
coupling and one angle. -/
def noGoB_ct (g : PowerSeries (onsager_Angle 1)) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n g).coeff 0

/-- The coefficients of the constant term. -/
theorem noGoB_coeff_ct (g : PowerSeries (onsager_Angle 1)) (n : ℕ) :
    PowerSeries.coeff n (noGoB_ct g) = (PowerSeries.coeff n g).coeff 0 :=
  PowerSeries.coeff_mk _ _

/-- The constant term is additive. -/
theorem noGoB_ct_add (g h : PowerSeries (onsager_Angle 1)) :
    noGoB_ct (g + h) = noGoB_ct g + noGoB_ct h := by
  ext n
  simp only [noGoB_coeff_ct, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- The constant term in `t` of the constant term in `z`. -/
theorem noGoB_constantCoeff_ct (g : PowerSeries (onsager_Angle 1)) :
    PowerSeries.constantCoeff (noGoB_ct g) = (PowerSeries.constantCoeff g).coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, noGoB_coeff_ct,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-! ## Monomials -/

/-- The coefficient of `z^{d'}` in `c · (z^d)^j` is `c` if `j d = d'` and `0` otherwise. -/
theorem noGoB_coeff_algebraMap_mul_single_pow (c : ℂ) (d d' : Fin 1 →₀ ℤ) (j : ℕ) :
    (algebraMap ℂ (onsager_Angle 1) c * (AddMonoidAlgebra.single d (1 : ℂ)) ^ j).coeff d' =
      if j • d = d' then c else 0 := by
  classical
  rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rfl

/-- Multiples of a nonzero exponent are distinct. -/
theorem noGoB_nsmul_eq_iff {d : Fin 1 →₀ ℤ} (hd : d 0 ≠ 0) (j n : ℕ) :
    j • d = n • d ↔ j = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 := congrArg (fun x : Fin 1 →₀ ℤ ↦ x 0) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at h1
  exact_mod_cast mul_right_cancel₀ hd h1

/-- The coefficient of `z^{n d}` in `p(z^d)` is the coefficient of `w^n` in `p(w)`. -/
theorem noGoB_coeff_eval₂ {d : Fin 1 →₀ ℤ} (hd : d 0 ≠ 0) (p : ℂ[X]) (n : ℕ) :
    (p.eval₂ (algebraMap ℂ (onsager_Angle 1)) (AddMonoidAlgebra.single d (1 : ℂ))).coeff
      (n • d) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
  | monomial j c =>
    rw [Polynomial.eval₂_monomial, noGoB_coeff_algebraMap_mul_single_pow,
      Polynomial.coeff_monomial_apply]
    simp only [noGoB_nsmul_eq_iff hd]

/-- The substitution `ℂ[w] → ℂ[z^{±1}]`, `w ↦ z^d` with `d ≠ 0`, is injective. -/
theorem noGoB_eval₂_injective {d : Fin 1 →₀ ℤ} (hd : d 0 ≠ 0) :
    Function.Injective fun p : ℂ[X] ↦
      p.eval₂ (algebraMap ℂ (onsager_Angle 1)) (AddMonoidAlgebra.single d (1 : ℂ)) := by
  intro p q h
  ext n
  rw [← noGoB_coeff_eval₂ hd p n, ← noGoB_coeff_eval₂ hd q n]
  exact congrArg (fun x : onsager_Angle 1 ↦ x.coeff (n • d)) h

/-! ## Constant terms of `q(t, z^d)` -/

/-- The constant term in `t` of `q(t, u)` is `q(0, u)`. -/
theorem noGoB_constantCoeff_evalAt (u : onsager_Angle 1) (q : Polynomial ℂ⟦X⟧) :
    PowerSeries.constantCoeff (noGoB_evalAt u q) =
      (q.map (PowerSeries.constantCoeff (R := ℂ))).eval₂ (algebraMap ℂ (onsager_Angle 1)) u := by
  have h : (PowerSeries.constantCoeff (R := onsager_Angle 1)).comp
      (PowerSeries.map (algebraMap ℂ (onsager_Angle 1))) =
      (algebraMap ℂ (onsager_Angle 1)).comp (PowerSeries.constantCoeff (R := ℂ)) := by
    ext f
    rw [RingHom.comp_apply, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [noGoB_evalAt, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map, h,
    PowerSeries.constantCoeff_C]

/-- **The constant term of `q(t, z^d)`, `d ≠ 0`, is `q(t, 0)`**, coefficientwise in `t`. -/
theorem noGoB_coeff_evalAt {d : Fin 1 →₀ ℤ} (hd : d 0 ≠ 0) (q : Polynomial ℂ⟦X⟧) (n : ℕ) :
    (PowerSeries.coeff n (noGoB_evalAt (AddMonoidAlgebra.single d 1) q)).coeff 0 =
      PowerSeries.coeff n (q.coeff 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add, map_add]
  | monomial j c =>
    rw [noGoB_evalAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← map_pow,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_map, noGoB_coeff_algebraMap_mul_single_pow,
      Polynomial.coeff_monomial_apply]
    have h0 : j • d = 0 ↔ j = 0 := by
      have h := noGoB_nsmul_eq_iff hd j 0
      rwa [zero_smul] at h
    simp only [h0]
    split_ifs
    · rfl
    · rw [map_zero]

/-- The constant term of `q(t, z^d)`, `d ≠ 0`, is `q(t, 0)`. -/
theorem noGoB_ct_evalAt {d : Fin 1 →₀ ℤ} (hd : d 0 ≠ 0) (q : Polynomial ℂ⟦X⟧) :
    noGoB_ct (noGoB_evalAt (AddMonoidAlgebra.single d 1) q) = q.coeff 0 := by
  ext n
  rw [noGoB_coeff_ct, noGoB_coeff_evalAt hd]

/-! ## Logarithms -/

/-- The formal logarithm with complex coefficients, substituted into a series over a
`ℂ`-algebra `R`, is the logarithm over `R`. -/
theorem noGoB_log_subst_eq {σ R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    {g : MvPowerSeries σ R} (hg : MvPowerSeries.constantCoeff g = 0) :
    (PowerSeries.log ℂ).subst g = (PowerSeries.log R).subst g := by
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg
  rw [← PowerSeries.map_log (algebraMap ℂ R), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hs, PowerSeries.subst_X hs]

/-- `log(g₁ g₂) = log g₁ + log g₂` for series in `t` with Laurent-polynomial coefficients and
constant term `1`. -/
theorem noGoB_log_mul {g₁ g₂ : PowerSeries (onsager_Angle 1)}
    (h₁ : PowerSeries.constantCoeff g₁ = 1) (h₂ : PowerSeries.constantCoeff g₂ = 1) :
    (PowerSeries.log ℂ).subst (g₁ * g₂ - 1) =
      (PowerSeries.log ℂ).subst (g₁ - 1) + (PowerSeries.log ℂ).subst (g₂ - 1) := by
  have e₁ : MvPowerSeries.constantCoeff (g₁ - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact h₁
  have e₂ : MvPowerSeries.constantCoeff (g₂ - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact h₂
  have e₁₂ : MvPowerSeries.constantCoeff (g₁ * g₂ - 1) = 0 := by
    rw [map_sub, map_one, map_mul, sub_eq_zero]
    exact (congrArg₂ (· * ·) h₁ h₂).trans (mul_one 1)
  rw [noGoB_log_subst_eq e₁₂, noGoB_log_subst_eq e₁, noGoB_log_subst_eq e₂]
  exact cubAA_log_mul h₁ h₂

/-- **The constant term of `log q(t, z^d)` is `log q(t, 0)`**, for `d ≠ 0` and `q(0, z^d) = 1`:
the powers of `q(t, z^d) - 1` are `(q - 1)^k (t, z^d)`, whose constant terms are
`(q(t, 0) - 1)^k`. -/
theorem noGoB_ct_log_evalAt {d : Fin 1 →₀ ℤ} (hd : d 0 ≠ 0) (q : Polynomial ℂ⟦X⟧)
    (hq : PowerSeries.constantCoeff (noGoB_evalAt (AddMonoidAlgebra.single d 1) q) = 1) :
    noGoB_ct ((PowerSeries.log ℂ).subst (noGoB_evalAt (AddMonoidAlgebra.single d 1) q - 1)) =
      PowerSeries.logOf (q.coeff 0) := by
  have hq0 : PowerSeries.constantCoeff (q.coeff 0) = 1 := by
    have h := noGoB_constantCoeff_ct (noGoB_evalAt (AddMonoidAlgebra.single d 1) q)
    rw [noGoB_ct_evalAt hd, hq, AddMonoidAlgebra.coeff_one_zero] at h
    exact h
  have hs : PowerSeries.HasSubst (noGoB_evalAt (AddMonoidAlgebra.single d 1) q - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hq, map_one, sub_self])
  have hs0 : PowerSeries.HasSubst (q.coeff 0 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hq0, map_one, sub_self])
  let φ : onsager_Angle 1 →+ ℂ :=
    (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hφ : ∀ x : onsager_Angle 1, φ x = x.coeff 0 := fun _ ↦ rfl
  refine PowerSeries.ext fun n ↦ ?_
  rw [noGoB_coeff_ct, PowerSeries.logOf_eq, PowerSeries.coeff_subst' hs,
    PowerSeries.coeff_subst' hs0, ← hφ,
    AddMonoidHom.map_finsum φ (PowerSeries.coeff_subst_finite' hs _ n)]
  refine finsum_congr fun k ↦ ?_
  have hpow : (noGoB_evalAt (AddMonoidAlgebra.single d 1) q - 1) ^ k =
      noGoB_evalAt (AddMonoidAlgebra.single d 1) ((q - 1) ^ k) := by
    rw [map_pow, map_sub, map_one]
  rw [hφ, hpow, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, noGoB_coeff_evalAt hd,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, ← Polynomial.coeff_zero_eq_eval_zero]

/-! ## Reversal -/

/-- `q^{rev}(t, z⁻¹) · z^{deg q} = q(t, z)`. -/
theorem noGoB_evalAt_reverse (f : Polynomial ℂ⟦X⟧) :
    noGoB_evalAt noGoB_zInv f.reverse *
        (PowerSeries.C noGoB_z : PowerSeries (onsager_Angle 1)) ^ f.natDegree =
      noGoB_evalAt noGoB_z f := by
  let _ : Invertible (PowerSeries.C noGoB_z : PowerSeries (onsager_Angle 1)) :=
    ⟨PowerSeries.C noGoB_zInv, by rw [← map_mul, mul_comm, noGoB_z_mul_zInv, map_one],
      by rw [← map_mul, noGoB_z_mul_zInv, map_one]⟩
  exact Polynomial.eval₂_reverse_mul_pow _ (PowerSeries.C noGoB_z) f

/-! ## From the coupling variable of `Fin 1` to one-variable power series -/

/-- Renaming the single variable `Fin 1 → Unit`: `[t^N] F(t) = [t_0^N] F`, over any
coefficient ring. -/
theorem noGoB_coeff_rename {R : Type*} [CommSemiring R] (F : MvPowerSeries (Fin 1) R) (N : ℕ) :
    PowerSeries.coeff N (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) =
      MvPowerSeries.coeff (Finsupp.single 0 N) F := by
  let e : Fin 1 ↪ Unit := ⟨fun _ ↦ (), fun a b _ ↦ Subsingleton.elim a b⟩
  have := MvPowerSeries.coeff_embDomain_rename e F (Finsupp.single 0 N)
  rw [Finsupp.embDomain_single] at this
  exact this

/-- The torus mean over one angle, after renaming the coupling variable, is the constant term
`noGoB_ct`. -/
theorem noGoB_rename_torusMean (f : onsager_Ser 1 1) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (onsager_torusMean f) =
      noGoB_ct (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) f) := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [noGoB_coeff_rename, noGoB_coeff_ct, noGoB_coeff_rename, onsager_lg_coeff_torusMean]

/-- Renaming the coupling variable commutes with the logarithm. -/
theorem noGoB_rename_log {R : Type*} [CommRing R] [Algebra ℂ R] {g : MvPowerSeries (Fin 1) R}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) ((PowerSeries.log ℂ).subst g) =
      (PowerSeries.log ℂ).subst (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) g) := by
  have hg' : MvPowerSeries.HasSubst (fun _ : Unit ↦ g) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hg
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst, PowerSeries.subst,
    PowerSeries.subst,
    MvPowerSeries.subst_comp_subst_apply hg' (MvPowerSeries.HasSubst.X_comp _)]

end

end Ising3D
