import Ising.PaperII.DifferentialAlgebra.Closure.PicardVessiot
import Ising.PaperII.Planar.TransferMatrices.Derivatives
import Ising.PaperII.Moments.Tori.FoldProduct
import Ising.PaperII.Moments.Tori.Torus

set_option autoImplicit false

/-!
# Paper II, stage P2B: definitions for §3.2, Appendix A.1 and §4.1

Source: `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/` ("Differential Galois theory
and the exact free energy of the three-dimensional Ising model"), passages

* §3.2 "Cyclic Picard–Vessiot extensions and cyclotomic norms"
  (`sections/03-galois-construction.tex`, l.339-466),
* Appendix A.1, Corollary `cor:Hrec` (`appendices/A-finite-lattice.tex`, l.1-60),
* §4.1 up to Theorem `thm:fixed` and (eq:invariant-ratio)
  (`sections/04-coefficient-reconstruction.tex`, l.19-157).

Conventions. The paper's `E = ℚ(y)` is `RatFunc ℚ`, `E(t)` is `RatFunc E`, and `E[t]` is `E[X]`.
Whatever does not use `E = ℚ(y)` is stated for an arbitrary field (`E`, `K`), the paper's case
being an instance. The library's torus polynomial `exAH_Q L : (ℤ[X])[X]` is the paper's `Q_V`,
`V = L³` (a polynomial in `t` with coefficients in `ℤ[y]`).

## §3.2

* `p2B_logDer Q`, `p2B_H Q m`: the series `DQ/Q` and its coefficients `H_m[Q]` (eq:Hdef), over
  any commutative ring (the quotient by a series with constant term one needs no division).
* `p2B_rotProd Q ζ m = ∏_{j<m} Q(ζ^j t)` (right side of (eq:allroots)).
* `p2B_normPoly Q m`: the same product without roots of unity, as the resultant in `x` of
  `x^m - t^m` and `Q(x)`; defined over any commutative ring and compatible with ring maps.
* `p2B_evalRot Q ζ = Q(ζ t)` in an extension of `E(t)`; `p2B_cycFactor E Q d`, the norm
  `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t)` computed in `CyclotomicField d (RatFunc E)`;
  `p2B_cycNorm E Q m`, their product over `d ∣ m` (eq:Cm); `p2B_cycPoly E Q m`, its numerator
  (the polynomial `𝒞_m[Q]`).
* `p2B_dt K = ∂_t`, `p2B_euler K = D = t ∂_t` on `K(t)`, as derivations over `ℤ` of the kind
  taken by `P2PVDefs.lean`; `p2B_rot a`, the substitution `t ↦ a t`; `p2B_powField K m`, the
  subfield `K(t^m)`.

## Appendix A.1

* `p2B_edgesIn G S = e_G(S)`, `p2B_induced G D`, `p2B_QD G D = Q_D(𝐭, y)`.

## §4.1

* `p2B_sigma K`, the automorphism `t ↦ t⁻¹` of `K(t)`; `p2B_u`, `p2B_s`, `p2B_xi c`
  (`ξ = c s`, the paper's `c` being `1 - y`); `p2B_xiField c = K(ξ)`; `p2B_dxi c = ∂_ξ`
  (eq:magnetic-derivation); `p2B_sigmaXi c`, the automorphism `σ` as an element of
  `Gal(K(t)/K(ξ))`; `p2B_pvCoeff c = -2/(c - 4ξ) ∈ K(ξ)` (eq:magnetic-pv);
  `p2B_dh K = ∂_h = -2 t ∂_t` (§6.1).
* `p2B_iota : ℤ[y] → ℚ(y)`, `p2B_yc = 1 - y`, `p2B_QV L = Q_V ∈ E[t]`,
  `p2B_RV L = Q_V/(1 + t)^V ∈ E(t)` (eq:invariant-ratio).

## A remark on derivations of `RatFunc K` over `ℤ`

`RatFunc K` carries two propositionally equal `ℤ`-algebra structures (the one of every ring and
the one through `K[X]`), and `Derivation ℤ (RatFunc K) (RatFunc K)` elaborates to the second
while `p2PV_constants`, `p2PV_dGal`, `p2PV_IsPicardVessiot` expect the first. The abbreviation
`p2B_ZDer L` fixes the first one; all derivations of this stage have this type, and they are
evaluated through `p2B_dt_apply`, `p2B_euler_apply`, `p2B_dxi_apply`, `p2B_dh_apply`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ### §3.2: the coefficients `H_m[Q]` -/

/-- The series `DQ/Q = (t ∂_t Q)/Q` of (eq:Hdef), over any commutative ring: the quotient is
taken in `R⟦t⟧` by inverting a series with constant term one (`p2B_logDer_spec`). -/
def p2B_logDer {R : Type*} [CommRing R] (Q : R[X]) : PowerSeries R :=
  ((X * derivative Q : R[X]) : PowerSeries R) * PowerSeries.invOfUnit (Q : PowerSeries R) 1

/-- `H_m[Q] = [t^m] DQ/Q` of (eq:Hdef). -/
def p2B_H {R : Type*} [CommRing R] (Q : R[X]) (m : ℕ) : R :=
  PowerSeries.coeff m (p2B_logDer Q)

/-- The product `∏_{j<m} Q(ζ^j t)` of (eq:cyclic-norm) and (eq:allroots), a polynomial in
`t`. -/
def p2B_rotProd {R : Type*} [CommRing R] (Q : R[X]) (ζ : R) (m : ℕ) : R[X] :=
  ∏ j ∈ Finset.range m, Q.comp (C (ζ ^ j) * X)

/-- The product `∏_{j<m} Q(ζ_m^j t)` without roots of unity: the resultant in `x` of
`x^m - t^m` and `Q(x)`, a polynomial in `t` over the ring of coefficients of `Q`. It is compatible
with ring maps (`p2B_normPoly_map`) and equals `p2B_rotProd Q ζ m` as soon as the ring is a
domain containing a primitive `m`-th root of unity `ζ` (`p2B_normPoly_eq_rotProd`). -/
def p2B_normPoly {R : Type*} [CommRing R] (Q : R[X]) (m : ℕ) : R[X] :=
  resultant (X ^ m - C (X ^ m) : R[X][X]) (Q.map C) m Q.natDegree

/-! ### §3.2: the cyclotomic norms -/

/-- `Q(ζ t, y)` for `Q ∈ E[t]` and an element `ζ` of an extension `L` of `E(t)`. -/
def p2B_evalRot {E : Type*} [Field E] {L : Type*} [Field L] [Algebra (RatFunc E) L]
    (Q : E[X]) (ζ : L) : L :=
  Q.eval₂ ((algebraMap (RatFunc E) L).comp (algebraMap E (RatFunc E)))
    (ζ * algebraMap (RatFunc E) L RatFunc.X)

/-- The factor `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)` of (eq:Cm), computed in the model
`CyclotomicField d (RatFunc E)` of `E(t)(ζ_d)` with its chosen primitive root; the value `1` is
used for `d = 0`. If the `d`-th cyclotomic polynomial is irreducible over `E(t)`, any cyclotomic
extension and any primitive `d`-th root give the same element (`p2B_cycFactor_eq`). -/
def p2B_cycFactor (E : Type*) [Field E] [CharZero E] (Q : E[X]) (d : ℕ) : RatFunc E :=
  if h : d = 0 then 1 else
    haveI : NeZero d := ⟨h⟩
    Algebra.norm (RatFunc E) (p2B_evalRot Q
      (IsCyclotomicExtension.zeta d (RatFunc E) (CyclotomicField d (RatFunc E))))

/-- `𝒞_m[Q](t, y) = ∏_{d ∣ m} Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)` of (eq:Cm), an element of
`E(t)`. -/
def p2B_cycNorm (E : Type*) [Field E] [CharZero E] (Q : E[X]) (m : ℕ) : RatFunc E :=
  ∏ d ∈ m.divisors, p2B_cycFactor E Q d

/-- `𝒞_m[Q]` as a polynomial in `t`: the numerator of `p2B_cycNorm E Q m`. That the latter is
the image of this polynomial is part of Theorem `thm:cyclo` (`p2B_cycNorm_eq_cycPoly`). -/
def p2B_cycPoly (E : Type*) [Field E] [CharZero E] (Q : E[X]) (m : ℕ) : E[X] :=
  (p2B_cycNorm E Q m).num

/-! ### Derivations of `K(t)` -/

/-- Derivations over `ℤ` of a field, with the `ℤ`-algebra structure that every ring has (the
type of the derivations taken by `p2PV_constants`, `p2PV_dGal`, `p2PV_IsPicardVessiot`). -/
abbrev p2B_ZDer (L : Type*) [Field L] : Type _ := Derivation ℤ L L

/-- A derivation over a subfield, as a derivation over `ℤ`. -/
def p2B_intDeriv {K L : Type*} [Field K] [Field L] [Algebra K L] (D : Derivation K L L) :
    p2B_ZDer L :=
  D.restrictScalars ℤ

/-- The derivation `∂_t` of `K(t)` (the library's `cubAX_abs_ratDeriv`, over `ℤ`). -/
def p2B_dt (K : Type*) [Field K] : p2B_ZDer (RatFunc K) :=
  p2B_intDeriv (cubAX_abs_ratDeriv K)

/-- `∂_t` is the quotient-rule derivation of the library. -/
theorem p2B_dt_apply (K : Type*) [Field K] (f : RatFunc K) :
    p2B_dt K f = cubAX_abs_ratDeriv K f := rfl

/-- The Euler derivation `D = t ∂_t` of `K(t)` (eq:Hdef). -/
def p2B_euler (K : Type*) [Field K] : p2B_ZDer (RatFunc K) :=
  (RatFunc.X : RatFunc K) • p2B_dt K

/-- `D f = t ∂_t f`. -/
theorem p2B_euler_apply (K : Type*) [Field K] (f : RatFunc K) :
    p2B_euler K f = RatFunc.X * cubAX_abs_ratDeriv K f := rfl

/-! ### Automorphisms of `K(t)` -/

/-- `1 + t ≠ 0` in `K(t)`. -/
theorem p2B_one_add_X_ne_zero (K : Type*) [Field K] : (1 + RatFunc.X : RatFunc K) ≠ 0 := by
  have h : (1 + RatFunc.X : RatFunc K) = algebraMap K[X] (RatFunc K) (X + C 1) := by
    rw [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_one, add_comm]
  rw [h]
  exact RatFunc.algebraMap_ne_zero (monic_X_add_C 1).ne_zero

/-- `1 - t ≠ 0` in `K(t)`. -/
theorem p2B_one_sub_X_ne_zero (K : Type*) [Field K] : (1 - RatFunc.X : RatFunc K) ≠ 0 := by
  have h : (1 - RatFunc.X : RatFunc K) = -algebraMap K[X] (RatFunc K) (X - C 1) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_one, neg_sub]
  rw [h]
  exact neg_ne_zero.mpr (RatFunc.algebraMap_ne_zero (monic_X_sub_C 1).ne_zero)

/-- `t` is not a constant of `K(t)`. -/
theorem p2B_X_ne_C (K : Type*) [Field K] : ¬∃ c : K, (RatFunc.X : RatFunc K) = RatFunc.C c := by
  rw [RatFunc.eq_C_iff, RatFunc.num_X, natDegree_X]
  exact fun h ↦ one_ne_zero h.1

/-- The `K`-automorphism of `K(t)` with `t ↦ f`, for a non-constant `f` generating `K(t)`. -/
def p2B_ratAut (K : Type*) [Field K] (f : RatFunc K) (h1 : ¬∃ c, f = RatFunc.C c)
    (h2 : IntermediateField.adjoin K {f} = ⊤) : RatFunc K ≃ₐ[K] RatFunc K :=
  (RatFunc.algEquivOfTranscendental f (RatFunc.transcendental_of_ne_C f h1)).trans
    ((IntermediateField.equivOfEq h2).trans IntermediateField.topEquiv)

/-- `p2B_ratAut K f` sends `t` to `f`. -/
theorem p2B_ratAut_X (K : Type*) [Field K] (f : RatFunc K) (h1 : ¬∃ c, f = RatFunc.C c)
    (h2 : IntermediateField.adjoin K {f} = ⊤) : p2B_ratAut K f h1 h2 RatFunc.X = f := by
  simp [p2B_ratAut]

/-- `p2B_ratAut K f` sends a polynomial `p(t)` to `p(f)`. -/
theorem p2B_ratAut_algebraMap (K : Type*) [Field K] (f : RatFunc K)
    (h1 : ¬∃ c, f = RatFunc.C c) (h2 : IntermediateField.adjoin K {f} = ⊤) (p : K[X]) :
    p2B_ratAut K f h1 h2 (algebraMap K[X] (RatFunc K) p) = aeval f p := by
  simp [p2B_ratAut]

/-- For `a ≠ 0`, the function `a t` is not constant. -/
theorem p2B_C_mul_X_ne_C {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    ¬∃ c : K, RatFunc.C a * (RatFunc.X : RatFunc K) = RatFunc.C c := by
  rintro ⟨c, hc⟩
  refine p2B_X_ne_C K ⟨a⁻¹ * c, ?_⟩
  rw [map_mul, ← hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

/-- For `a ≠ 0`, `K(a t) = K(t)`. -/
theorem p2B_adjoin_C_mul_X {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    IntermediateField.adjoin K {RatFunc.C a * (RatFunc.X : RatFunc K)} = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
  have h : RatFunc.C a⁻¹ * (RatFunc.C a * RatFunc.X) = (RatFunc.X : RatFunc K) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have hmem : RatFunc.C a⁻¹ * (RatFunc.C a * RatFunc.X) ∈
      IntermediateField.adjoin K {RatFunc.C a * (RatFunc.X : RatFunc K)} :=
    mul_mem (IntermediateField.algebraMap_mem _ a⁻¹)
      (IntermediateField.mem_adjoin_simple_self K _)
  rwa [h] at hmem

/-- The substitution `t ↦ a t` as a `K`-automorphism of `K(t)` (§3.2, with `a = ζ_m^j`); the
identity for `a = 0`. -/
def p2B_rot {K : Type*} [Field K] (a : K) : RatFunc K ≃ₐ[K] RatFunc K :=
  open scoped Classical in
  if ha : a = 0 then AlgEquiv.refl else
    p2B_ratAut K (RatFunc.C a * RatFunc.X) (p2B_C_mul_X_ne_C ha) (p2B_adjoin_C_mul_X ha)

/-- The subfield `K(t^m)` of `K(t)` (the base field of (eq:cyclic-system)). -/
abbrev p2B_powField (K : Type*) [Field K] (m : ℕ) : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ m}

/-- `t⁻¹` is not a constant of `K(t)`. -/
theorem p2B_X_inv_ne_C (K : Type*) [Field K] :
    ¬∃ c : K, (RatFunc.X : RatFunc K)⁻¹ = RatFunc.C c := by
  rintro ⟨c, hc⟩
  refine p2B_X_ne_C K ⟨c⁻¹, ?_⟩
  rw [map_inv₀, ← hc, inv_inv]

/-- `K(t⁻¹) = K(t)`. -/
theorem p2B_adjoin_X_inv (K : Type*) [Field K] :
    IntermediateField.adjoin K {(RatFunc.X : RatFunc K)⁻¹} = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
  have h := inv_mem (IntermediateField.mem_adjoin_simple_self K (RatFunc.X : RatFunc K)⁻¹)
  rwa [inv_inv] at h

/-! ### §4.1: spin reversal and the magnetic coordinates -/

/-- The automorphism `σ` of `K(t)` that fixes `K` and sends `t` to `t⁻¹` (§4.1). -/
def p2B_sigma (K : Type*) [Field K] : RatFunc K ≃ₐ[K] RatFunc K :=
  p2B_ratAut K (RatFunc.X)⁻¹ (p2B_X_inv_ne_C K) (p2B_adjoin_X_inv K)

/-- `σ(t) = t⁻¹`. -/
theorem p2B_sigma_X (K : Type*) [Field K] :
    p2B_sigma K RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ :=
  p2B_ratAut_X K _ _ _

/-- `σ` fixes the constants. -/
theorem p2B_sigma_C (K : Type*) [Field K] (c : K) :
    p2B_sigma K (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (p2B_sigma K).commutes c

/-- `u = (1 - t)/(1 + t)` (§4.1). -/
def p2B_u (K : Type*) [Field K] : RatFunc K := (1 - RatFunc.X) / (1 + RatFunc.X)

/-- `s = t/(1 + t)²` (§4.1). -/
def p2B_s (K : Type*) [Field K] : RatFunc K := RatFunc.X / (1 + RatFunc.X) ^ 2

/-- `ξ = c s = c t/(1 + t)²` (eq:magnetic-coordinates); the paper's `c` is `1 - y`. -/
def p2B_xi {K : Type*} [Field K] (c : K) : RatFunc K := RatFunc.C c * p2B_s K

/-- The subfield `K(ξ)` of `K(t)`. -/
abbrev p2B_xiField {K : Type*} [Field K] (c : K) : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K {p2B_xi c}

/-- `σ(s) = s`. -/
theorem p2B_sigma_s (K : Type*) [Field K] : p2B_sigma K (p2B_s K) = p2B_s K := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹) = (1 + RatFunc.X) / RatFunc.X := by
    field_simp
    ring
  rw [p2B_s, map_div₀, map_pow, map_add, map_one, p2B_sigma_X, h3]
  field_simp

/-- `σ(ξ) = ξ`. -/
theorem p2B_sigma_xi {K : Type*} [Field K] (c : K) : p2B_sigma K (p2B_xi c) = p2B_xi c := by
  rw [p2B_xi, map_mul, p2B_sigma_C, p2B_sigma_s]

/-- `σ` fixes every element of `K(ξ)`. -/
theorem p2B_sigma_algebraMap_xiField {K : Type*} [Field K] (c : K) (x : p2B_xiField c) :
    p2B_sigma K (algebraMap (p2B_xiField c) (RatFunc K) x) =
      algebraMap (p2B_xiField c) (RatFunc K) x := by
  have key : ∀ z ∈ p2B_xiField c, p2B_sigma K z = z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz, p2B_sigma_xi]
    | algebraMap z => exact (p2B_sigma K).commutes z
    | add z w _ _ hz hw => rw [map_add, hz, hw]
    | inv z _ hz => rw [map_inv₀, hz]
    | mul z w _ _ hz hw => rw [map_mul, hz, hw]
  exact key x x.2

/-- The automorphism `σ` as an element of `Gal(K(t)/K(ξ))`. -/
def p2B_sigmaXi {K : Type*} [Field K] (c : K) : RatFunc K ≃ₐ[p2B_xiField c] RatFunc K :=
  AlgEquiv.ofCommutes (p2B_sigma K).toRingEquiv (p2B_sigma_algebraMap_xiField c)

/-- `p2B_sigmaXi c` is `σ` on elements. -/
theorem p2B_sigmaXi_apply {K : Type*} [Field K] (c : K) (f : RatFunc K) :
    p2B_sigmaXi c f = p2B_sigma K f := rfl

/-- The derivation `∂_ξ = (1 + t)³/(c (1 - t)) ∂_t` of `K(t)` (eq:magnetic-derivation), `c`
being the paper's `1 - y`. -/
def p2B_dxi {K : Type*} [Field K] (c : K) : p2B_ZDer (RatFunc K) :=
  ((1 + RatFunc.X) ^ 3 / (RatFunc.C c * (1 - RatFunc.X))) • p2B_dt K

/-- `∂_ξ f = (1 + t)³/(c (1 - t)) ∂_t f`. -/
theorem p2B_dxi_apply {K : Type*} [Field K] (c : K) (f : RatFunc K) :
    p2B_dxi c f =
      (1 + RatFunc.X) ^ 3 / (RatFunc.C c * (1 - RatFunc.X)) * cubAX_abs_ratDeriv K f := rfl

/-- The coefficient `-2/(c - 4ξ)` of the equation (eq:magnetic-pv), an element of `K(ξ)`. -/
def p2B_pvCoeff {K : Type*} [Field K] (c : K) : p2B_xiField c :=
  -2 / (algebraMap K (p2B_xiField c) c - 4 * IntermediateField.AdjoinSimple.gen K (p2B_xi c))

/-- The coefficient of (eq:magnetic-pv) as an element of `K(t)`. -/
theorem p2B_pvCoeff_coe {K : Type*} [Field K] (c : K) :
    (p2B_pvCoeff c : RatFunc K) = -2 / (RatFunc.C c - 4 * p2B_xi c) := by
  simp [p2B_pvCoeff, RatFunc.algebraMap_eq_C]
  rfl

/-- The field derivative `∂_h = -2 t ∂_t` of `K(t)` (§6.1; `t = e^{-2h}`). -/
def p2B_dh (K : Type*) [Field K] : p2B_ZDer (RatFunc K) :=
  (-2 * RatFunc.X : RatFunc K) • p2B_dt K

/-- `∂_h f = -2 t ∂_t f`. -/
theorem p2B_dh_apply (K : Type*) [Field K] (f : RatFunc K) :
    p2B_dh K f = -2 * RatFunc.X * cubAX_abs_ratDeriv K f := rfl

/-! ### The paper's instance: `E = ℚ(y)` and the torus polynomial -/

/-- The inclusion `ℤ[y] → ℚ(y) = E`. -/
def p2B_iota : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

/-- The paper's `1 - y ∈ E = ℚ(y)`. -/
def p2B_yc : RatFunc ℚ := 1 - RatFunc.X

/-- The torus polynomial `Q_V(t, y)` (`V = L³`) as an element of `E[t]`, `E = ℚ(y)`: the image
of the library's `exAH_Q L ∈ ℤ[y][t]`. -/
def p2B_QV (L : ℕ) [NeZero L] : (RatFunc ℚ)[X] := (exAH_Q L).map p2B_iota

/-- The ratio `R_V = Q_V(t, y)/(1 + t)^V ∈ E(t)` of (eq:invariant-ratio). -/
def p2B_RV (L : ℕ) [NeZero L] : RatFunc (RatFunc ℚ) :=
  algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) / (1 + RatFunc.X) ^ (L ^ 3)

/-! ### Appendix A.1: vertex fugacities -/

/-- `e_G(S)`: the number of edges of `G` with both endpoints in `S`. -/
def p2B_edgesIn {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) : ℕ :=
  (S.sym2.filter fun e ↦ e ∈ G.edgeSet).card

/-- The graph induced by `G` on `D`, as a graph on the same vertex type: the edges of `G` with
both endpoints in `D`. -/
def p2B_induced {W : Type*} (G : SimpleGraph W) (D : Finset W) : SimpleGraph W where
  Adj u v := G.Adj u v ∧ u ∈ D ∧ v ∈ D
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Adjacency in the induced graph `p2B_induced G D` is decidable when adjacency in `G` is. -/
instance p2B_induced_decidableRel {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (D : Finset W) : DecidableRel (p2B_induced G D).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ D ∧ v ∈ D))

/-- `Q_D(𝐭, y) = Σ_{S ⊆ D} y^{3|S| - e(S)} ∏_{v ∈ S} t_v` (Appendix A.1), a polynomial in the
vertex fugacities with coefficients in `ℤ[y]`; `e(S)` counts the edges of the graph `G`. -/
def p2B_QD {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : Finset W) : MvPolynomial W ℤ[X] :=
  ∑ S ∈ D.powerset, MvPolynomial.C ((X : ℤ[X]) ^ (3 * S.card - p2B_edgesIn G S)) *
    ∏ v ∈ S, MvPolynomial.X v

end

end Ising3D
