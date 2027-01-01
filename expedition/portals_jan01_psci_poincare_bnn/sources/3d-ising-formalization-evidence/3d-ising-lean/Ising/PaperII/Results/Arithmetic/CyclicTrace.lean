import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.MagneticField.Response.Trace

set_option autoImplicit false

/-!
# Paper II challenge: C2, C5, C9

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`). The proofs use the
library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

open Ising3D

/-- The field `E = ℚ(y)` of the challenge is the library's `RatFunc ℚ`. -/
noncomputable def chB_aux_psi : Ey ≃ₐ[ℚ[X]] RatFunc ℚ := FractionRing.algEquiv ℚ[X] (RatFunc ℚ)

/-- The field `E(t)` of the challenge is the library's `RatFunc (RatFunc ℚ)`. -/
noncomputable def chB_aux_Phi : RatFn Ey ≃+* RatFunc (RatFunc ℚ) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv chB_aux_psi.toRingEquiv)

/-- `chB_aux_Phi` on polynomials. -/
theorem chB_aux_Phi_algebraMap (p : Ey[X]) :
    chB_aux_Phi (algebraMap Ey[X] (RatFn Ey) p) =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p.map (chB_aux_psi : Ey →+* RatFunc ℚ)) := by
  simp [chB_aux_Phi]

/-- `chB_aux_Phi` on constants. -/
theorem chB_aux_Phi_C (c : Ey) :
    chB_aux_Phi (algebraMap Ey (RatFn Ey) c) =
      algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) (chB_aux_psi c) := by
  rw [IsScalarTower.algebraMap_apply Ey Ey[X] (RatFn Ey), chB_aux_Phi_algebraMap,
    Polynomial.algebraMap_apply, Polynomial.map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rfl

/-- `chB_aux_Phi t = t`. -/
theorem chB_aux_Phi_t : chB_aux_Phi tE = RatFunc.X := by
  rw [tE, ratVar, chB_aux_Phi_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

/-- `chB_aux_psi y = y`. -/
theorem chB_aux_psi_y : chB_aux_psi yE = RatFunc.X := by
  rw [yE, ratVar, AlgEquiv.commutes, RatFunc.algebraMap_X]

/-- `chB_aux_Phi` intertwines `d/dt`. -/
theorem chB_aux_Phi_deriv (x : RatFn Ey) :
    chB_aux_Phi (ratDeriv Ey x) = cubAX_abs_ratDeriv (RatFunc ℚ) (chB_aux_Phi x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective Ey[X] x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  change chB_aux_Phi (fracDerFun _ _) = _
  rw [fracDerFun_div _ a b hb0, map_div₀, map_sub, map_mul, map_mul, map_pow,
    chB_aux_Phi_algebraMap, chB_aux_Phi_algebraMap, chB_aux_Phi_algebraMap,
    chB_aux_Phi_algebraMap, map_div₀, chB_aux_Phi_algebraMap, chB_aux_Phi_algebraMap,
    Derivation.leibniz_div, cubAX_abs_ratDeriv_algebraMap,
    cubAX_abs_ratDeriv_algebraMap, Polynomial.derivative'_apply, Polynomial.derivative'_apply,
    Polynomial.derivative_map, Polynomial.derivative_map, smul_eq_mul, smul_eq_mul]
  ring

section Transport

variable {K L K' L' : Type*} [Field K] [Field L] [Field K'] [Field L'] [Algebra K L]
  [Algebra K' L']

/-- A ring isomorphism `Φ : L ≃+* L'` over an isomorphism `ψ : K ≃+* K'` of the base fields sends
`K(S)` onto `K'(Φ S)`. -/
theorem chB_aux_mem_adjoin_iff (ψ : K ≃+* K') (Φ : L ≃+* L')
    (h : ∀ c, Φ (algebraMap K L c) = algebraMap K' L' (ψ c)) (S : Set L) (x : L) :
    x ∈ IntermediateField.adjoin K S ↔ Φ x ∈ IntermediateField.adjoin K' (Φ '' S) := by
  rw [← IntermediateField.mem_toSubfield, ← IntermediateField.mem_toSubfield,
    IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
  have himg : (Φ : L →+* L') '' (Set.range (algebraMap K L) ∪ S) =
      Set.range (algebraMap K' L') ∪ Φ '' S := by
    rw [Set.image_union]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, RingHom.coe_coe]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨ψ c, (h c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨ψ.symm c, rfl⟩, by rw [h, RingEquiv.apply_symm_apply]⟩
  rw [← himg, ← RingHom.map_field_closure, Subfield.mem_map]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    rwa [← Φ.injective hzx]

/-- Conjugation by a ring isomorphism `Φ : L ≃+* L'` matching two intermediate fields identifies
their Galois groups. -/
noncomputable def chB_aux_galConj (F : IntermediateField K L) (F' : IntermediateField K' L')
    (Φ : L ≃+* L') (hF : ∀ x, x ∈ F ↔ Φ x ∈ F') : (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L') where
  toFun τ := AlgEquiv.ofCommutes (Φ.symm.trans (τ.toRingEquiv.trans Φ)) fun y ↦ by
    have hy : Φ.symm y ∈ F := (hF _).2 (by rw [RingEquiv.apply_symm_apply]; exact y.2)
    have h := τ.commutes ⟨Φ.symm y, hy⟩
    simp only [IntermediateField.algebraMap_apply] at h ⊢
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h, RingEquiv.apply_symm_apply]
  invFun τ := AlgEquiv.ofCommutes (Φ.trans (τ.toRingEquiv.trans Φ.symm)) fun y ↦ by
    have hy : Φ y ∈ F' := (hF _).1 y.2
    have h := τ.commutes ⟨Φ y, hy⟩
    simp only [IntermediateField.algebraMap_apply] at h ⊢
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h, RingEquiv.symm_apply_apply]
  left_inv τ := by
    ext x
    simp
  right_inv τ := by
    ext x
    simp
  map_mul' τ τ' := by
    ext x
    simp

/-- `chB_aux_galConj` on elements. -/
theorem chB_aux_galConj_apply (F : IntermediateField K L) (F' : IntermediateField K' L')
    (Φ : L ≃+* L') (hF : ∀ x, x ∈ F ↔ Φ x ∈ F') (τ : L ≃ₐ[F] L) (x : L) :
    chB_aux_galConj F F' Φ hF τ (Φ x) = Φ (τ x) := by
  simp [chB_aux_galConj]

/-- A ring isomorphism matching two intermediate fields restricts to an isomorphism between
them. -/
def chB_aux_restrict (F : IntermediateField K L) (F' : IntermediateField K' L')
    (Φ : L ≃+* L') (hF : ∀ x, x ∈ F ↔ Φ x ∈ F') : F ≃+* F' where
  toFun x := ⟨Φ x, (hF x).1 x.2⟩
  invFun y := ⟨Φ.symm y, (hF _).2 (by rw [RingEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

/-- Traces over matched intermediate fields correspond under `Φ`. -/
theorem chB_aux_trace_restrict (F : IntermediateField K L) (F' : IntermediateField K' L')
    (Φ : L ≃+* L') (hF : ∀ x, x ∈ F ↔ Φ x ∈ F') (x : L) :
    Φ (Algebra.trace F L x) = Algebra.trace F' L' (Φ x) := by
  rw [Algebra.trace_eq_of_equiv_equiv (chB_aux_restrict F F' Φ hF) Φ (by ext; rfl) x]
  change Φ (Φ.symm _) = _
  rw [RingEquiv.apply_symm_apply]

end Transport

/-- A cyclotomic extension of `A` is a cyclotomic extension of any ring `A'` isomorphic to `A`,
through the isomorphism. -/
theorem chB_aux_isCyclotomic {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A B] (Φ : A ≃+* A') (S : Set ℕ) [IsCyclotomicExtension S A B] :
    @IsCyclotomicExtension S A' B _ _ ((algebraMap A B).comp Φ.symm.toRingHom).toAlgebra := by
  let _ : Algebra A' B := ((algebraMap A B).comp Φ.symm.toRingHom).toAlgebra
  have hr : Set.range (algebraMap A' B) = Set.range (algebraMap A B) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.coe_comp]
    exact Φ.symm.surjective.range_comp _
  refine ⟨fun hn hn' ↦ IsCyclotomicExtension.exists_isPrimitiveRoot A B hn hn', fun x ↦ ?_⟩
  rw [Algebra.mem_adjoin_iff, hr, ← Algebra.mem_adjoin_iff]
  exact IsCyclotomicExtension.adjoin_roots x

/-! ### The magnetic coordinates in both models -/

/-- `ψ(1 - y) = 1 - y`. -/
theorem chB_aux_psi_yc : chB_aux_psi (1 - yE) = p2B_yc := by
  rw [map_sub, map_one, chB_aux_psi_y, p2B_yc]

/-- `Φ` on the constant `1 - y`. -/
theorem chB_aux_Phi_yc :
    chB_aux_Phi (algebraMap Ey (RatFn Ey) (1 - yE)) = RatFunc.C p2B_yc := by
  rw [chB_aux_Phi_C, chB_aux_psi_yc, RatFunc.algebraMap_eq_C]

/-- `Φ u = u`. -/
theorem chB_aux_Phi_u : chB_aux_Phi uE = p2B_u (RatFunc ℚ) := by
  rw [uE, map_div₀, map_sub, map_add, map_one, chB_aux_Phi_t, p2B_u]

/-- `Φ ξ = ξ`. -/
theorem chB_aux_Phi_xi : chB_aux_Phi xiE = p2B_xi p2B_yc := by
  rw [xiE, map_div₀, map_mul, map_pow, map_add, map_one, chB_aux_Phi_t, chB_aux_Phi_yc, p2B_xi,
    p2B_s, mul_div_assoc]

/-- `E(ξ)` in both models. -/
theorem chB_aux_mem_xiField (x : RatFn Ey) :
    x ∈ xiField ↔ chB_aux_Phi x ∈ p2B_xiField p2B_yc := by
  rw [xiField, chB_aux_mem_adjoin_iff (chB_aux_psi : Ey ≃+* RatFunc ℚ) chB_aux_Phi
    (fun c ↦ chB_aux_Phi_C c), Set.image_singleton, chB_aux_Phi_xi]

/-- `∂_ξ x = (1 + t)³/((1 - y)(1 - t)) ∂_t x`. -/
theorem chB_aux_dXi_apply (x : RatFn Ey) :
    dXi x = (1 + tE) ^ 3 / (algebraMap Ey (RatFn Ey) (1 - yE) * (1 - tE)) * ratDeriv Ey x := by
  unfold dXi intDer
  rw [Derivation.mk_coe]
  rfl

/-- `Φ` intertwines the derivations `∂_ξ`. -/
theorem chB_aux_Phi_dXi (x : RatFn Ey) :
    chB_aux_Phi (dXi x) = p2B_dxi p2B_yc (chB_aux_Phi x) := by
  rw [chB_aux_dXi_apply, p2B_dxi_apply, map_mul, chB_aux_Phi_deriv, map_div₀, map_pow, map_add,
    map_one, map_mul, chB_aux_Phi_yc, map_sub, map_one, chB_aux_Phi_t]

/-- The automorphism `σ : t ↦ t⁻¹` of `E(t)` over `E`. -/
noncomputable def chB_aux_sigma : RatFn Ey ≃ₐ[Ey] RatFn Ey :=
  AlgEquiv.ofCommutes (chB_aux_Phi.trans ((p2B_sigma (RatFunc ℚ)).toRingEquiv.trans
    chB_aux_Phi.symm)) fun c ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, chB_aux_Phi_C, AlgEquiv.coe_toRingEquiv,
        AlgEquiv.commutes, RingEquiv.symm_apply_eq, chB_aux_Phi_C]

/-- `Φ σ = σ Φ`. -/
theorem chB_aux_Phi_sigma (x : RatFn Ey) :
    chB_aux_Phi (chB_aux_sigma x) = p2B_sigma (RatFunc ℚ) (chB_aux_Phi x) := by
  simp [chB_aux_sigma]

/-- `σ` commutes with `∂_ξ`. -/
theorem chB_aux_sigma_dXi (x : RatFn Ey) : chB_aux_sigma (dXi x) = dXi (chB_aux_sigma x) := by
  apply chB_aux_Phi.injective
  rw [chB_aux_Phi_sigma, chB_aux_Phi_dXi, chB_aux_Phi_dXi, chB_aux_Phi_sigma]
  have h : p2B_sigmaXi p2B_yc ∈ p2PV_dGal (p2B_xiField p2B_yc) (fun _ : Unit ↦ p2B_dxi p2B_yc) := by
    rw [p2B_fixed_dGal_eq_top _ p2B_yc_ne_zero]
    exact Subgroup.mem_top _
  exact h () (chB_aux_Phi x)

/-- `σ x = x` exactly on `E(ξ)`. -/
theorem chB_aux_sigma_eq_self_iff (x : RatFn Ey) : chB_aux_sigma x = x ↔ x ∈ xiField := by
  rw [chB_aux_mem_xiField, ← p2B_sigma_eq_self_iff _ p2B_yc_ne_zero, ← chB_aux_Phi_sigma,
    chB_aux_Phi.injective.eq_iff]

/-- The constants of `∂_ξ` are the elements of `E`. -/
theorem chB_aux_dXi_eq_zero_iff (x : RatFn Ey) :
    dXi x = 0 ↔ x ∈ Set.range (algebraMap Ey (RatFn Ey)) := by
  have h := congrArg (fun S : Subfield (RatFunc (RatFunc ℚ)) ↦ chB_aux_Phi x ∈ S)
    (p2B_constants_dxi p2B_yc p2B_yc_ne_zero)
  simp only [p2PV_mem_constants, RingHom.mem_fieldRange, forall_const, eq_iff_iff] at h
  rw [← chB_aux_Phi.map_eq_zero_iff, chB_aux_Phi_dXi, h]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨chB_aux_psi.symm c, chB_aux_Phi.injective ?_⟩
    rw [chB_aux_Phi_C, ← hc]
    simp
  · rintro ⟨c, rfl⟩
    exact ⟨chB_aux_psi c, (chB_aux_Phi_C c).symm⟩

/-! ### The cyclotomic norms in both models -/

/-- A norm `Nm Q(ζ t)` from a cyclotomic extension of `E(t)` is the library's
`p2B_cycFactor`. -/
theorem chB_aux_Phi_norm (Q : Ey[X]) {d : ℕ} [NeZero d] (M : Type*) [Field M]
    [Algebra (RatFn Ey) M] [IsCyclotomicExtension {d} (RatFn Ey) M] {ζ : M}
    (hζ : IsPrimitiveRoot ζ d) :
    chB_aux_Phi (Algebra.norm (RatFn Ey) (evalRot Q ζ)) =
      p2B_cycFactor (RatFunc ℚ) (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)) d := by
  let _ : Algebra (RatFunc (RatFunc ℚ)) M :=
    ((algebraMap (RatFn Ey) M).comp chB_aux_Phi.symm.toRingHom).toAlgebra
  have _ := chB_aux_isCyclotomic chB_aux_Phi {d} (B := M)
  have hirr := p2B_cyclotomic_irreducible d (Nat.pos_of_ne_zero (NeZero.ne d))
  have he : (algebraMap (RatFunc (RatFunc ℚ)) M).comp (chB_aux_Phi : RatFn Ey →+* _) =
      ((RingEquiv.refl M : M ≃+* M) : M →+* M).comp (algebraMap (RatFn Ey) M) :=
    RingHom.ext fun c ↦ by simp [RingHom.algebraMap_toAlgebra]
  rw [Algebra.norm_eq_of_equiv_equiv chB_aux_Phi (RingEquiv.refl M) he,
    RingEquiv.apply_symm_apply, ← p2B_cycFactor_eq hirr hζ]
  congr 1
  rw [RingEquiv.refl_apply, evalRot, p2B_evalRot, eval₂_map]
  congr 1
  · refine RingHom.ext fun c ↦ ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.algebraMap_toAlgebra,
      RingHom.coe_coe]
    congr 1
    rw [eq_comm]
    change chB_aux_Phi.symm _ = _
    rw [RingEquiv.symm_apply_eq, chB_aux_Phi_C]
  · simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply]
    congr 2
    rw [← chB_aux_Phi_t]
    exact (chB_aux_Phi.symm_apply_apply tE).symm

/-- `Φ 𝒞_m[Q] = 𝒞_m[ψ Q]`. -/
theorem chB_aux_Phi_cycNorm (Q : Ey[X]) (m : ℕ) :
    chB_aux_Phi (cycNorm Q m) =
      p2B_cycNorm (RatFunc ℚ) (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)) m := by
  rw [cycNorm, p2B_cycNorm, map_prod]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
  have _ : NeZero d := ⟨hd0⟩
  rw [cycFactor, dite_eq_right_of_eq_false (eq_false hd0)]
  exact chB_aux_Phi_norm Q _ (IsCyclotomicExtension.zeta_spec d _ _)

/-- `logDerivCoeff` is the library's `p2B_H`. -/
theorem chB_aux_logDerivCoeff {R : Type*} [CommRing R] (Q : R[X]) (m : ℕ) :
    logDerivCoeff Q m = p2B_H Q m := rfl

/-- `ψ⁻¹ ψ Q = Q`. -/
theorem chB_aux_map_psi_symm (Q : Ey[X]) :
    (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)).map (chB_aux_psi.symm : RatFunc ℚ →+* Ey) = Q := by
  have h : (chB_aux_psi.symm : RatFunc ℚ →+* Ey).comp (chB_aux_psi : Ey →+* RatFunc ℚ) =
      RingHom.id Ey := RingHom.ext fun c ↦ by simp
  rw [Polynomial.map_map, h, Polynomial.map_id]

/-- `ψ ψ⁻¹ P = P`. -/
theorem chB_aux_map_psi_symm' (P : (RatFunc ℚ)[X]) :
    (P.map (chB_aux_psi.symm : RatFunc ℚ →+* Ey)).map (chB_aux_psi : Ey →+* RatFunc ℚ) = P := by
  have h : (chB_aux_psi : Ey →+* RatFunc ℚ).comp (chB_aux_psi.symm : RatFunc ℚ →+* Ey) =
      RingHom.id (RatFunc ℚ) := RingHom.ext fun c ↦ by simp
  rw [Polynomial.map_map, h, Polynomial.map_id]

/-- The formal logarithm commutes with ring maps. -/
theorem chB_aux_logOf_map {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →+* B) (g : A⟦X⟧) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (PowerSeries.map f g) = PowerSeries.map f (PowerSeries.logOf g) := by
  have hs : PowerSeries.HasSubst (g - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hg, map_one, sub_self])
  have h := PowerSeries.map_subst hs (h := f) (PowerSeries.log A)
  rw [PowerSeries.map_log, map_sub, map_one] at h
  rw [PowerSeries.logOf, PowerSeries.logOf]
  exact h.symm

/-- **C2 (Theorem `thm:cyclo`, cyclotomic norm extraction).** Let `E = ℚ(y)`, `Q ∈ E[t]` with
`Q(0) = 1`, and `m ≥ 1`. Then `𝒞_m[Q] = ∏_{d ∣ m} Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)` is a polynomial
in `t` with constant term one, `log 𝒞_m[Q] = Σ_{r ≥ 1} H_{rm}[Q] t^{rm}/r` (eq:cyclo), and
`H_m[Q] = [t^m] 𝒞_m[Q]`. -/
theorem cyclotomic_norm_extraction (Q : Ey[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : Ey[X], algebraMap Ey[X] (RatFn Ey) P = cycNorm Q m ∧ P.coeff 0 = 1 ∧
      PowerSeries.logOf (P : Ey⟦X⟧) = PowerSeries.mk (fun n ↦
        if m ∣ n then ((n / m : ℕ) : Ey)⁻¹ * logDerivCoeff Q n else 0) ∧
      logDerivCoeff Q m = P.coeff m := by
  have hQ' : (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)).coeff 0 = 1 := by
    rw [coeff_map, hQ, map_one]
  have hH : ∀ n, (chB_aux_psi.symm : RatFunc ℚ →+* Ey)
      (p2B_H (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)) n) = logDerivCoeff Q n := fun n ↦ by
    rw [← p2B_H_map _ _ hQ' n, chB_aux_map_psi_symm, chB_aux_logDerivCoeff]
  have hP := p2B_cyclo_paper_poly (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)) m hm
  refine ⟨(p2B_cycPoly (RatFunc ℚ) (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)) m).map
    (chB_aux_psi.symm : RatFunc ℚ →+* Ey), ?_, ?_, ?_, ?_⟩
  · apply chB_aux_Phi.injective
    rw [chB_aux_Phi_algebraMap, chB_aux_map_psi_symm', chB_aux_Phi_cycNorm, hP.1]
  · rw [coeff_map, hP.2 hQ', map_one]
  · rw [Polynomial.polynomial_map_coe, chB_aux_logOf_map _ _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hP.2 hQ']),
      p2B_cyclo_paper_log _ hQ' m hm]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs
    · rw [RatFunc.smul_eq_C_smul, Algebra.smul_def, map_mul, hH, RingHom.coe_coe,
        AlgEquiv.commutes, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, map_inv₀,
        map_natCast]
    · exact map_zero _
  · rw [coeff_map, p2B_cyclo_paper _ hQ' m hm, hH]

/-- The Galois group of `E(t)/E(ξ)` is `{1, σ}`. -/
theorem chB_aux_gal_cases (τ : RatFn Ey ≃ₐ[xiField] RatFn Ey) :
    (∀ x, τ x = x) ∨ ∀ x, τ x = chB_aux_sigma x := by
  rcases p2B_fixed_gal p2B_yc p2B_yc_ne_zero
    (chB_aux_galConj xiField (p2B_xiField p2B_yc) chB_aux_Phi chB_aux_mem_xiField τ) with h | h
  · left
    intro x
    apply chB_aux_Phi.injective
    rw [← chB_aux_galConj_apply xiField _ _ chB_aux_mem_xiField, h]
    rfl
  · right
    intro x
    apply chB_aux_Phi.injective
    rw [← chB_aux_galConj_apply xiField _ _ chB_aux_mem_xiField, h, chB_aux_Phi_sigma]
    rfl

/-- `E(ξ)(u) = E(t)`. -/
theorem chB_aux_adjoin_u : IntermediateField.adjoin xiField {uE} = ⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := Ey),
    IntermediateField.adjoin_adjoin_left, eq_top_iff]
  intro x _
  rw [chB_aux_mem_adjoin_iff (chB_aux_psi : Ey ≃+* RatFunc ℚ) chB_aux_Phi
    (fun c ↦ chB_aux_Phi_C c), Set.image_union, Set.image_singleton, Set.image_singleton,
    chB_aux_Phi_xi, chB_aux_Phi_u, ← IntermediateField.adjoin_adjoin_left,
    p2B_fixed_paper.2.2.2.2.2.1, IntermediateField.restrictScalars_top]
  trivial

/-- `∂_ξ u = -2/(1 - y - 4ξ) u`. -/
theorem chB_aux_dXi_u :
    dXi uE = -2 / (algebraMap Ey (RatFn Ey) (1 - yE) - 4 * xiE) * uE := by
  apply chB_aux_Phi.injective
  rw [chB_aux_Phi_dXi, chB_aux_Phi_u, p2B_dxi_u, map_mul, map_div₀, map_neg, map_ofNat, map_sub,
    map_mul, map_ofNat, chB_aux_Phi_yc, chB_aux_Phi_xi, chB_aux_Phi_u]

/-- `u ≠ 0`. -/
theorem chB_aux_u_ne_zero : uE ≠ 0 := by
  intro h
  have h2 := congrArg chB_aux_Phi h
  rw [chB_aux_Phi_u, map_zero, p2B_u] at h2
  exact div_ne_zero (p2B_one_sub_X_ne_zero _) (p2B_one_add_X_ne_zero _) h2

/-- An `E`-automorphism of `E(t)` is determined by the image of `t`. -/
theorem chB_aux_algEquiv_ext (τ τ' : RatFn Ey ≃ₐ[Ey] RatFn Ey) (h : τ tE = τ' tE) : τ = τ' := by
  have key : (τ : RatFn Ey →+* RatFn Ey) = (τ' : RatFn Ey →+* RatFn Ey) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Ey[X])
    apply Polynomial.ringHom_ext
    · intro a
      have hCa : algebraMap Ey[X] (RatFn Ey) (C a) = algebraMap Ey (RatFn Ey) a := by
        rw [IsScalarTower.algebraMap_apply Ey Ey[X] (RatFn Ey), Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, hCa,
        AlgEquiv.commutes]
    · exact h
  exact AlgEquiv.ext fun x ↦ congrArg (fun f : RatFn Ey →+* RatFn Ey ↦ f x) key

/-- The coefficient `-2/(1 - y - 4ξ)` of (eq:magnetic-pv) as an element of `E(t)`. -/
theorem chB_aux_coeff_coe :
    ((-2 / (algebraMap Ey xiField (1 - yE) - 4 * IntermediateField.AdjoinSimple.gen Ey xiE) :
      xiField) : RatFn Ey) = -2 / (algebraMap Ey (RatFn Ey) (1 - yE) - 4 * xiE) := by
  rw [← IntermediateField.algebraMap_apply, map_div₀, map_neg, map_ofNat, map_sub, map_mul,
    map_ofNat, ← IsScalarTower.algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]

/-- The Picard–Vessiot clause of `thm:fixed`. -/
theorem chB_aux_pv :
    IsPicardVessiot xiField (fun _ : Unit ↦ dXi)
      (fun _ : Unit ↦ (Matrix.of fun _ _ ↦
        (-2 / (algebraMap Ey xiField (1 - yE) - 4 * IntermediateField.AdjoinSimple.gen Ey xiE)) :
          Matrix (Fin 1) (Fin 1) xiField)) := by
  refine ⟨fun _ b ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have hb : dXi (b : RatFn Ey) ∈ xiField := (chB_aux_mem_xiField _).2 (by
      rw [chB_aux_Phi_dXi]
      exact p2B_dxi_mem_xiField _ _ ((chB_aux_mem_xiField _).1 b.2))
    exact ⟨⟨_, hb⟩, rfl⟩
  · refine ⟨Matrix.of fun _ _ ↦ uE, ?_, fun _ ↦ ?_, ?_⟩
    · rw [Matrix.det_unique]
      exact isUnit_iff_ne_zero.mpr chB_aux_u_ne_zero
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
        Finset.sum_singleton, IntermediateField.algebraMap_apply, chB_aux_coeff_coe, chB_aux_dXi_u]
    · simp only [Matrix.of_apply, Set.range_const]
      exact chB_aux_adjoin_u
  · obtain ⟨c, rfl⟩ := (chB_aux_dXi_eq_zero_iff x).1 (hx ())
    exact ⟨algebraMap Ey xiField c, rfl⟩
/-- **C5 (Theorem `thm:fixed`, fixed field of spin reversal).** Let `σ` be the automorphism of
`E(t)` over `E = ℚ(y)` with `σ(t) = t⁻¹` (it exists and is unique). Then `E(t)^{⟨σ⟩} = E(ξ)`, `[E(t)
: E(ξ)] = 2` and `Gal(E(t)/E(ξ)) ≅ C₂` (eq:fixed); `σ(u) = -u`, `u² = 1 - 4ξ/(1 - y)` and `E(t) =
E(ξ)(u)` (eq:anti). With the derivation `∂_ξ` of (eq:magnetic-derivation), `E(t)` is a
Picard–Vessiot extension of `E(ξ)` for `∂_ξ u = -2u/(1 - y - 4ξ)` (eq:magnetic-pv); its field of
constants is `E` and its differential Galois group is generated by `σ`. -/
theorem magnetic_fixed_field :
    ∃ σ : RatFn Ey ≃ₐ[Ey] RatFn Ey, σ tE = tE⁻¹ ∧
      (∀ τ : RatFn Ey ≃ₐ[Ey] RatFn Ey, τ tE = tE⁻¹ → τ = σ) ∧
      IntermediateField.fixedField (Subgroup.zpowers σ) = xiField ∧
      Module.finrank xiField (RatFn Ey) = 2 ∧
      Nonempty ((RatFn Ey ≃ₐ[xiField] RatFn Ey) ≃* Multiplicative (ZMod 2)) ∧
      σ uE = -uE ∧ uE ^ 2 = 1 - 4 * xiE / algebraMap Ey (RatFn Ey) (1 - yE) ∧
      IntermediateField.adjoin xiField {uE} = ⊤ ∧
      dXi uE = -2 / (algebraMap Ey (RatFn Ey) (1 - yE) - 4 * xiE) * uE ∧
      (∃ a : xiField,
        (a : RatFn Ey) = -2 / (algebraMap Ey (RatFn Ey) (1 - yE) - 4 * xiE) ∧
        IsPicardVessiot xiField (fun _ : Unit ↦ dXi)
          (fun _ : Unit ↦ (Matrix.of fun _ _ ↦ a : Matrix (Fin 1) (Fin 1) xiField))) ∧
      (pvConstants (fun _ : Unit ↦ dXi) : Set (RatFn Ey)) =
        Set.range (algebraMap Ey (RatFn Ey)) ∧
      (∀ τ : RatFn Ey ≃ₐ[xiField] RatFn Ey,
        τ ∈ diffGaloisGroup xiField (fun _ : Unit ↦ dXi) ↔ (∀ x, τ x = x) ∨ ∀ x, τ x = σ x) ∧
      ∃ τ ∈ diffGaloisGroup xiField (fun _ : Unit ↦ dXi), ∀ x, τ x = σ x := by
  have hpaper := p2B_fixed_paper
  have hdiff : ∀ τ : RatFn Ey ≃ₐ[xiField] RatFn Ey,
      τ ∈ diffGaloisGroup xiField (fun _ : Unit ↦ dXi) ↔
        (∀ x, τ x = x) ∨ ∀ x, τ x = chB_aux_sigma x := by
    intro τ
    refine ⟨fun _ ↦ chB_aux_gal_cases τ, ?_⟩
    rintro (h | h) i x
    · rw [h, h]
    · rw [h, h, chB_aux_sigma_dXi]
  let σXi : RatFn Ey ≃ₐ[xiField] RatFn Ey :=
    AlgEquiv.ofCommutes chB_aux_sigma.toRingEquiv fun b ↦ (chB_aux_sigma_eq_self_iff b).2 b.2
  have hσt : chB_aux_sigma tE = tE⁻¹ := chB_aux_Phi.injective (by
    rw [chB_aux_Phi_sigma, chB_aux_Phi_t, p2B_sigma_X, map_inv₀, chB_aux_Phi_t])
  refine ⟨chB_aux_sigma, hσt, fun τ hτ ↦ chB_aux_algEquiv_ext τ _ (by rw [hτ, hσt]), ?_, ?_, ?_,
    ?_, ?_, chB_aux_adjoin_u, chB_aux_dXi_u,
    ⟨-2 / (algebraMap Ey xiField (1 - yE) - 4 * IntermediateField.AdjoinSimple.gen Ey xiE), ?_,
      chB_aux_pv⟩, ?_, hdiff, σXi, (hdiff σXi).2 (Or.inr fun x ↦ rfl), fun x ↦ rfl⟩
  · ext x
    rw [IntermediateField.mem_fixedField_iff, ← chB_aux_sigma_eq_self_iff]
    constructor
    · intro h
      exact h _ (Subgroup.mem_zpowers _)
    · intro h g hg
      have hle : Subgroup.zpowers chB_aux_sigma ≤
          MulAction.stabilizer (RatFn Ey ≃ₐ[Ey] RatFn Ey) x := by
        rw [Subgroup.zpowers_le]
        exact h
      exact hle hg
  · rw [← hpaper.2.1]
    exact Algebra.finrank_eq_of_equiv_equiv
      (chB_aux_restrict xiField (p2B_xiField p2B_yc) chB_aux_Phi chB_aux_mem_xiField)
      chB_aux_Phi (RingHom.ext fun _ ↦ rfl)
  · obtain ⟨e, -⟩ := hpaper.2.2.1
    exact ⟨(chB_aux_galConj xiField (p2B_xiField p2B_yc) chB_aux_Phi
      chB_aux_mem_xiField).trans e.symm⟩
  · apply chB_aux_Phi.injective
    rw [chB_aux_Phi_sigma, chB_aux_Phi_u, hpaper.2.2.2.1, map_neg, chB_aux_Phi_u]
  · apply chB_aux_Phi.injective
    rw [map_pow, chB_aux_Phi_u, hpaper.2.2.2.2.1, map_sub, map_one, map_div₀, map_mul, map_ofNat,
      chB_aux_Phi_xi, chB_aux_Phi_yc]
  · exact chB_aux_coeff_coe
  · ext x
    change (∀ _ : Unit, dXi x = 0) ↔ _
    rw [forall_const, chB_aux_dXi_eq_zero_iff]

/-- `K(x^q)` in both models of `K(x)`. -/
theorem chB_aux_mem_powField (K : Type*) [Field K] (q : ℕ) (x : RatFn K) :
    x ∈ IntermediateField.adjoin K {ratVar K ^ q} ↔
      FractionRing.algEquiv K[X] (RatFunc K) x ∈ p2B_powField K q := by
  have hX : FractionRing.algEquiv K[X] (RatFunc K) (ratVar K ^ q) = RatFunc.X ^ q := by
    rw [map_pow, ratVar, AlgEquiv.commutes, RatFunc.algebraMap_X]
  rw [chB_aux_mem_adjoin_iff (RingEquiv.refl K) (FractionRing.algEquiv K[X] (RatFunc K)).toRingEquiv
    (fun c ↦ ?_), Set.image_singleton]
  · exact Iff.of_eq (congrArg (fun z ↦ _ ∈ IntermediateField.adjoin K {z}) hX)
  · rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply K K[X] (RatFn K),
      IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    exact AlgEquiv.commutes _ _

/-- The cyclic trace in the challenge's model of `K(x)`, from the library's model. -/
theorem chB_aux_trace_coeff (K : Type*) [Field K] [CharZero K] (q : ℕ) (P : K[X])
    (k n : ℕ) (b : ℤ)
    (h : ((b : ℤ) : p2B_powField K q) = (q : p2B_powField K q)⁻¹ *
      Algebra.trace (p2B_powField K q) (RatFunc K)
        (algebraMap K[X] (RatFunc K) P / (RatFunc.X ^ k * (1 - RatFunc.X) ^ n))) :
    (q : RatFn K)⁻¹ * (Algebra.trace (IntermediateField.adjoin K {ratVar K ^ q}) (RatFn K)
      (algebraMap K[X] (RatFn K) P / (ratVar K ^ k * (1 - ratVar K) ^ n)) : RatFn K) =
      (b : RatFn K) := by
  apply (FractionRing.algEquiv K[X] (RatFunc K)).injective
  have h2 := congrArg (fun z : p2B_powField K q ↦ (z : RatFunc K)) h
  simp only [IntermediateField.coe_mul, IntermediateField.coe_inv] at h2
  rw [map_mul, map_intCast, map_inv₀, map_natCast]
  have hT := chB_aux_trace_restrict _ (p2B_powField K q)
    (FractionRing.algEquiv K[X] (RatFunc K)).toRingEquiv (chB_aux_mem_powField K q)
    (algebraMap K[X] (RatFn K) P / (ratVar K ^ k * (1 - ratVar K) ^ n))
  have hx : FractionRing.algEquiv K[X] (RatFunc K)
      (algebraMap K[X] (RatFn K) P / (ratVar K ^ k * (1 - ratVar K) ^ n)) =
      algebraMap K[X] (RatFunc K) P / (RatFunc.X ^ k * (1 - RatFunc.X) ^ n) := by
    rw [map_div₀, map_mul, map_pow, map_pow, map_sub, map_one, ratVar, AlgEquiv.commutes,
      AlgEquiv.commutes, RatFunc.algebraMap_X]
  simp only [AlgEquiv.coe_toRingEquiv] at hT
  rw [hT, hx]
  push_cast at h2
  exact h2.symm

/-- **C9 (eq:coefficients, a cyclic trace isolates each coefficient).** With `q = 2n + 1` and
`K_q = ℚ(ζ_q)`, for `0 ≤ k ≤ 2n`,
`a_{n,k} = q⁻¹ Tr_{K_q(y)/K_q(y^q)}(C_n(y)/(y^k (1 - y)^n))`, where `a_{n,k} = [y^k] B_n(y)`. -/
theorem coefficients_by_cyclic_trace (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) :
    ((2 * n + 1 : ℕ) : RatFn (CyclotomicField (2 * n + 1) ℚ))⁻¹ *
        (Algebra.trace
          (IntermediateField.adjoin (CyclotomicField (2 * n + 1) ℚ)
            {ratVar (CyclotomicField (2 * n + 1) ℚ) ^ (2 * n + 1)})
          (RatFn (CyclotomicField (2 * n + 1) ℚ))
          (algebraMap (CyclotomicField (2 * n + 1) ℚ)[X] (RatFn (CyclotomicField (2 * n + 1) ℚ))
              ((Cpoly n).map (algebraMap ℚ (CyclotomicField (2 * n + 1) ℚ))) /
            (ratVar (CyclotomicField (2 * n + 1) ℚ) ^ k *
              (1 - ratVar (CyclotomicField (2 * n + 1) ℚ)) ^ n)) :
          RatFn (CyclotomicField (2 * n + 1) ℚ)) =
      algebraMap ℚ (RatFn (CyclotomicField (2 * n + 1) ℚ)) ((Bpoly n).coeff k) := by
  rw [ch_Bpoly_eq n hn, coeff_map, eq_intCast, map_intCast, ch_Cpoly_eq n hn, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ (CyclotomicField (2 * n + 1) ℚ)).comp (Int.castRingHom ℚ))
      (Int.castRingHom (CyclotomicField (2 * n + 1) ℚ))]
  exact chB_aux_trace_coeff _ _ _ k n _ (p2H_coefficients_cyclotomic n hn k hk)

end IsingGalois
