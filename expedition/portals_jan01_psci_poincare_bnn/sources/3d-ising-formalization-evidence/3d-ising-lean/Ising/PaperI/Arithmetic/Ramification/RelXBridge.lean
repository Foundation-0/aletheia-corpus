import Ising.PaperI.Arithmetic.Ramification.RelXTower

/-!
# Transport of the place at infinity along a change of coordinates

Generic tools for the bridge `combRD_deltaTilde_bridge`:

* `combRD_rel_intDegree_subst`: a ring endomorphism `β` of `𝔽₂(x)` with
  `β(x) = x(1+x)³` multiplies the degree by `4`;
* `combRD_rel_binf_iff`: if `F` has a unique place above `∞` and `g : F → 𝔽₂(x)` is a ring
  isomorphism with `g(O_∞) ⊆ O_∞` and `deg g(1/x) < 0`, then `g` carries `B_∞(F)` onto `O_∞`;
* `combRD_rel_bridge_delta`, `combRD_rel_bridge_eInf`: for a tower `F_K ⊆ F_L` and an
  isomorphism `F_L ≅ F'` carrying `F_K` onto `𝔽₂(x)` and `B_∞(F_K)` onto `O_∞`, the relative
  different exponent and ramification index at infinity of `F_L/F_K` are those of `F'/𝔽₂(x)`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open IsDedekindDomain

/-! ## Degrees under the substitution `x ↦ x(1+x)³` -/

/-- `deg(r^k) = k deg r` for a nonzero rational function. -/
theorem combRD_rel_intDegree_pow {r : 𝔽} (hr : r ≠ 0) (k : ℕ) :
    (r ^ k).intDegree = k * r.intDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hr) hr, ih]
    push_cast
    ring

/-- **Degrees under `x ↦ x(1+x)³`**: a ring endomorphism `β` of `𝔽₂(x)` with
`β(x) = x(1+x)³` satisfies `deg β(r) = 4 deg r`. -/
theorem combRD_rel_intDegree_subst (β : 𝔽 →+* 𝔽)
    (hβ : β RatFunc.X = RatFunc.X * (1 + RatFunc.X) ^ 3) (r : 𝔽) :
    (β r).intDegree = 4 * r.intDegree := by
  set Bp : 𝔸 := Polynomial.X * (1 + Polynomial.X) ^ 3 with hBp
  have hpoly : ∀ p : 𝔸, β (algebraMap 𝔸 𝔽 p) = algebraMap 𝔸 𝔽 (p.comp Bp) := by
    have h : β.comp (algebraMap 𝔸 𝔽) = (algebraMap 𝔸 𝔽).comp (Polynomial.compRingHom Bp) := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · have := RingHom.ext_zmod ((β.comp (algebraMap 𝔸 𝔽)).comp Polynomial.C)
          (((algebraMap 𝔸 𝔽).comp (Polynomial.compRingHom Bp)).comp Polynomial.C)
        exact congrArg (fun f : ZMod 2 →+* 𝔽 ↦ f a) this
      · simp only [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_X, hβ,
          Polynomial.coe_compRingHom, Polynomial.X_comp, hBp, map_mul, map_pow, map_add,
          map_one]
    intro p
    exact congrArg (fun f : 𝔸 →+* 𝔽 ↦ f p) h
  have hdeg : Bp.natDegree = 4 := by
    rw [hBp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero _ (by
      rw [add_comm]; exact Polynomial.X_add_C_ne_zero 1)), Polynomial.natDegree_pow,
      add_comm (1 : 𝔸), ← Polynomial.C_1, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X]
  have hBc : Bp ≠ Polynomial.C (Bp.coeff 0) := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [hdeg, Polynomial.natDegree_C] at this
    exact absurd this (by norm_num)
  have hcomp0 : ∀ p : 𝔸, p ≠ 0 → p.comp Bp ≠ 0 := by
    intro p hp h
    rcases Polynomial.comp_eq_zero_iff.mp h with h | h
    · exact hp h
    · exact hBc h.2
  have halg0 : ∀ p : 𝔸, p ≠ 0 → algebraMap 𝔸 𝔽 p ≠ 0 := fun p hp ↦
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔸 𝔽)).mpr hp
  by_cases hr : r = 0
  · rw [hr, map_zero, RatFunc.intDegree_zero, mul_zero]
  have hnum : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  conv_lhs => rw [← RatFunc.num_div_denom r]
  conv_rhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, hpoly, hpoly, RatFunc.intDegree_div (halg0 _ (hcomp0 _ hnum))
    (halg0 _ (hcomp0 _ hden)), RatFunc.intDegree_div (halg0 _ hnum) (halg0 _ hden),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, Polynomial.natDegree_comp, Polynomial.natDegree_comp, hdeg]
  push_cast
  ring

/-! ## Identifying the ring at infinity through an isomorphism -/

section Binf

variable {F : Type*} [Field F] [Algebra 𝔽 F] [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F]

omit [FiniteDimensional 𝔽 F] [Algebra.IsSeparable 𝔽 F] in
/-- `g` maps `B_∞(F)` into `O_∞` when it maps `O_∞` into itself (`O_∞` is integrally closed). -/
theorem combRD_rel_binf_map (g : F →+* 𝔽)
    (hgO : ∀ o : 𝔽, o ∈ combRD_Oinf → g (algebraMap 𝔽 F o) ∈ combRD_Oinf) {z : F}
    (hz : z ∈ combRD_Binf F) : g z ∈ combRD_Oinf := by
  let φ : ↥combRD_Oinf →+* ↥combRD_Oinf :=
    RingHom.codRestrict ((g.comp (algebraMap 𝔽 F)).comp combRD_Oinf.subtype) combRD_Oinf
      fun o ↦ hgO o o.2
  have h := IsIntegral.map_of_comp_eq φ g (RingHom.ext fun _ ↦ rfl) hz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

/-- **The ring at infinity through an isomorphism**: if `F` has one place above `∞` and the ring
isomorphism `g : F → 𝔽₂(x)` maps `O_∞` into `O_∞` and `1/x` to a function vanishing at `∞`, then
`z ∈ B_∞(F) ↔ g(z) ∈ O_∞`. -/
theorem combRD_rel_binf_iff (hF : combRD_InftyUniqTotal F) (g : F →+* 𝔽)
    (hgO : ∀ o : 𝔽, o ∈ combRD_Oinf → g (algebraMap 𝔽 F o) ∈ combRD_Oinf)
    (hgw : (g (algebraMap 𝔽 F RatFunc.X⁻¹)).intDegree < 0) (z : F) :
    z ∈ combRD_Binf F ↔ g z ∈ combRD_Oinf := by
  refine ⟨combRD_rel_binf_map g hgO, fun hgz ↦ ?_⟩
  obtain ⟨P, hP, -⟩ := hF
  have hA : ∀ u : F, P.valuation F u ≤ 1 → u ∈ combRD_Binf F := by
    intro u hu
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F u
      (fun Q ↦ by rw [hP Q]; exact hu)
    rw [← hb]
    exact b.2
  -- `w = 1/x` lies in the place `P`
  let w' : ↥(combRD_Binf F) := algebraMap ↥combRD_Oinf ↥(combRD_Binf F) combRD_relBase_w
  have hw'P : w' ∈ P.asIdeal := by
    have hPu : P.asIdeal.under ↥combRD_Oinf = IsLocalRing.maximalIdeal ↥combRD_Oinf :=
      IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal (Ideal.IsPrime.under _ _)
        (Ideal.IsIntegral.under_ne_bot _ P.ne_bot))
    have : combRD_relBase_w ∈ P.asIdeal.under ↥combRD_Oinf := by
      rw [hPu, combRD_relBase_maximalIdeal]
      exact Ideal.mem_span_singleton_self _
    exact this
  have hgu : ∀ u : ↥(combRD_Binf F), u ∈ P.asIdeal → u ≠ 0 → (g (u : F)).intDegree < 0 := by
    intro u hu hu0
    have hrad : u ∈ (Ideal.span {w'}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro J ⟨hJw, hJ⟩
      have hJ0 : J ≠ ⊥ := by
        intro h
        rw [h, Ideal.span_le, Set.singleton_subset_iff] at hJw
        have hw0 : w' ≠ 0 := by
          intro h0
          have := congrArg (fun b : ↥(combRD_Binf F) ↦ g (b : F)) h0
          simp only [ZeroMemClass.coe_zero, map_zero] at this
          have h1 : (g (algebraMap 𝔽 F RatFunc.X⁻¹)).intDegree = 0 := by
            rw [show algebraMap 𝔽 F RatFunc.X⁻¹ = ((w' : ↥(combRD_Binf F)) : F) from rfl, this,
              RatFunc.intDegree_zero]
          omega
        exact hw0 hJw
      have := hP ⟨J, hJ, hJ0⟩
      rw [← congrArg HeightOneSpectrum.asIdeal this] at hu
      exact hu
    obtain ⟨k, hk⟩ := hrad
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw'P)) hk))
    have hgb := combRD_rel_binf_map g hgO b.2
    have hval := congrArg (fun c : ↥(combRD_Binf F) ↦ g (c : F)) hb
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at hval
    have hgu0 : g (u : F) ≠ 0 := (map_ne_zero g).mpr (fun h ↦ hu0 (Subtype.ext h))
    have hgb0 : g (b : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hval
      exact pow_ne_zero k hgu0 hval.symm
    have hgw0 : g (w' : F) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hval
      exact pow_ne_zero k hgu0 hval.symm
    have h1 := congrArg RatFunc.intDegree hval
    rw [RatFunc.intDegree_mul hgb0 hgw0, combRD_rel_intDegree_pow hgu0] at h1
    have h2 := (combRD_relBase_mem_iff hgb0).mp hgb
    have h3 : (g (w' : F)).intDegree < 0 := hgw
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    nlinarith
  by_contra hz
  have hv : 1 < P.valuation F z := by
    by_contra h
    exact hz (hA z (not_lt.mp h))
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact absurd hv (not_lt.mpr zero_le)
  have hvi : P.valuation F z⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hv)).mpr hv
  have hzi : z⁻¹ ∈ combRD_Binf F := hA _ hvi.le
  have hzP : (⟨z⁻¹, hzi⟩ : ↥(combRD_Binf F)) ∈ P.asIdeal :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem P _).mp hvi
  have h := hgu _ hzP (fun h ↦ inv_ne_zero hz0 (congrArg Subtype.val h))
  have hgz0 : g z ≠ 0 := (map_ne_zero g).mpr hz0
  have h2 := (combRD_relBase_mem_iff hgz0).mp hgz
  simp only [map_inv₀, RatFunc.intDegree_inv] at h
  omega

end Binf

/-! ## The bridge for an abstract tower -/

section Bridge

variable {FK FL F' : Type*} [Field FK] [Field FL] [Algebra 𝔽 FK] [Algebra 𝔽 FL] [Algebra FK FL]
  [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK]
  [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL]
  [Algebra.IsSeparable FK FL] [Field F'] [Algebra 𝔽 F'] [FiniteDimensional 𝔽 F']
  [Algebra.IsSeparable 𝔽 F']
  (eK : FK ≃+* 𝔽) (eL : FL ≃+* F')
  (hc : ∀ z : FK, eL (algebraMap FK FL z) = algebraMap 𝔽 F' (eK z))
  (hB : ∀ z : FK, z ∈ combRD_Binf FK ↔ eK z ∈ combRD_Oinf)

/-- The isomorphism `B_∞(F_K) ≅ O_∞` induced by `eK`. -/
def combRD_rel_bridgeA : ↥(combRD_Binf FK) ≃+* ↥combRD_Oinf where
  toFun z := ⟨eK z, (hB z).mp z.2⟩
  invFun o := ⟨eK.symm o, (hB _).mpr (by rw [RingEquiv.apply_symm_apply]; exact o.2)⟩
  left_inv z := Subtype.ext (eK.symm_apply_apply _)
  right_inv o := Subtype.ext (eK.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul eK _ _)
  map_add' _ _ := Subtype.ext (map_add eK _ _)

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK]
  [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL]
  [Algebra.IsSeparable FK FL] [FiniteDimensional 𝔽 F'] [Algebra.IsSeparable 𝔽 F'] in
include hc in
/-- Compatibility of `combRD_rel_bridgeA` with `eL`. -/
theorem combRD_rel_bridgeA_comp :
    (algebraMap ↥combRD_Oinf F').comp (combRD_rel_bridgeA eK hB : ↥(combRD_Binf FK) →+* _) =
      (eL : FL →+* F').comp (algebraMap ↥(combRD_Binf FK) FL) :=
  RingHom.ext fun b ↦ (hc b).symm

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK]
  [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL]
  [Algebra.IsSeparable FK FL] [FiniteDimensional 𝔽 F'] [Algebra.IsSeparable 𝔽 F'] in
include hc in
/-- Compatibility of the inverse of `combRD_rel_bridgeA` with the inverse of `eL`. -/
theorem combRD_rel_bridgeA_comp_symm :
    (algebraMap ↥(combRD_Binf FK) FL).comp
        ((combRD_rel_bridgeA eK hB).symm : ↥combRD_Oinf →+* _) =
      (eL.symm : F' →+* FL).comp (algebraMap ↥combRD_Oinf F') := by
  refine RingHom.ext fun o ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.coe_toRingHom, eq_comm, RingEquiv.symm_apply_eq]
  show (algebraMap ↥combRD_Oinf F') o = eL (algebraMap FK FL (eK.symm o))
  rw [hc, RingEquiv.apply_symm_apply]
  rfl

include hc in
/-- The isomorphism of the relative ring `C` with `B_∞(F')` induced by `eL`. -/
def combRD_rel_bridgeB :
    ↥(integralClosure ↥(combRD_Binf FK) FL) ≃+* ↥(combRD_Binf F') where
  toFun z := ⟨eL z, IsIntegral.map_of_comp_eq _ _ (combRD_rel_bridgeA_comp eK eL hc hB) z.2⟩
  invFun z := ⟨eL.symm z,
    IsIntegral.map_of_comp_eq _ _ (combRD_rel_bridgeA_comp_symm eK eL hc hB) z.2⟩
  left_inv _ := Subtype.ext (eL.symm_apply_apply _)
  right_inv _ := Subtype.ext (eL.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul eL _ _)
  map_add' _ _ := Subtype.ext (map_add eL _ _)

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FK] [Algebra.IsSeparable 𝔽 FK]
  [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] [FiniteDimensional FK FL]
  [Algebra.IsSeparable FK FL] [FiniteDimensional 𝔽 F'] [Algebra.IsSeparable 𝔽 F'] in
include hc in
/-- Compatibility of the two bridge isomorphisms with the algebra maps. -/
theorem combRD_rel_bridgeB_alg (b : ↥(combRD_Binf FK)) :
    combRD_rel_bridgeB eK eL hc hB
        (algebraMap ↥(combRD_Binf FK) ↥(integralClosure ↥(combRD_Binf FK) FL) b) =
      algebraMap ↥combRD_Oinf ↥(combRD_Binf F') (combRD_rel_bridgeA eK hB b) :=
  Subtype.ext (hc b)

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] in
include hc hB in
/-- **The bridge for the different**: `δ(F_L/F_K) = δ(F'/𝔽₂(x))` at infinity. -/
theorem combRD_rel_bridge_delta : combRD_rel_delta FK FL = combRD_deltaInf F' :=
  (combRD_rel_iSup_diffExp_map (K := FK) (L := FL) (combRD_rel_bridgeA eK hB)
    (combRD_rel_bridgeB eK eL hc hB) (combRD_rel_bridgeB_alg eK eL hc hB)).symm

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] in
include hc hB in
/-- **The bridge for the ramification index** at infinity. -/
theorem combRD_rel_bridge_eInf :
    combRD_rel_eInf FK FL = ⨆ P : HeightOneSpectrum ↥(combRD_Binf F'),
      P.asIdeal.ramificationIdx ↥combRD_Oinf :=
  (combRD_rel_iSup_ramificationIdx_map (combRD_rel_bridgeA eK hB)
    (combRD_rel_bridgeB eK eL hc hB) (combRD_rel_bridgeB_alg eK eL hc hB)).symm

omit [Algebra 𝔽 FL] [IsScalarTower 𝔽 FK FL] [FiniteDimensional 𝔽 FL] [Algebra.IsSeparable 𝔽 FL] in
include hc hB in
/-- **The bridge for the places**: if `F'` has one place above `∞`, totally ramified, then the
relative ring `C` has one place, with relative ramification index `[F' : 𝔽₂(x)]`. -/
theorem combRD_rel_bridge_unique (h' : combRD_InftyUniqTotal F') :
    ∃ Q : HeightOneSpectrum ↥(integralClosure ↥(combRD_Binf FK) FL), (∀ Q', Q' = Q) ∧
      Q.asIdeal.ramificationIdx ↥(combRD_Binf FK) = Module.finrank 𝔽 F' := by
  obtain ⟨P, hP, he⟩ := h'
  let eB := combRD_rel_bridgeB eK eL hc hB
  let e := combRD_rel_hosEquiv (R := ↥(integralClosure ↥(combRD_Binf FK) FL))
    (S := ↥(combRD_Binf F')) eB
  refine ⟨e.symm P, fun Q ↦ ?_, ?_⟩
  · rw [← hP (e Q), e.symm_apply_apply]
  · have h := combRD_rel_ramificationIdx_map (combRD_rel_bridgeA eK hB) eB
      (combRD_rel_bridgeB_alg eK eL hc hB) (e.symm P)
    have h2 : (e (e.symm P)).asIdeal = P.asIdeal := by rw [Equiv.apply_symm_apply]
    rw [combRD_rel_hosEquiv_asIdeal] at h2
    rw [h2, he] at h
    exact h.symm

end Bridge

end

end Ising3D
