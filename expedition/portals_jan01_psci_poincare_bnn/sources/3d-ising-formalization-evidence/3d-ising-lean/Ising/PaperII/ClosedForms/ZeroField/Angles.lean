import Ising.Shared.ClosedForms.Onsager.Closure

/-!
# Integrands that involve at most one angle (stage NoGoB, part B3)

An integrand `P` of an Onsager-type formula with `m` angles *involves* the angle `z_l`
(`noGoB_Involves P l`) if some monomial `t^e z^d` of `P` with nonzero coefficient has `d_l ≠ 0`.
If `P` involves at most one angle, the torus mean of `log P` over the `m` angles is a single
integral: `noGoB_reduce_oneAngle` produces a polynomial `Q` with Laurent-polynomial coefficients
in ONE angle, `Q(0, z) = 1`, with the same torus mean of the logarithm.

The proof uses the embedding `ℂ[z^{±1}] → ℂ[z_0^{±1}, …, z_{m-1}^{±1}]`, `z ↦ z_j`, induced by
an injective additive map `ι` of exponents (`AddMonoidAlgebra.mapDomainRingHom`): it commutes
with the formal logarithm and preserves the constant term in the angles
(`noGoB_torusMean_log_mapDomain`). For `m = 0` the same lemma embeds zero angles into one.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The polynomial `P` (in `n` couplings, with Laurent-polynomial coefficients in `m` angles)
involves the angle variable `z_l`: some monomial `t^e z^d` with nonzero coefficient has
`d_l ≠ 0`. -/
def noGoB_Involves {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m)) (l : Fin m) : Prop :=
  ∃ (e : Fin n →₀ ℕ) (d : Fin m →₀ ℤ), (P.coeff e).coeff d ≠ 0 ∧ d l ≠ 0

/-- The ring map `z^d ↦ z^{ι d}` of Laurent polynomials commutes with complex scalars. -/
theorem noGoB_mapDomain_smul {m m' : ℕ} (ι : (Fin m →₀ ℤ) →+ (Fin m' →₀ ℤ)) (c : ℂ)
    (x : onsager_Angle m) :
    AddMonoidAlgebra.mapDomainRingHom ℂ ι (c • x) =
      c • AddMonoidAlgebra.mapDomainRingHom ℂ ι x := by
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply]
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_smul]

/-- For an injective map `ι` of exponents the ring map `z^d ↦ z^{ι d}` preserves the constant
term in the angles (because `ι d = 0` only for `d = 0`). -/
theorem noGoB_coeff_zero_mapDomain {m m' : ℕ} (ι : (Fin m →₀ ℤ) →+ (Fin m' →₀ ℤ))
    (hι : Function.Injective ι) (x : onsager_Angle m) :
    (AddMonoidAlgebra.mapDomainRingHom ℂ ι x).coeff 0 = x.coeff 0 := by
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  have h := Finsupp.mapDomain_apply_of_injective hι x.coeff 0
  rwa [map_zero] at h

/-- Applying a ring map to the coefficients commutes with viewing a polynomial as a power
series. -/
theorem noGoB_coe_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (ε : R →+* S)
    (Q : MvPolynomial (Fin n) R) :
    ((MvPolynomial.map ε Q : MvPolynomial (Fin n) S) : MvPowerSeries (Fin n) S) =
      MvPowerSeries.map ε (Q : MvPowerSeries (Fin n) R) := by
  ext e
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map,
    MvPolynomial.coeff_coe]

/-- The coefficientwise ring map `z^d ↦ z^{ι d}` commutes with the formal logarithm
`log (1 + b)` of a series `b` without constant term. -/
theorem noGoB_log_subst_map {n m m' : ℕ} (ι : (Fin m →₀ ℤ) →+ (Fin m' →₀ ℤ))
    (b : onsager_Ser n m) (hb : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.log ℂ).subst (MvPowerSeries.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι) b) =
      MvPowerSeries.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι)
        ((PowerSeries.log ℂ).subst b) := by
  have hbs : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero hb
  have hbs' : PowerSeries.HasSubst
      (MvPowerSeries.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι) b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by rw [MvPowerSeries.constantCoeff_map, hb, map_zero])
  ext e : 1
  rw [MvPowerSeries.coeff_map, PowerSeries.coeff_subst hbs', PowerSeries.coeff_subst hbs,
    map_finsum _ (PowerSeries.coeff_subst_finite hbs _ e)]
  refine finsum_congr fun d ↦ ?_
  rw [← map_pow, MvPowerSeries.coeff_map]
  exact (noGoB_mapDomain_smul ι _ _).symm

/-- **An injective change of angle exponents does not change the torus mean of the logarithm.**
For an injective additive map `ι : ℤ^m → ℤ^{m'}` of exponents and `Q` with `Q(0, z) = 1`, the
torus mean of `log Q(t, z^ι)` over `m'` angles is the torus mean of `log Q` over `m` angles. -/
theorem noGoB_torusMean_log_mapDomain {n m m' : ℕ} (ι : (Fin m →₀ ℤ) →+ (Fin m' →₀ ℤ))
    (hι : Function.Injective ι) (Q : MvPolynomial (Fin n) (onsager_Angle m))
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    onsager_torusMean (onsager_log
      (MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι) Q)) =
      onsager_torusMean (onsager_log Q) := by
  have hb : MvPowerSeries.constantCoeff ((Q : onsager_Ser n m) - 1) = 0 := by
    rw [map_sub, map_one, onsager_lg_constantCoeff_coe, hQ, sub_self]
  have hlog : onsager_log (MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι) Q) =
      MvPowerSeries.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι) (onsager_log Q) := by
    unfold onsager_log
    rw [noGoB_coe_map, ← noGoB_log_subst_map ι _ hb, map_sub, map_one]
  rw [hlog]
  ext e
  rw [onsager_lg_coeff_torusMean, onsager_lg_coeff_torusMean, MvPowerSeries.coeff_map,
    noGoB_coeff_zero_mapDomain ι hι]

/-- The exponent map `ℤ → ℤ^m`, `d ↦ d e_j`, that puts the single angle at position `j`. -/
def noGoB_incl {m : ℕ} (j : Fin m) : (Fin 1 →₀ ℤ) →+ (Fin m →₀ ℤ) :=
  (Finsupp.singleAddHom j).comp (Finsupp.applyAddHom 0)

/-- The exponent map `ℤ^m → ℤ`, `d ↦ d_j`, that keeps only the angle at position `j`. -/
def noGoB_proj {m : ℕ} (j : Fin m) : (Fin m →₀ ℤ) →+ (Fin 1 →₀ ℤ) :=
  (Finsupp.singleAddHom 0).comp (Finsupp.applyAddHom j)

/-- The exponent map `d ↦ d e_j` is injective. -/
theorem noGoB_incl_injective {m : ℕ} (j : Fin m) : Function.Injective (noGoB_incl j) := by
  intro d d' h
  have h0 : d 0 = d' 0 := Finsupp.single_injective j h
  refine Finsupp.ext fun i ↦ ?_
  rw [Subsingleton.elim i 0, h0]

/-- An exponent `d ∈ ℤ^m` that vanishes away from position `j` is recovered from `d_j`. -/
theorem noGoB_incl_proj {m : ℕ} (j : Fin m) (d : Fin m →₀ ℤ) (hd : ∀ l, l ≠ j → d l = 0) :
    noGoB_incl j (noGoB_proj j d) = d := by
  ext l
  change (Finsupp.single j ((Finsupp.single (0 : Fin 1) (d j)) 0)) l = d l
  rw [Finsupp.single_eq_same]
  by_cases hl : l = j
  · rw [hl, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hl, hd l hl]

/-- A polynomial `P` that involves no angle other than `z_j` is the image, under `z ↦ z_j`, of
its own image under the projection of exponents `d ↦ d_j`. -/
theorem noGoB_map_incl_map_proj {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (j : Fin m) (hj : ∀ l : Fin m, noGoB_Involves P l → l = j) :
    MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ (noGoB_incl j))
      (MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ (noGoB_proj j)) P) = P := by
  ext e : 1
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain,
    ← Finsupp.mapDomain_comp]
  refine (Finsupp.mapDomain_congr rfl fun d hd ↦ ?_).trans Finsupp.mapDomain_id
  refine noGoB_incl_proj j d fun l hl ↦ ?_
  by_contra hdl
  exact hl (hj l ⟨e, d, Finsupp.mem_support_iff.mp hd, hdl⟩)

/-- Reduction to one angle when all involved angles are equal to a given `z_j`. -/
theorem noGoB_reduce_of_involves_eq {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (j : Fin m)
    (hj : ∀ l : Fin m, noGoB_Involves P l → l = j) :
    ∃ Q : MvPolynomial (Fin n) (onsager_Angle 1), MvPolynomial.constantCoeff Q = 1 ∧
      onsager_torusMean (onsager_log P) = onsager_torusMean (onsager_log Q) := by
  have hQ : MvPolynomial.constantCoeff
      (MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ (noGoB_proj j)) P) = 1 := by
    rw [MvPolynomial.constantCoeff_map, hP, map_one]
  refine ⟨MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ (noGoB_proj j)) P, hQ, ?_⟩
  rw [← noGoB_torusMean_log_mapDomain (noGoB_incl j) (noGoB_incl_injective j) _ hQ,
    noGoB_map_incl_map_proj P j hj]

/-- **Reduction to one angle.** If `P` (with `P(0, z) = 1`) involves at most one of its `m`
angle variables, there is a polynomial `Q` with Laurent-polynomial coefficients in one angle,
`Q(0, z) = 1`, such that the torus means of `log P` and `log Q` agree. -/
theorem noGoB_reduce_oneAngle {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1)
    (h1 : ∀ l l' : Fin m, noGoB_Involves P l → noGoB_Involves P l' → l = l') :
    ∃ Q : MvPolynomial (Fin n) (onsager_Angle 1), MvPolynomial.constantCoeff Q = 1 ∧
      onsager_torusMean (onsager_log P) = onsager_torusMean (onsager_log Q) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hι : Function.Injective (0 : (Fin 0 →₀ ℤ) →+ (Fin 1 →₀ ℤ)) :=
      Function.injective_of_subsingleton _
    refine ⟨MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ
      (0 : (Fin 0 →₀ ℤ) →+ (Fin 1 →₀ ℤ))) P, ?_,
      (noGoB_torusMean_log_mapDomain _ hι P hP).symm⟩
    rw [MvPolynomial.constantCoeff_map, hP, map_one]
  · by_cases h : ∃ l : Fin m, noGoB_Involves P l
    · obtain ⟨j, hj⟩ := h
      exact noGoB_reduce_of_involves_eq P hP j fun l hl ↦ h1 l j hl hj
    · exact noGoB_reduce_of_involves_eq P hP ⟨0, hm⟩ fun l hl ↦ absurd ⟨l, hl⟩ h

end

end Ising3D
