import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclic

set_option autoImplicit false

/-!
# Paper II, stage P2B: cyclotomic norm extraction (Theorem `thm:cyclo`)

Source: `sections/03-galois-construction.tex`, l.377-435 of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

For `E = ℚ(y)`, `Q ∈ E[t]` with `Q(0, y) = 1` and `m ≥ 1`, the paper sets
`𝒞_m[Q](t, y) = ∏_{d ∣ m} Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)` (eq:Cm) and proves
`log 𝒞_m[Q] = Σ_{r ≥ 1} H_{rm}[Q]/r · t^{rm}` and `H_m[Q] = [t^m] 𝒞_m[Q]` (eq:cyclo).

Encoding: `E(t) = RatFunc E`, `E(t)(ζ_d)` is any `IsCyclotomicExtension {d} (RatFunc E) L` with
any primitive `d`-th root (`p2B_cycFactor_eq`: the norm does not depend on these choices);
`p2B_cycNorm E Q m ∈ E(t)` is the product (eq:Cm), and `p2B_cycPoly E Q m ∈ E[t]` its
numerator. To take `[t^m]` and `log` one needs `𝒞_m[Q]` to be a polynomial in `t` with constant
term one; this is part of the statements (`p2B_cycNorm_eq_cycPoly`, `p2B_cycPoly_coeff_zero`).

The statements are proved for a field `E` of characteristic zero such that the cyclotomic
polynomials `Φ_d`, `d ∣ m`, are irreducible over `E(t)` — the property the paper's proof
establishes for `E = ℚ(y)` (`p2B_cyclotomic_irreducible`) and without which the statement is
false (over `E ∋ ζ_d` the norm is the identity). The versions for `E = ℚ(y)` carry no such
hypothesis (`p2B_cyclo_paper_*`).

From the proof, as separate statements:

* `p2B_irreducible_map_ratFunc`, `p2B_cyclotomic_irreducible`, `p2B_cyclotomic_finrank`: the
  cyclotomic polynomial stays irreducible over `E(t) = ℚ(y, t)`;
* `p2B_cyclotomic_gal`: `Gal(E(t)(ζ_d)/E(t)) ≅ (ℤ/dℤ)^×`; `p2B_cyclotomic_conjugates`: the
  conjugates of `ζ_d` are the roots of unity of order `d`;
* `p2B_cycFactor_conj`, `p2B_cycNorm_conj`, `p2B_allroots` (eq:allroots);
* `p2B_cycNorm_eq_cyclic_norm`: "this is the norm in (eq:cyclic-norm)";
* `p2B_cycFactor_one`: "the divisor `d = 1` contributes `Q(t, y)`".
-/

open Polynomial

namespace Ising3D

/-! ### Tools -/

/-- `Q(ζ t)` is compatible with homomorphisms of extensions of `E(t)`. -/
theorem p2B_evalRot_algHom {E : Type*} [Field E] {L L' : Type*} [Field L] [Field L']
    [Algebra (RatFunc E) L] [Algebra (RatFunc E) L'] (φ : L →ₐ[RatFunc E] L') (Q : E[X])
    (ζ : L) : φ (p2B_evalRot Q ζ) = p2B_evalRot Q (φ ζ) := by
  have h1 : (φ : L →+* L').comp ((algebraMap (RatFunc E) L).comp (algebraMap E (RatFunc E))) =
      (algebraMap (RatFunc E) L').comp (algebraMap E (RatFunc E)) := by
    ext x
    simp
  have h3 : φ ζ * algebraMap (RatFunc E) L' RatFunc.X =
      (φ : L →+* L') (ζ * algebraMap (RatFunc E) L RatFunc.X) := by
    simp
  rw [p2B_evalRot, p2B_evalRot, h3, ← h1, ← hom_eval₂]
  rfl

/-- The units of `ℤ/d` parametrise the primitive `d`-th roots of unity, by `a ↦ ζ^a`. -/
theorem p2B_prod_units {M : Type*} [CommRing M] [IsDomain M] {A : Type*} [CommMonoid A] {d : ℕ}
    [NeZero d] {ζ : M} (hζ : IsPrimitiveRoot ζ d) (F : M → A) :
    ∏ a : (ZMod d)ˣ, F (ζ ^ (a : ZMod d).val) = ∏ η ∈ primitiveRoots d M, F η := by
  have hd : 0 < d := NeZero.pos d
  refine Finset.prod_bij (fun a _ ↦ ζ ^ (a : ZMod d).val) ?_ ?_ ?_ ?_
  · intro a _
    exact (mem_primitiveRoots hd).mpr (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a))
  · intro a _ b _ hab
    have h := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab
    exact Units.ext (ZMod.val_injective d h)
  · intro η hη
    rw [mem_primitiveRoots hd] at hη
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
    have hcop : i.Coprime d := (hζ.pow_iff_coprime hd i).mp hη
    refine ⟨ZMod.unitOfCoprime i hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi]
  · intro a _
    rfl

/-- The `m`-th roots of unity `ζ^j`, `j < m`, are the roots of unity of order `d`, `d ∣ m`
("the union over `d ∣ m` is the set of all `m`-th roots of unity"). -/
theorem p2B_prod_range_roots {M : Type*} [CommRing M] [IsDomain M] {A : Type*} [CommMonoid A]
    {m : ℕ} (hm : 0 < m) {ζ : M} (hζ : IsPrimitiveRoot ζ m) (F : M → A) :
    ∏ d ∈ m.divisors, ∏ η ∈ primitiveRoots d M, F η = ∏ j ∈ Finset.range m, F (ζ ^ j) := by
  classical
  have hne : NeZero m := ⟨hm.ne'⟩
  rw [← Finset.prod_biUnion, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  · symm
    refine Finset.prod_bij (fun j _ ↦ ζ ^ j) ?_ ?_ ?_ ?_
    · intro j _
      rw [mem_nthRootsFinset hm, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro a ha b hb hab
      exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    · intro η hη
      rw [mem_nthRootsFinset hm] at hη
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · intro a _
      rfl
  · intro a _ b _ hab
    exact IsPrimitiveRoot.disjoint hab

/-! ### Irreducibility of the cyclotomic polynomials over `ℚ(y, t)` -/

/-- A monic irreducible polynomial over a field `k` stays irreducible over `k(t)`. -/
theorem p2B_irreducible_map_ratFunc {k : Type*} [Field k] (P : k[X]) (hP : P.Monic)
    (hirr : Irreducible P) : Irreducible (P.map (algebraMap k (RatFunc k))) := by
  have hmon : (P.map (C : k →+* k[X])).Monic := hP.map C
  have h1 : Irreducible (P.map (C : k →+* k[X])) := by
    refine Monic.irreducible_of_irreducible_map (evalRingHom (0 : k)) _ hmon ?_
    have hid : (evalRingHom (0 : k)).comp C = RingHom.id k := by
      ext x
      simp
    rw [map_map, hid, Polynomial.map_id]
    exact hirr
  have h2 := (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k) hmon).mp h1
  have hcomp : (algebraMap k[X] (RatFunc k)).comp C = algebraMap k (RatFunc k) := by
    ext x
    simp [RatFunc.algebraMap_eq_C]
  rwa [map_map, hcomp] at h2

/-- **"The `d`-th cyclotomic polynomial is irreducible over `ℚ` and remains so over
`E(t) = ℚ(y, t)`."** The case of `ℚ` is Mathlib's `Polynomial.cyclotomic.irreducible_rat`. -/
theorem p2B_cyclotomic_irreducible (d : ℕ) (hd : 0 < d) :
    Irreducible (cyclotomic d (RatFunc (RatFunc ℚ))) := by
  have h1 := p2B_irreducible_map_ratFunc (cyclotomic d ℚ) (cyclotomic.monic d ℚ)
    (cyclotomic.irreducible_rat hd)
  rw [map_cyclotomic] at h1
  have h2 := p2B_irreducible_map_ratFunc (cyclotomic d (RatFunc ℚ)) (cyclotomic.monic d _) h1
  rwa [map_cyclotomic] at h2

/-- The degree of `E(t)(ζ_d)` over `E(t)`, `E = ℚ(y)`, is `φ(d)`. That a `ℚ`-basis of `ℚ(ζ_d)`
remains linearly independent over `ℚ(y, t)` is `p2Y_basis_independent`. -/
theorem p2B_cyclotomic_finrank (d : ℕ) [NeZero d] (L : Type*) [Field L]
    [Algebra (RatFunc (RatFunc ℚ)) L] [IsCyclotomicExtension {d} (RatFunc (RatFunc ℚ)) L] :
    Module.finrank (RatFunc (RatFunc ℚ)) L = d.totient := by
  exact IsCyclotomicExtension.finrank L (p2B_cyclotomic_irreducible d (NeZero.pos d))

/-- **`Gal(E(t)(ζ_d)/E(t)) ≅ (ℤ/dℤ)^×`**, an automorphism `σ` corresponding to the unit `a`
with `σ(ζ) = ζ^a` for every `d`-th root of unity `ζ`. -/
theorem p2B_cyclotomic_gal (d : ℕ) [NeZero d] (L : Type*) [Field L]
    [Algebra (RatFunc (RatFunc ℚ)) L] [IsCyclotomicExtension {d} (RatFunc (RatFunc ℚ)) L] :
    ∃ e : (L ≃ₐ[RatFunc (RatFunc ℚ)] L) ≃* (ZMod d)ˣ,
      ∀ (σ : L ≃ₐ[RatFunc (RatFunc ℚ)] L) (ζ : L), ζ ^ d = 1 →
        σ ζ = ζ ^ ((e σ : ZMod d).val) := by
  refine ⟨IsCyclotomicExtension.autEquivPow L (p2B_cyclotomic_irreducible d (NeZero.pos d)),
    fun σ ζ hζ ↦ ?_⟩
  exact IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L _ σ hζ

/-- **"The conjugates of `ζ_d` are precisely the roots of unity of order `d`."** Stated for a
field `K` over which `Φ_d` is irreducible (`K = ℚ(y, t)` by `p2B_cyclotomic_irreducible`). -/
theorem p2B_cyclotomic_conjugates {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (hirr : Irreducible (cyclotomic d K)) {L : Type*} [Field L] [Algebra K L]
    [IsCyclotomicExtension {d} K L] {ζ : L} (hζ : IsPrimitiveRoot ζ d) :
    Set.range (fun σ : L ≃ₐ[K] L ↦ σ ζ) = {η : L | IsPrimitiveRoot η d} := by
  ext η
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    exact hζ.map_of_injective σ.injective
  · intro hη
    refine ⟨IsCyclotomicExtension.fromZetaAut hη hirr *
      (IsCyclotomicExtension.fromZetaAut hζ hirr)⁻¹, ?_⟩
    have h1 : (IsCyclotomicExtension.fromZetaAut hζ hirr)⁻¹ ζ =
        IsCyclotomicExtension.zeta d K L := by
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, IsCyclotomicExtension.fromZetaAut_spec]
    rw [AlgEquiv.mul_apply, h1, IsCyclotomicExtension.fromZetaAut_spec]

/-! ### The norms `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t)` -/

section norm

variable {E : Type*} [Field E] [CharZero E]

omit [CharZero E] in
/-- **(eq:allroots), one divisor.** If `Φ_d` is irreducible over `E(t)`, then in `E(t)(ζ_d)`
`Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t) = ∏_{a ∈ (ℤ/dℤ)^×} Q(ζ_d^a t)`. -/
theorem p2B_cycFactor_conj {d : ℕ} [NeZero d]
    (hirr : Irreducible (cyclotomic d (RatFunc E))) {L : Type*} [Field L]
    [Algebra (RatFunc E) L] [IsCyclotomicExtension {d} (RatFunc E) L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ d) (Q : E[X]) :
    algebraMap (RatFunc E) L (Algebra.norm (RatFunc E) (p2B_evalRot Q ζ)) =
      ∏ a : (ZMod d)ˣ, p2B_evalRot Q (ζ ^ (a : ZMod d).val) := by
  have hfd : FiniteDimensional (RatFunc E) L :=
    IsCyclotomicExtension.finiteDimensional {d} (RatFunc E) L
  have hgal : IsGalois (RatFunc E) L := IsCyclotomicExtension.isGalois {d} (RatFunc E) L
  have hσ : ∀ σ : L ≃ₐ[RatFunc E] L, σ (p2B_evalRot Q ζ) =
      p2B_evalRot Q
        (ζ ^ ((IsCyclotomicExtension.autEquivPow L hirr σ : (ZMod d)ˣ) : ZMod d).val) := by
    intro σ
    rw [← IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr σ hζ.pow_eq_one]
    exact p2B_evalRot_algHom σ.toAlgHom Q ζ
  rw [Algebra.norm_eq_prod_automorphisms]
  exact Fintype.prod_equiv (IsCyclotomicExtension.autEquivPow L hirr).toEquiv _ _ hσ

/-- The norm `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t)` does not depend on the model of `E(t)(ζ_d)` nor on
the primitive `d`-th root `ζ_d` ("let `ζ_d` be a primitive `d`-th root of unity for each
`d ∣ m`"), provided `Φ_d` is irreducible over `E(t)`. -/
theorem p2B_cycFactor_eq {d : ℕ} [NeZero d]
    (hirr : Irreducible (cyclotomic d (RatFunc E))) {L : Type*} [Field L]
    [Algebra (RatFunc E) L] [IsCyclotomicExtension {d} (RatFunc E) L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ d) (Q : E[X]) :
    Algebra.norm (RatFunc E) (p2B_evalRot Q ζ) = p2B_cycFactor E Q d := by
  have hd : d ≠ 0 := NeZero.ne d
  simp only [p2B_cycFactor, hd, ↓reduceDIte]
  have hψ : IsPrimitiveRoot
      (IsCyclotomicExtension.algEquiv {d} (RatFunc E) L (CyclotomicField d (RatFunc E)) ζ) d :=
    hζ.map_of_injective (IsCyclotomicExtension.algEquiv {d} (RatFunc E) L
      (CyclotomicField d (RatFunc E))).injective
  have hσ := IsCyclotomicExtension.fromZetaAut_spec hψ hirr
  have h1 : IsCyclotomicExtension.algEquiv {d} (RatFunc E) L (CyclotomicField d (RatFunc E))
      (p2B_evalRot Q ζ) = p2B_evalRot Q
        (IsCyclotomicExtension.algEquiv {d} (RatFunc E) L (CyclotomicField d (RatFunc E)) ζ) :=
    p2B_evalRot_algHom (IsCyclotomicExtension.algEquiv {d} (RatFunc E) L
      (CyclotomicField d (RatFunc E))).toAlgHom Q ζ
  have h2 : IsCyclotomicExtension.fromZetaAut hψ hirr (p2B_evalRot Q
      (IsCyclotomicExtension.zeta d (RatFunc E) (CyclotomicField d (RatFunc E)))) =
      p2B_evalRot Q (IsCyclotomicExtension.fromZetaAut hψ hirr
        (IsCyclotomicExtension.zeta d (RatFunc E) (CyclotomicField d (RatFunc E)))) :=
    p2B_evalRot_algHom (IsCyclotomicExtension.fromZetaAut hψ hirr).toAlgHom Q _
  rw [← Algebra.norm_eq_of_algEquiv (IsCyclotomicExtension.algEquiv {d} (RatFunc E) L
    (CyclotomicField d (RatFunc E))), h1, ← hσ, ← h2, Algebra.norm_eq_of_algEquiv]

/-- **"The divisor `d = 1` contributes `Q(t, y)`, including when `m = 1`."** -/
theorem p2B_cycFactor_one (Q : E[X]) :
    p2B_cycFactor E Q 1 = algebraMap E[X] (RatFunc E) Q := by
  have hirr : Irreducible (cyclotomic 1 (RatFunc E)) := by
    have h := irreducible_X_sub_C (1 : RatFunc E)
    rwa [C_1, ← cyclotomic_one] at h
  simp only [p2B_cycFactor, one_ne_zero, ↓reduceDIte]
  have hz : IsCyclotomicExtension.zeta 1 (RatFunc E) (CyclotomicField 1 (RatFunc E)) = 1 :=
    IsPrimitiveRoot.one_right_iff.mp
      (IsCyclotomicExtension.zeta_spec 1 (RatFunc E) (CyclotomicField 1 (RatFunc E)))
  have hfin : Module.finrank (RatFunc E) (CyclotomicField 1 (RatFunc E)) = 1 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 1 (RatFunc E)) hirr, Nat.totient_one]
  have hev : p2B_evalRot Q (1 : CyclotomicField 1 (RatFunc E)) =
      algebraMap (RatFunc E) (CyclotomicField 1 (RatFunc E))
        (algebraMap E[X] (RatFunc E) Q) := by
    rw [p2B_evalRot, one_mul, ← RatFunc.aeval_X_left_eq_algebraMap, aeval_def, hom_eval₂]
  rw [hz, hev, Algebra.norm_algebraMap, hfin, pow_one]

/-- **(eq:allroots), first equality.** In an extension `M` of `E(t)` containing a primitive
`m`-th root of unity, `𝒞_m[Q] = ∏_{d ∣ m} ∏_{η of order d} Q(η t)`. -/
theorem p2B_cycNorm_conj (Q : E[X]) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) {M : Type*} [Field M]
    [Algebra (RatFunc E) M] {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    algebraMap (RatFunc E) M (p2B_cycNorm E Q m) =
      ∏ d ∈ m.divisors, ∏ η ∈ primitiveRoots d M, p2B_evalRot Q η := by
  have hfac : ∀ d ∈ m.divisors, algebraMap (RatFunc E) M (p2B_cycFactor E Q d) =
      ∏ η ∈ primitiveRoots d M, p2B_evalRot Q η := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hne : NeZero d := ⟨hd0.ne'⟩
    have hζd : IsPrimitiveRoot (ζ ^ (m / d)) d := hζ.pow hm (Nat.div_mul_cancel hdm).symm
    have hcyc : IsCyclotomicExtension {d} (RatFunc E)
        (IntermediateField.adjoin (RatFunc E) {ζ ^ (m / d)}) :=
      hζd.intermediateField_adjoin_isCyclotomicExtension (RatFunc E)
    have hg : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen (RatFunc E) (ζ ^ (m / d))) d :=
      IsPrimitiveRoot.of_map_of_injective
        (f := (IntermediateField.adjoin (RatFunc E) {ζ ^ (m / d)}).val)
        (by simpa using hζd) Subtype.val_injective
    have h1 := p2B_cycFactor_conj (hirr d hd) hg Q
    rw [p2B_cycFactor_eq (hirr d hd) hg Q] at h1
    have h2 := congrArg (IntermediateField.adjoin (RatFunc E) {ζ ^ (m / d)}).val h1
    rw [map_prod] at h2
    rw [← p2B_prod_units hζd (fun η ↦ p2B_evalRot Q η)]
    refine Eq.trans ?_ (h2.trans (Finset.prod_congr rfl fun a _ ↦ ?_))
    · rfl
    · rw [p2B_evalRot_algHom, map_pow]
      rfl
  rw [p2B_cycNorm, map_prod]
  exact Finset.prod_congr rfl hfac

/-- **(eq:allroots).** In an extension `M` of `E(t)` containing a primitive `m`-th root of
unity `ζ_m`, `𝒞_m[Q](t, y) = ∏_{j<m} Q(ζ_m^j t, y)`. -/
theorem p2B_allroots (Q : E[X]) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) {M : Type*} [Field M]
    [Algebra (RatFunc E) M] {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    algebraMap (RatFunc E) M (p2B_cycNorm E Q m) =
      ∏ j ∈ Finset.range m, p2B_evalRot Q (ζ ^ j) := by
  rw [p2B_cycNorm_conj Q m hm hirr hζ]
  exact p2B_prod_range_roots hm hζ fun η ↦ p2B_evalRot Q η

/-- `𝒞_m[Q]` is the image in `E(t)` of the polynomial `p2B_normPoly Q m ∈ E[t]`. -/
theorem p2B_cycNorm_eq_normPoly (Q : E[X]) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    p2B_cycNorm E Q m = algebraMap E[X] (RatFunc E) (p2B_normPoly Q m) := by
  have hne : NeZero m := ⟨hm.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec m (RatFunc E) (CyclotomicField m (RatFunc E))
  apply (algebraMap (RatFunc E) (CyclotomicField m (RatFunc E))).injective
  have h := p2B_normPoly_eval₂ ((algebraMap (RatFunc E) (CyclotomicField m (RatFunc E))).comp
    (algebraMap E (RatFunc E))) Q m hm hζ
    (algebraMap (RatFunc E) (CyclotomicField m (RatFunc E)) RatFunc.X)
  rw [p2B_allroots Q m hm hirr hζ, ← RatFunc.aeval_X_left_eq_algebraMap, aeval_def, hom_eval₂, h]
  rfl

/-- **`𝒞_m[Q]` is a polynomial in `t`**: the element `p2B_cycNorm E Q m` of `E(t)` is the image
of its numerator `p2B_cycPoly E Q m ∈ E[t]`. -/
theorem p2B_cycNorm_eq_cycPoly (Q : E[X]) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    algebraMap E[X] (RatFunc E) (p2B_cycPoly E Q m) = p2B_cycNorm E Q m := by
  rw [p2B_cycPoly, p2B_cycNorm_eq_normPoly Q m hm hirr, RatFunc.num_algebraMap]

/-- The polynomial `𝒞_m[Q]` is `p2B_normPoly Q m`. -/
theorem p2B_cycPoly_eq_normPoly (Q : E[X]) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    p2B_cycPoly E Q m = p2B_normPoly Q m := by
  rw [p2B_cycPoly, p2B_cycNorm_eq_normPoly Q m hm hirr, RatFunc.num_algebraMap]

/-- **"Since `𝒞_m[Q](0, y) = 1`".** -/
theorem p2B_cycPoly_coeff_zero (Q : E[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    (p2B_cycPoly E Q m).coeff 0 = 1 := by
  rw [p2B_cycPoly_eq_normPoly Q m hm hirr]
  exact p2B_normPoly_coeff_zero Q hQ m hm

/-- **"This is the norm in (eq:cyclic-norm)."** For a field extension `C` of `E` containing a
primitive `m`-th root of unity (the paper's `Ē`), the image of `𝒞_m[Q]` in `C(t)` is the norm
of `Q` in the cyclic extension `C(t)/C(t^m)`. -/
theorem p2B_cycNorm_eq_cyclic_norm (Q : E[X]) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) {C : Type*} [Field C]
    [Algebra E C] {ζ : C} (hζ : IsPrimitiveRoot ζ m) :
    algebraMap (p2B_powField C m) (RatFunc C) (Algebra.norm (p2B_powField C m)
        (algebraMap C[X] (RatFunc C) (Q.map (algebraMap E C)))) =
      algebraMap C[X] (RatFunc C) ((p2B_cycPoly E Q m).map (algebraMap E C)) := by
  rw [p2B_cyclic_norm_poly hm hζ, p2B_cycPoly_eq_normPoly Q m hm hirr,
    p2B_normPoly_map _ Q m hm, p2B_normPoly_eq_rotProd _ m hm hζ]

/-- **Display after (eq:allroots).** `D 𝒞_m[Q]/𝒞_m[Q] = m Σ_{r ≥ 1} H_{rm}[Q] t^{rm}`. -/
theorem p2B_H_cycPoly (Q : E[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) (n : ℕ) :
    p2B_H (p2B_cycPoly E Q m) n = if m ∣ n then (m : E) * p2B_H Q n else 0 := by
  rw [p2B_cycPoly_eq_normPoly Q m hm hirr]
  exact p2B_H_normPoly Q hQ m hm n

/-- **Theorem `thm:cyclo`, first identity of (eq:cyclo).**
`log 𝒞_m[Q](t, y) = Σ_{r ≥ 1} H_{rm}[Q](y)/r · t^{rm}`: the coefficient of `t^n` is
`H_n[Q]/(n/m)` if `m ∣ n` and `0` otherwise. -/
theorem p2B_cyclo_log (Q : E[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    PowerSeries.logOf ((p2B_cycPoly E Q m : E[X]) : PowerSeries E) =
      PowerSeries.mk fun n ↦ if m ∣ n then (((n / m : ℕ) : ℚ)⁻¹) • p2B_H Q n else 0 := by
  rw [p2B_cycPoly_eq_normPoly Q m hm hirr]
  exact p2B_normPoly_log Q hQ m hm

/-- **Theorem `thm:cyclo`, boxed identity of (eq:cyclo).** `H_m[Q](y) = [t^m] 𝒞_m[Q](t, y)`. -/
theorem p2B_cyclo (Q : E[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    (p2B_cycPoly E Q m).coeff m = p2B_H Q m := by
  rw [p2B_cycPoly_eq_normPoly Q m hm hirr]
  exact p2B_normPoly_coeff Q hQ m hm

/-- **End of the proof of `thm:cyclo`.** `𝒞_m[Q] = 1 + H_m[Q] t^m + O(t^{2m})`. -/
theorem p2B_cyclo_low (Q : E[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc E))) :
    ∃ P : E[X], p2B_cycPoly E Q m = 1 + C (p2B_H Q m) * X ^ m + X ^ (2 * m) * P := by
  rw [p2B_cycPoly_eq_normPoly Q m hm hirr]
  exact p2B_normPoly_low Q hQ m hm

/-- **Corollary `cor:Hrec` (logarithmic recursion).** For `Q = Σ_j Q_j t^j` with `Q_0 = 1`,
`[t^m] 𝒞_m[Q] = m Q_m - Σ_{j=1}^{m-1} Q_j [t^{m-j}] 𝒞_{m-j}[Q]`; the cyclotomic polynomials are
assumed irreducible over `E(t)` up to order `m`. -/
theorem p2B_cyclo_Hrec (Q : E[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (hirr : ∀ d, 0 < d → d ≤ m → Irreducible (cyclotomic d (RatFunc E))) :
    (p2B_cycPoly E Q m).coeff m = (m : E) * Q.coeff m -
      ∑ j ∈ Finset.Ico 1 m, Q.coeff j * (p2B_cycPoly E Q (m - j)).coeff (m - j) := by
  have hirr' : ∀ k, 0 < k → k ≤ m → ∀ d ∈ k.divisors,
      Irreducible (cyclotomic d (RatFunc E)) := by
    intro k hk hkm d hd
    exact hirr d (Nat.pos_of_mem_divisors hd) ((Nat.divisor_le hd).trans hkm)
  rw [p2B_cycPoly_eq_normPoly Q m hm (hirr' m hm le_rfl), p2B_Hrec Q hQ m hm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [p2B_cycPoly_eq_normPoly Q (m - j) (by omega) (hirr' (m - j) (by omega) (by omega))]

end norm

/-! ### The paper's case `E = ℚ(y)` -/

/-- **Theorem `thm:cyclo`, well-definedness.** For `E = ℚ(y)`, `Q ∈ E[t]` and `m ≥ 1`, the
product `𝒞_m[Q]` of the cyclotomic norms is a polynomial in `t`, with constant term one if
`Q(0, y) = 1`. -/
theorem p2B_cyclo_paper_poly (Q : (RatFunc ℚ)[X]) (m : ℕ) (hm : 1 ≤ m) :
    algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_cycPoly (RatFunc ℚ) Q m) =
        p2B_cycNorm (RatFunc ℚ) Q m ∧
      (Q.coeff 0 = 1 → (p2B_cycPoly (RatFunc ℚ) Q m).coeff 0 = 1) := by
  have hirr : ∀ d ∈ m.divisors, Irreducible (cyclotomic d (RatFunc (RatFunc ℚ))) :=
    fun d hd ↦ p2B_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd)
  exact ⟨p2B_cycNorm_eq_cycPoly Q m hm hirr, fun hQ ↦ p2B_cycPoly_coeff_zero Q hQ m hm hirr⟩

/-- **Theorem `thm:cyclo`, (eq:allroots) for `E = ℚ(y)`.** In any extension `M` of `E(t)`
containing a primitive `m`-th root of unity `ζ_m`, `𝒞_m[Q](t, y) = ∏_{j<m} Q(ζ_m^j t, y)`. -/
theorem p2B_cyclo_paper_allroots (Q : (RatFunc ℚ)[X]) (m : ℕ) (hm : 1 ≤ m) {M : Type*}
    [Field M] [Algebra (RatFunc (RatFunc ℚ)) M] {ζ : M} (hζ : IsPrimitiveRoot ζ m) :
    algebraMap (RatFunc (RatFunc ℚ)) M (p2B_cycNorm (RatFunc ℚ) Q m) =
      ∏ j ∈ Finset.range m, p2B_evalRot Q (ζ ^ j) := by
  exact p2B_allroots Q m hm
    (fun d hd ↦ p2B_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd)) hζ

/-- **Theorem `thm:cyclo` (cyclotomic norm extraction), first identity.** For `E = ℚ(y)`,
`Q ∈ E[t]` with `Q(0, y) = 1` and `m ≥ 1`:
`log 𝒞_m[Q](t, y) = Σ_{r ≥ 1} H_{rm}[Q](y)/r · t^{rm}`. -/
theorem p2B_cyclo_paper_log (Q : (RatFunc ℚ)[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.logOf
        ((p2B_cycPoly (RatFunc ℚ) Q m : (RatFunc ℚ)[X]) : PowerSeries (RatFunc ℚ)) =
      PowerSeries.mk fun n ↦ if m ∣ n then (((n / m : ℕ) : ℚ)⁻¹) • p2B_H Q n else 0 := by
  rw [p2B_cyclo_log Q hQ m hm
    fun d hd ↦ p2B_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd)]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hd : m ∣ n
  · simp only [hd, ↓reduceIte, Algebra.smul_def, eq_ratCast]
    rw [RatFunc.smul_eq_C_smul, Algebra.smul_def, RatFunc.algebraMap_C, eq_ratCast]
  · simp only [hd, ↓reduceIte]

/-- **Theorem `thm:cyclo` (cyclotomic norm extraction), boxed identity.** For `E = ℚ(y)`,
`Q ∈ E[t]` with `Q(0, y) = 1` and `m ≥ 1`: `H_m[Q](y) = [t^m] 𝒞_m[Q](t, y)`. -/
theorem p2B_cyclo_paper (Q : (RatFunc ℚ)[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    (p2B_cycPoly (RatFunc ℚ) Q m).coeff m = p2B_H Q m := by
  exact p2B_cyclo Q hQ m hm
    fun d hd ↦ p2B_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd)

/-- **Corollary `cor:Hrec` (logarithmic recursion)** for `E = ℚ(y)`:
`[t^m] 𝒞_m[Q] = m Q_m - Σ_{j=1}^{m-1} Q_j [t^{m-j}] 𝒞_{m-j}[Q]`. -/
theorem p2B_cyclo_paper_Hrec (Q : (RatFunc ℚ)[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    (p2B_cycPoly (RatFunc ℚ) Q m).coeff m = (m : RatFunc ℚ) * Q.coeff m -
      ∑ j ∈ Finset.Ico 1 m,
        Q.coeff j * (p2B_cycPoly (RatFunc ℚ) Q (m - j)).coeff (m - j) := by
  exact p2B_cyclo_Hrec Q hQ m hm fun d hd _ ↦ p2B_cyclotomic_irreducible d hd

/-- **"This is the norm in (eq:cyclic-norm)"**, for the paper's fields: with `Ē` an algebraic
closure of `E = ℚ(y)`, the image of `𝒞_m[Q]` in `Ē(t)` is `Nm_{Ē(t)/Ē(t^m)} Q(t, y)`. -/
theorem p2B_cyclo_paper_cyclic_norm (Q : (RatFunc ℚ)[X]) (m : ℕ) (hm : 1 ≤ m) :
    algebraMap (p2B_powField (AlgebraicClosure (RatFunc ℚ)) m)
        (RatFunc (AlgebraicClosure (RatFunc ℚ)))
        (Algebra.norm (p2B_powField (AlgebraicClosure (RatFunc ℚ)) m)
          (algebraMap (AlgebraicClosure (RatFunc ℚ))[X] (RatFunc (AlgebraicClosure (RatFunc ℚ)))
            (Q.map (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)))))) =
      algebraMap (AlgebraicClosure (RatFunc ℚ))[X] (RatFunc (AlgebraicClosure (RatFunc ℚ)))
        ((p2B_cycPoly (RatFunc ℚ) Q m).map
          (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)))) := by
  have hne : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  obtain ⟨ζ, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (RatFunc ℚ)) m
  exact p2B_cycNorm_eq_cyclic_norm Q m hm
    (fun d hd ↦ p2B_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd)) hζ

end Ising3D
