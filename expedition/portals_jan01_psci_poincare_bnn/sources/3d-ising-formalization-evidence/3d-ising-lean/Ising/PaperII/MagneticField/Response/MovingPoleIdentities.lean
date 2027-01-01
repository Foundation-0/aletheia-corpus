import Ising.PaperII.MagneticField.Response.MovingPoleAlgebra

/-!
# Moving-pole readouts, stage C: algebraic tools

Generic facts used for the closure properties of differentially algebraic power series
(`MovPCTame.lean`, `MovPCClosure.lean`; task `ISING-MOVING-POLE-NOGO-001`). Nothing here mentions
the Ising model.

* `movPC_isAlgebraic_map`: algebraicity is transported along a pair of compatible ring
  homomorphisms (injective on the base rings); `movPC_isAlgebraic_mono` is the case of two
  subalgebras `S ≤ T` and `movPC_isAlgebraic_map_subalgebra` the case of the image of a
  subalgebra under an injective algebra homomorphism.
* `movPC_isAlgebraic_of_coeffs`: a root of a nonzero polynomial whose coefficients lie in the
  image of `R` is algebraic over `R`.
* `movPC_isAlgebraic_derivation_adjoin`: if a derivation maps a set `T ⊆ S` of generators to
  elements algebraic over a subalgebra `S`, it maps all of `k[T]` to such elements;
  `movPC_isAlgebraic_derivation_sup` is the case of a join of two subalgebras.
* `movPC_fg_dependent`: over a finitely generated subalgebra `S` of a domain there is a bound
  `N` such that any `N + 1` elements algebraic over `S` are algebraically dependent.
* `movPC_exists_relation`: a family that is not algebraically independent satisfies a nonzero
  polynomial relation.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ## Transport of algebraicity -/

/-- **Transport of algebraicity.** Let `φ : R₁ → R₂` be an injective ring homomorphism and
`e : A → B` a ring homomorphism compatible with the algebra structures
(`algebraMap R₂ B ∘ φ = e ∘ algebraMap R₁ A`). If `x ∈ A` is algebraic over `R₁`, then `e x` is
algebraic over `R₂`: apply `φ` to the coefficients of an annihilating polynomial. -/
theorem movPC_isAlgebraic_map {R₁ R₂ A B : Type*} [CommRing R₁] [CommRing R₂] [CommRing A]
    [CommRing B] [Algebra R₁ A] [Algebra R₂ B] (φ : R₁ →+* R₂) (e : A →+* B)
    (hφ : Function.Injective φ)
    (hcomp : ∀ r, algebraMap R₂ B (φ r) = e (algebraMap R₁ A r)) {x : A}
    (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ (e x) := by
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp0, ?_⟩
  have hc : (algebraMap R₂ B).comp φ = e.comp (algebraMap R₁ A) := RingHom.ext hcomp
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hp, map_zero]

/-- An element algebraic over a subalgebra `S` is algebraic over every larger subalgebra. -/
theorem movPC_isAlgebraic_mono {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {S T : Subalgebra k A} (h : S ≤ T) {x : A} (hx : IsAlgebraic S x) : IsAlgebraic T x :=
  movPC_isAlgebraic_map (Subalgebra.inclusion h).toRingHom (RingHom.id A)
    (Subalgebra.inclusion_injective h) (fun _ ↦ rfl) hx

/-- If `x` is algebraic over a subalgebra `S` and `e` is an injective algebra homomorphism,
then `e x` is algebraic over the image `e(S)`. -/
theorem movPC_isAlgebraic_map_subalgebra {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A →ₐ[k] B) (he : Function.Injective e)
    (S : Subalgebra k A) {x : A} (hx : IsAlgebraic S x) : IsAlgebraic (S.map e) (e x) := by
  let φ : S →+* S.map e :=
    (e.toRingHom.comp S.val.toRingHom).codRestrict (S.map e)
      (fun s ↦ ⟨s, s.2, rfl⟩)
  refine movPC_isAlgebraic_map φ e.toRingHom ?_ (fun _ ↦ rfl) hx
  intro a b hab
  exact Subtype.ext (he (congrArg Subtype.val hab))

/-- **Algebraicity from a polynomial with coefficients in the image.** If `x ∈ A` is a root of
a nonzero polynomial over `A` all of whose coefficients lie in the image of `R`, then `x` is
algebraic over `R`. -/
theorem movPC_isAlgebraic_of_coeffs {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {x : A} (q : Polynomial A) (hq0 : q ≠ 0) (hq : q.eval x = 0)
    (hc : ∀ n, q.coeff n ∈ Set.range (algebraMap R A)) : IsAlgebraic R x := by
  obtain ⟨r, hr⟩ := (Polynomial.mem_lifts q).mp ((Polynomial.lifts_iff_coeff_lifts q).mpr hc)
  refine ⟨r, fun h0 ↦ hq0 (by rw [← hr, h0, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hr, hq]

/-! ## Derivations of a finitely generated algebra -/

/-- **A derivation on generators.** Let `d` be a derivation of a domain `A` over a field `k`,
`S` a subalgebra and `T ⊆ S`. If `d t` is algebraic over `S` for every generator `t ∈ T`, then
`d s` is algebraic over `S` for every `s ∈ k[T]` (`d s` is a polynomial in the generators and
their derivatives). -/
theorem movPC_isAlgebraic_derivation_adjoin {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] (d : Derivation k A A) (S : Subalgebra k A) (T : Set A) (hTS : T ⊆ S)
    (hT : ∀ t ∈ T, IsAlgebraic S (d t)) :
    ∀ s ∈ Algebra.adjoin k T, IsAlgebraic S (d s) := by
  have hle : Algebra.adjoin k T ≤ S := Algebra.adjoin_le hTS
  intro s hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact isAlgebraic_zero
  | add x y _ _ hx hy =>
    rw [map_add]
    exact hx.add hy
  | mul x y hx1 hy1 hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((isAlgebraic_algebraMap (⟨x, hle hx1⟩ : S)).mul hy).add
      ((isAlgebraic_algebraMap (⟨y, hle hy1⟩ : S)).mul hx)

/-- **A derivation on a join.** If `d` maps each of two subalgebras `S`, `T` into the elements
algebraic over `S ⊔ T`, it maps `S ⊔ T` into them. -/
theorem movPC_isAlgebraic_derivation_sup {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] (d : Derivation k A A) (S T : Subalgebra k A)
    (hS : ∀ s ∈ S, IsAlgebraic (S ⊔ T : Subalgebra k A) (d s))
    (hT : ∀ s ∈ T, IsAlgebraic (S ⊔ T : Subalgebra k A) (d s)) :
    ∀ s ∈ S ⊔ T, IsAlgebraic (S ⊔ T : Subalgebra k A) (d s) := by
  intro s hs
  have hs1 : s ∈ Algebra.adjoin k ((S : Set A) ∪ T) := hs
  refine movPC_isAlgebraic_derivation_adjoin d (S ⊔ T) ((S : Set A) ∪ T) ?_ ?_ s hs1
  · rintro x (hx | hx)
    · exact (le_sup_left : S ≤ S ⊔ T) hx
    · exact (le_sup_right : T ≤ S ⊔ T) hx
  · rintro t (ht | ht)
    · exact hS t ht
    · exact hT t ht

/-! ## Counting -/

/-- **Finite transcendence degree.** Over a finitely generated subalgebra `S` of a domain `A`
over a field `k` there is `N` such that any `N + 1` elements of `A` algebraic over `S` are
algebraically dependent over `k` (`N` is the number of generators). -/
theorem movPC_fg_dependent {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (S : Subalgebra k A) (hS : S.FG) :
    ∃ N : ℕ, ∀ v : Fin (N + 1) → A, (∀ i, IsAlgebraic S (v i)) →
      ¬ AlgebraicIndependent k v := by
  classical
  obtain ⟨t, rfl⟩ := hS
  refine ⟨t.card, fun v hv ↦ ?_⟩
  have hr : Set.range (fun i : Fin t.card ↦ ((t.equivFin.symm i : t) : A)) = ↑t := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (t.equivFin.symm i).2
    · intro ha
      exact ⟨t.equivFin ⟨a, ha⟩, by simp⟩
  refine movPB_not_algebraicIndependent_of_isAlgebraic
    (fun i : Fin t.card ↦ ((t.equivFin.symm i : t) : A)) v ?_
  rw [hr]
  exact hv

/-- A family that is not algebraically independent satisfies a nonzero polynomial relation. -/
theorem movPC_exists_relation {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {v : ι → A} (h : ¬ AlgebraicIndependent k v) :
    ∃ Q : MvPolynomial ι k, Q ≠ 0 ∧ MvPolynomial.aeval v Q = 0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨Q, hQ, hQ0⟩ := h
  exact ⟨Q, hQ0, hQ⟩

end

end Ising3D
