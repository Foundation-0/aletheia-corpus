/- Reading edition
Deduce the size bound for a universal point from a finite-index model for closed subgroups and
a bounded generic lift. The proof uses homogeneous evaluation and algebraicity of coordinates.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.G.GenericPointWithFullClosure
public import P.Consequences.E.EvaluationAfterParameterSpecialization
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace BoundedUniversalPoint

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

private theorem aeval_smul_of_isHomogeneous3 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

private theorem aeval_rep_eq_zero_iff_of_isHomogeneous4 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.RationalPoint2 L}
    {x : Fin (r + 1) → L} (h : P.Has2 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h (importedLogForms.RationalPoint2.has_rep P)
  rw [hx, aeval_smul_of_isHomogeneous3 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem exists_base_element_of_int_root {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) :
    ∃ e, algebraMap E Ω e = c := by
  have hcAlg : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (hcAlg.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNe, hHBound, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNe ?_, hHBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end BoundedUniversalPoint

theorem derive_generic_point_size_bound : UniversalPointReduction := by
  classical
  intro hC G G' hG hGPrime S g θ hS K _ _ o ζ hgen
  obtain ⟨_, hD, -⟩ := hS
  have hRankLe : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, hMuDeg, hMuRel⟩ := hD.2.1
  have hSelfLeG : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  obtain ⟨K₀, _, _, _, _, Z, ⟨baseIndex, ξ, hξ, hXiCoords, -⟩, hZNondeg⟩ := S.exists_generic_point_full_closure hC hgen
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.k K₀).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let x : Option (Fin (S.r + 1)) → K₀ := fun i => i.elim (algebraMap S.k K₀ θ) ξ
  obtain ⟨m, Ω, _, _, _, W, T, hgm, hIterLeGPrime, hspec, hbasis, hsize, hVanish⟩ :=
    hGPrime g (Option (Fin (S.r + 1))) K₀ x (by simp; omega)
  letI : Algebra S.E Ω := ((algebraMap K₀ Ω).comp (algebraMap S.E K₀)).toAlgebra
  letI : Algebra S.k Ω := ((algebraMap K₀ Ω).comp (algebraMap S.k K₀)).toAlgebra
  haveI : IsScalarTower S.E K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K₀ Ω (algebraMap S.k K₀ c) = algebraMap K₀ Ω (algebraMap S.E K₀ (algebraMap S.k S.E c))
    exact congrArg (algebraMap K₀ Ω) (IsScalarTower.algebraMap_apply S.k S.E K₀ c)
  have hmLeGPrime : m ≤ G' g := (Function.id_le_iterate_of_id_le hSelfLeG 50 m).trans hIterLeGPrime
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le hSelfLeG 49 (G m))
  have hTransfer : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval x h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun hWne => hVanish h hh hWne hx
  have hgLeIter : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le hSelfLeG 50 m)
  have hWNone : W none = algebraMap K₀ Ω (algebraMap S.k K₀ θ) := by
    have hMuRoot : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := hTransfer (rename (fun _ => none) μ) ((hMuDeg.rename _).mono hgLeIter) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k K₀).toIntAlgHom μ
        rw [hMuRel, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := BoundedUniversalPoint.exists_base_element_of_int_root (E := S.E) hμ0 hMuRoot
    have hx0 := hspec (X none - C (algebraMap S.E K₀ e)) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he]
    exact congrArg (algebraMap K₀ Ω) hx0.symm
  let ζ' : Fin (S.r + 1) → Ω := fun l => W (some l)
  have hRhoZero : ∀ i, aeval ζ' (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, hqEval⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [GeneratedCotangent2.aeval_eq_aeval_specialise θ q x rfl, hqEval]
      exact hξ.2.2 i
    have h := hTransfer q (hq.mono hgLeIter) hx0
    rwa [GeneratedCotangent2.aeval_eq_aeval_specialise θ q W hWNone, hqEval] at h
  have hZetaOne : ζ' baseIndex = 1 := by
    have h := hTransfer (X (some baseIndex) - 1) (((bounded_X _).sub2 (bounded_one 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  obtain ⟨Z', hZ'⟩ :=
    importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hRhoZero ⟨baseIndex, hξ.1, by rw [hZetaOne]; exact one_ne_zero⟩
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic K₀ (W none)
    rw [hWNone]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hind : AlgebraicIndependent S.E fun t : T₀ => ζ' t :=
    (hbasis.1.comp e e.injective).restrictScalars (algebraMap S.E K₀).injective
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, Z', baseIndex, ζ', T₀,
    ⟨⟨hξ.1, hZetaOne, hRhoZero⟩, hZ', hind, fun l => ?_⟩, ?_⟩
  · exact (BoundedUniversalPoint.alg_of_size_comp_equiv e (hsize (some l))).mono hmLeGPrime
  ·
    refine Set.eq_univ_of_forall fun p => ?_
    intro q d hq h0
    have h1 : aeval ζ' q = 0 := (BoundedUniversalPoint.aeval_rep_eq_zero_iff_of_isHomogeneous4 hZ' hq).1 h0
    have h2 : aeval ξ q = 0 := by
      have h := hspec (rename some (map (algebraMap S.E K₀) q)) (by
        rw [aeval_rename, aeval_map_algebraMap]
        exact h1)
      rwa [aeval_rename, aeval_map_algebraMap] at h
    have hp : p ∈ S.specialisations Z := by rw [hZNondeg]; trivial
    exact hp q d hq ((BoundedUniversalPoint.aeval_rep_eq_zero_iff_of_isHomogeneous4 hXiCoords hq).2 h2)

end ArithmeticResults.LogCotangent2
