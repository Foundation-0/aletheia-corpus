import Ising.Shared.Theta.HasseDerivatives.Definitions
import Ising.Shared.Theta.HasseDerivatives.Closure
import Ising.Shared.Theta.HasseDerivatives.Reduce
import Ising.Shared.Arithmetic.Integrality.DescentRat

/-!
# The all-orders linear obstruction

Let `G ∈ ℤ⟦z⟧` have constant coefficient `1`, let `a_j = ∂^{[j]} G / G ∈ ℤ⟦z⟧` be its normalised
Hasse jets (`hasseObsJet`) and `ā_j ∈ F_p⸨z⸩` their reductions modulo a prime `p`
(`hasseObsJetBar`). If `G` is D-finite over `ℂ(z)` then:

* `hasseObs_rat_rank_bound`: there is `m` such that any `m + 1` of the `a_j` satisfy a
  nontrivial linear relation over `ℚ[z]` (descend the operator to `ℚ[z]`; the derivatives of
  `G` lie in the saturation of the span of the first `m`, and `j! a_j = G^{(j)} / G`);
* `hasseObs_not_linearIndependent`: hence any `m + 1` of the `ā_j` are linearly dependent over
  `F_p(z)` (reduction lemma `hasseObs_reduction`);
* `hasseObs_span_finite` (statement (A)): the `F_p(z)`-span of the `ā_j` is finite-dimensional,
  spanned by finitely many of them (`hasseObs_exists_finset_span`);
* `hasseObs_adjoin_finite` (statement (B)): if moreover every `ā_j` is algebraic over `F_p(z)`,
  the field `F_p(z)(ā_j : j ≥ 0)` is a finite extension of `F_p(z)`.

Contrapositives: `hasseObs_not_isDFinite` (all jets algebraic, infinite field of jets),
`hasseObs_not_isDFinite_of_subfields` (all jets algebraic, subfields of the field of jets of
unbounded degree) and `hasseObs_not_isDFinite_of_finrank` (finite sets of jets generating
extensions of unbounded finite degree; algebraicity of the other jets is not needed).

The field `F_p⸨z⸩ = LaurentSeries (ZMod p)` is an algebra over `F_p(z) = RatFunc (ZMod p)`
through `hasseObsLaurentAlgebra` (Mathlib's scoped instance `RatFunc.liftAlgebra`, specialised);
`open scoped RatFunc` is not needed and best avoided: with the general scoped instance in
scope, the search for the module structure of intermediate fields exceeds the default limits.

The statements (C) and (D) on hyperexponential factors and on the substitution `z ↦ z²` are
`hasseObs_isDFinite_mul_iff` and `hasseObs_isDFinite_expand_two_iff` in `HasseObsClosure.lean`.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Rational rank bound.** If `G ∈ ℤ⟦z⟧` is D-finite, there is `m` such that every family of
more than `m` of its normalised jets `a_j` satisfies a nontrivial linear relation with
coefficients in `ℚ[z]`. -/
theorem hasseObs_rat_rank_bound (G : PowerSeries ℤ)
    (hD : IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G)) :
    ∃ m : ℕ, ∀ (ι : Type) [Fintype ι], m < Fintype.card ι → ∀ j : ι → ℕ,
      ∃ q : ι → ℚ[X], q ≠ 0 ∧
        ∑ i, q i • PowerSeries.map (Int.castRingHom ℚ) (hasseObsJet G (j i)) = 0 := by
  classical
  have hmap : PowerSeries.map (Int.castRingHom ℂ) G =
      PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.map (Int.castRingHom ℚ) G) := by
    ext n
    simp
  rw [hmap] at hD
  obtain ⟨a, ha, hsum⟩ := exists_rat_annihilator _ hD
  obtain ⟨S, hmem, hS⟩ := hasseObs_exists_closed_of_annihilator _ a ha hsum
  obtain ⟨H, hH⟩ : ∃ H : ℚ⟦X⟧,
      H = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit G 1) := ⟨_, rfl⟩
  have hmul : ∀ z ∈ Submodule.span ℚ[X] (S : Set ℚ⟦X⟧),
      z * H ∈ Submodule.span ℚ[X] ((S.image fun w ↦ w * H : Finset ℚ⟦X⟧) : Set ℚ⟦X⟧) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  refine ⟨(S.image fun w ↦ w * H).card, fun ι _ hcard j ↦ ?_⟩
  refine hasseObsSat_exists_relation (S.image fun w ↦ w * H) _ (fun i ↦ ?_) hcard
  obtain ⟨d, hd, hx⟩ := hasseObsSat_iterate_derivative_mem (S : Set ℚ⟦X⟧) hS hmem (j i)
  have h3 : ((j i).factorial : ℚ[X]) •
      PowerSeries.map (Int.castRingHom ℚ) (hasseObsJet G (j i)) =
      (fun H : ℚ⟦X⟧ ↦ PowerSeries.derivative H)^[j i]
        (PowerSeries.map (Int.castRingHom ℚ) G) * H := by
    rw [hasseObsJet, map_mul, ← hasseObsDeriv_map, hasseObs_iterate_derivative,
      Nat.cast_smul_eq_nsmul, smul_mul_assoc, hH]
  refine hasseObsSat_of_smul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j i))) ?_
  rw [h3]
  refine ⟨d, hd, ?_⟩
  rw [← smul_mul_assoc]
  exact hmul _ hx

/-- **Reduced rank bound.** If `G ∈ ℤ⟦z⟧` is D-finite, there is `m` such that no family of more
than `m` of the reduced jets `ā_j` is linearly independent over `F_p(z)`. -/
theorem hasseObs_not_linearIndependent (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (hD : IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G)) :
    ∃ m : ℕ, ∀ (ι : Type) [Fintype ι], m < Fintype.card ι → ∀ j : ι → ℕ,
      ¬ LinearIndependent (RatFunc (ZMod p)) fun i ↦ hasseObsJetBar p G (j i) := by
  obtain ⟨m, hm⟩ := hasseObs_rat_rank_bound G hD
  refine ⟨m, fun ι _ hcard j ↦ ?_⟩
  obtain ⟨q, hq, hrel⟩ := hm ι hcard j
  exact hasseObs_reduction p (fun i ↦ hasseObsJet G (j i)) q hq hrel

/-- If `G ∈ ℤ⟦z⟧` is D-finite, finitely many of the reduced jets span all of them over
`F_p(z)`. -/
theorem hasseObs_exists_finset_span (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (hD : IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G)) :
    ∃ T : Finset ℕ, ∀ j, hasseObsJetBar p G j ∈
      Submodule.span (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)) := by
  classical
  obtain ⟨m, hm⟩ := hasseObs_not_linearIndependent p G hD
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
    have hch : ∀ x : t, ∃ j, hasseObsJetBar p G j = x := fun x ↦ hb_sub (ht_sub x.2)
    choose j hj using hch
    refine hm t (by rw [Fintype.card_coe, ht_card]; omega) j ?_
    have h1 : (fun i : t ↦ hasseObsJetBar p G (j i)) =
        Subtype.val ∘ fun x : t ↦ (⟨x.1, ht_sub x.2⟩ : b) := by
      funext x
      exact hj x
    rw [h1]
    exact hb_li.comp _ fun x y hxy ↦ Subtype.ext (Subtype.mk_eq_mk.mp hxy)
  have hch : ∀ x : b, ∃ j, hasseObsJetBar p G j = x := fun x ↦ hb_sub x.2
  choose j hj using hch
  have := hfin.fintype
  refine ⟨Finset.univ.image j, fun i ↦ ?_⟩
  have h1 : hasseObsJetBar p G i ∈
      Submodule.span (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G)) :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [← hb_span] at h1
  refine Submodule.span_mono ?_ h1
  intro x hx
  exact ⟨j ⟨x, hx⟩, by simp, hj ⟨x, hx⟩⟩

/-- **Statement (A).** If `G ∈ ℤ⟦z⟧` (with constant coefficient `1`) is D-finite over `ℂ(z)`,
then the `F_p(z)`-linear span of the reduced normalised jets `ā_j`, `j ≥ 0`, inside `F_p⸨z⸩` is
finite-dimensional. (The hypothesis on the constant coefficient is not used: it only gives
`hasseObsJet` its meaning `∂^{[j]} G / G`.) -/
theorem hasseObs_span_finite (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (_hG : PowerSeries.constantCoeff G = 1)
    (hD : IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G)) :
    Module.Finite (RatFunc (ZMod p))
      (Submodule.span (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G))) := by
  obtain ⟨T, hT⟩ := hasseObs_exists_finset_span p G hD
  have heq : Submodule.span (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G)) =
      Submodule.span (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)) :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hT j))
      (Submodule.span_mono (Set.image_subset_range _ _))
  rw [heq]
  exact Module.Finite.span_of_finite _ (T.finite_toSet.image _)

/-- **Statement (B).** If `G ∈ ℤ⟦z⟧` (with constant coefficient `1`) is D-finite over `ℂ(z)` and
every reduced jet `ā_j` is algebraic over `F_p(z)`, then the field `F_p(z)(ā_j : j ≥ 0)`
generated by the reduced jets is a finite extension of `F_p(z)`. -/
theorem hasseObs_adjoin_finite (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (_hG : PowerSeries.constantCoeff G = 1)
    (halg : ∀ j, IsAlgebraic (RatFunc (ZMod p)) (hasseObsJetBar p G j))
    (hD : IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G)) :
    FiniteDimensional (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G))) := by
  obtain ⟨T, hT⟩ := hasseObs_exists_finset_span p G hD
  have heq : IntermediateField.adjoin (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G)) =
      IntermediateField.adjoin (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _))
    rintro _ ⟨j, rfl⟩
    have h1 : Submodule.span (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)) ≤
        Subalgebra.toSubmodule (IntermediateField.adjoin (RatFunc (ZMod p))
          (hasseObsJetBar p G '' (T : Set ℕ))).toSubalgebra :=
      Submodule.span_le.mpr (IntermediateField.subset_adjoin _ _)
    exact h1 (hT j)
  rw [heq]
  have : Finite (hasseObsJetBar p G '' (T : Set ℕ)) := (T.finite_toSet.image _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, _, rfl⟩; exact (halg j).isIntegral)

/-- **The all-orders linear obstruction.** Let `G ∈ ℤ⟦z⟧` have constant coefficient `1`. If
every reduced normalised jet `ā_j ∈ F_p⸨z⸩` is algebraic over `F_p(z)` and the field generated
by all of them is not finite-dimensional over `F_p(z)`, then `G` is not D-finite over `ℂ(z)`. -/
theorem hasseObs_not_isDFinite (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (hG : PowerSeries.constantCoeff G = 1)
    (halg : ∀ j, IsAlgebraic (RatFunc (ZMod p)) (hasseObsJetBar p G j))
    (hinf : ¬ FiniteDimensional (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G)))) :
    ¬ IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G) :=
  fun hD ↦ hinf (hasseObs_adjoin_finite p G hG halg hD)

/-- **The linear obstruction, subfield form.** Let `G ∈ ℤ⟦z⟧` have constant coefficient `1` and
let every reduced jet `ā_j` be algebraic over `F_p(z)`. If the field `F_p(z)(ā_j : j ≥ 0)` has
subfields of arbitrarily large degree over `F_p(z)` (for every `n` an intermediate field `F`
inside it with `n ≤ [F : F_p(z)]`), then `G` is not D-finite over `ℂ(z)`. -/
theorem hasseObs_not_isDFinite_of_subfields (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (hG : PowerSeries.constantCoeff G = 1)
    (halg : ∀ j, IsAlgebraic (RatFunc (ZMod p)) (hasseObsJetBar p G j))
    (h : ∀ n : ℕ, ∃ F : IntermediateField (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
      F ≤ IntermediateField.adjoin (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G)) ∧
        n ≤ Module.finrank (RatFunc (ZMod p)) F) :
    ¬ IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G) := by
  intro hD
  have hfd := hasseObs_adjoin_finite p G hG halg hD
  obtain ⟨F, hF, hn⟩ := h (Module.finrank (RatFunc (ZMod p))
    (IntermediateField.adjoin (RatFunc (ZMod p)) (Set.range (hasseObsJetBar p G))) + 1)
  have h2 := IntermediateField.finrank_le_of_le_right hF
  omega

/-- **The linear obstruction, unbounded-degree form.** Let `G ∈ ℤ⟦z⟧` have constant coefficient
`1`. If for every `n` some finite set `T` of indices has
`n ≤ [F_p(z)(ā_j : j ∈ T) : F_p(z)]` (`Module.finrank`, so that for `n ≥ 1` the extension is
finite and of degree at least `n`), then `G` is not D-finite over `ℂ(z)`. No algebraicity
hypothesis on the remaining jets is needed: the algebraic elements of the finite-dimensional
span of all jets generate a finite extension containing every such `F_p(z)(ā_j : j ∈ T)`. -/
theorem hasseObs_not_isDFinite_of_finrank (p : ℕ) [Fact p.Prime] (G : PowerSeries ℤ)
    (_hG : PowerSeries.constantCoeff G = 1)
    (h : ∀ n : ℕ, ∃ T : Finset ℕ, n ≤ Module.finrank (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)))) :
    ¬ IsDFinite (PowerSeries.map (Int.castRingHom ℂ) G) := by
  intro hD
  obtain ⟨T₀, hT₀⟩ := hasseObs_exists_finset_span p G hD
  have hA : Module.Finite (RatFunc (ZMod p))
      (Submodule.span (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T₀ : Set ℕ))) :=
    Module.Finite.span_of_finite _ (T₀.finite_toSet.image _)
  obtain ⟨W, hW⟩ : ∃ W : Submodule (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
      W = Submodule.span (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T₀ : Set ℕ)) ⊓
        Subalgebra.toSubmodule
          (algebraicClosure (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).toSubalgebra :=
    ⟨_, rfl⟩
  have hWfin : FiniteDimensional (RatFunc (ZMod p)) W := by
    rw [hW]
    exact Submodule.finiteDimensional_inf_left _ _
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr hWfin
  have hsalg : ∀ x ∈ (s : Set (LaurentSeries (ZMod p))), IsIntegral (RatFunc (ZMod p)) x := by
    intro x hx
    have hxW : x ∈ W := hs ▸ Submodule.subset_span hx
    rw [hW] at hxW
    exact mem_algebraicClosure_iff'.mp hxW.2
  have : Finite (s : Set (LaurentSeries (ZMod p))) := s.finite_toSet.to_subtype
  have hfd : FiniteDimensional (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p)) (s : Set (LaurentSeries (ZMod p)))) :=
    IntermediateField.finiteDimensional_adjoin hsalg
  obtain ⟨T, hT⟩ := h (Module.finrank (RatFunc (ZMod p))
    (IntermediateField.adjoin (RatFunc (ZMod p)) (s : Set (LaurentSeries (ZMod p)))) + 1)
  have : FiniteDimensional (RatFunc (ZMod p))
      (IntermediateField.adjoin (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ))) :=
    Module.finite_of_finrank_pos (by omega)
  have hle : IntermediateField.adjoin (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)) ≤
      IntermediateField.adjoin (RatFunc (ZMod p)) (s : Set (LaurentSeries (ZMod p))) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    have hmem : hasseObsJetBar p G j ∈
        IntermediateField.adjoin (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ)) :=
      IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩
    have halg : IsAlgebraic (RatFunc (ZMod p)) (hasseObsJetBar p G j) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨hasseObsJetBar p G j, hmem⟩ :
        IntermediateField.adjoin (RatFunc (ZMod p)) (hasseObsJetBar p G '' (T : Set ℕ))))).mp
        (Algebra.IsAlgebraic.isAlgebraic _)
    have hjW : hasseObsJetBar p G j ∈ W := by
      rw [hW]
      exact ⟨hT₀ j, mem_algebraicClosure_iff.mpr halg⟩
    rw [← hs] at hjW
    have h1 : Submodule.span (RatFunc (ZMod p)) (s : Set (LaurentSeries (ZMod p))) ≤
        Subalgebra.toSubmodule (IntermediateField.adjoin (RatFunc (ZMod p))
          (s : Set (LaurentSeries (ZMod p)))).toSubalgebra :=
      Submodule.span_le.mpr (IntermediateField.subset_adjoin _ _)
    exact h1 hjW
  have h2 := IntermediateField.finrank_le_of_le_right hle
  omega

end Ising3D
