/- Reading edition
Studies products of images of a submodule under several embeddings, proving power and span
identities, and shows these products commute eventually with reduction maps along a filter
of good primes.
-/

import P.AdditionalResults.C.CartierReductionChains
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.F.FrameMatrixMainAssembly

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.FiberPowerReductionProof
open Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan CompatibleReduction exists_cartier_operator)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (mem_reduceSpan_iff reduce_prod2)
open DerivationHeights.ModPReduction.GradedModuleValuations (algebraMap_reduce reduce_surjective2 eventually_reduceSpan_prod eventually_prime2 fg_finset_prod reduce_one3)
open Coordinates4 (Qbar)
theorem hFlatRep {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  { charZero_of_algebra Qbar K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem survives {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : TranscendenceBasisWithDualDerivations z D) : Frame2 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.sector_and_auxiliary_inputs⟩
theorem curve_valuation_ratio_cases {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem prodMap_pow_mul (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem prodMap_eq_span_prod (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem span_pow_mul_of_tower (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem mem_pm_pow_mul_of_mem_span_pow_mul {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← prodMap_pow_mul] at c
  refine c ?_
  have d := (span_pow_mul_of_tower Ω _ _ e).le a
  rwa [span_span_of_tower, span_pow_mul_of_tower] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem slotDegree [Corresponds A B] [Corresponds B T] [Corresponds A T] : IsScalarTower (upperThreshold A) (upperThreshold B) (upperThreshold T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := reduce_surjective2 _ c
  rw [algebraMap_reduce, algebraMap_reduce, algebraMap_reduce, ← IsScalarTower.algebraMap_apply]
theorem map_frobenius_lift2 [Corresponds B S] [Corresponds B T] {j : R →ₐ[Ω] L} {j' : upperThreshold S →ₐ[upperThreshold B] upperThreshold T} (h : ∀ g, j' (residueImage2 _ g) = residueImage2 _ (j g)) (E : Submodule Ω R) :
    (residueImageSpan B S E).map j'.toLinearMap = residueImageSpan B T (E.map j.toLinearMap) := by
  rw [residueImageSpan, residueImageSpan, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Algebra Ω L] [Algebra Qbar L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : ValuationFamily Qbar} {ι : I → R →ₐ[Ω] L}
theorem span_reduced_prod_eq_prodMap {p : ℕ} [Corresponds (W Ω p) (W R p)] [Corresponds (W Ω p) (W L p)] {ι' : I → upperThreshold (W R p) →ₐ[upperThreshold (W Ω p)] upperThreshold (W L p)} (h : ∀ i g, ι' i (residueImage2 _ g) = residueImage2 _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (upperThreshold (W Ω p)) (upperThreshold (W R p))} (l : F ≤ residueImageSpan _ _ V) :
    span (upperThreshold (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ exists_finite_orbit_representatives2 W V p F) ∧ a = residueImage2 (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [prodMap_eq_span_prod]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => residueImage2 _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, reduce_prod2 _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => mem_reduceSpan_iff.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show residueImage2 _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, reduce_prod2 _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower Qbar Ω R] [IsScalarTower Qbar Ω L] [boundedStrip Qbar Ω] [boundedStrip Qbar R] [boundedStrip Qbar L]
variable (Ω R L) in
theorem eventually_corresponds_all_pairs (hW : IntegralChangeOfBasis W) : ∀ᶠ p in primesAtTop, Nonempty (Corresponds (W Qbar p) (W Ω p)) ∧ Nonempty (Corresponds (W Qbar p) (W R p)) ∧ Nonempty (Corresponds (W Qbar p) (W L p)) ∧
    Nonempty (Corresponds (W Ω p) (W R p)) ∧ Nonempty (Corresponds (W Ω p) (W L p)) := by
  filter_upwards [(reductionAxioms_holds W hW Qbar Ω).1, (reductionAxioms_holds W hW Qbar R).1, (reductionAxioms_holds W hW Qbar L).1, (reductionAxioms_holds W hW Ω R).1, (reductionAxioms_holds W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : IntegralChangeOfBasis W) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Ω p) (W L p)], ∃ ι' : I → upperThreshold (W R p) →ₐ[upperThreshold (W Ω p)] upperThreshold (W L p),
    (∀ i g, ι' i (residueImage2 _ g) = residueImage2 _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in primesAtTop, ∃ β, CompatibleReduction (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower Qbar R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars Qbar).commutes c).symm
    exact (reductionAxioms_holds W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.bounded_of_le9⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := reduce_surjective2 _ c
    rw [algebraMap_reduce, algebraMap_reduce]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem eventually_reduce_pow (hW : IntegralChangeOfBasis W) {U : Submodule Qbar L} (f : U.FG) (j : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Qbar p) (W L p)], residueImageSpan (W Qbar p) (W L p) (U ^ j) = residueImageSpan _ _ U ^ j := by
  filter_upwards [eventually_reduceSpan_prod reductionAxioms_holds hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem eventually_span_reduce_comm (hW : IntegralChangeOfBasis W) {U : Submodule Qbar L} (f : U.FG) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Qbar p) (W Ω p)] [Corresponds (W Qbar p) (W L p)] [Corresponds (W Ω p) (W L p)],
    span (upperThreshold (W Ω p)) (residueImageSpan (W Qbar p) (W L p) U : Set (upperThreshold (W L p))) = residueImageSpan _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(reductionAxioms_holds W hW Qbar L).2.2.1 s s.finite_toSet, (reductionAxioms_holds W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := slotDegree (W Qbar p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem eventually_reduce_prodMap (hW : IntegralChangeOfBasis W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] [Corresponds (W Ω p) (W L p)] (ι' : I → upperThreshold (W R p) →ₐ[upperThreshold (W Ω p)] upperThreshold (W L p)),
    (∀ i g, ι' i (residueImage2 _ g) = residueImage2 _ (ι i g)) → residueImageSpan (W Ω p) (W L p) (pm ι V) = pm ι' (residueImageSpan _ _ V) := by
  filter_upwards [eventually_reduceSpan_prod reductionAxioms_holds hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (map_frobenius_lift2 (h i) V).symm)
theorem exists_nonzero_common_multiplier [DecidableEq I] (cartier_span_product_statement : CartierProductCompatibility) (hW : IntegralChangeOfBasis W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : TranscendenceBasisWithDualDerivations (k := Qbar) (Z t y ι) D₂) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Qbar p) (W Ω p)] [Corresponds (W Qbar p) (W R p)] [Corresponds (W Qbar p) (W L p)] [Corresponds (W Ω p) (W R p)] [Corresponds (W Ω p) (W L p)],
    (∃ C, IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', IsCartierOperator2 p (residueImage2 (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → upperThreshold (W R p) →ₐ[upperThreshold (W Ω p)] upperThreshold (W L p)),
      (∀ i g, ι' i (residueImage2 _ g) = residueImage2 _ (ι i g)) → ∀ C C', IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → IsCartierOperator2 p (residueImage2 (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (upperThreshold (W Ω p)) (upperThreshold (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (upperThreshold (W Qbar p)) (upperThreshold (W L p)),
          CartierImageCondition p (residueImage2 _ ∘ y) C Θ F → span (upperThreshold (W Ω p)) (G : Set (upperThreshold (W L p))) = pm ι' Θ → span (upperThreshold (W Ω p)) (C' '' (span (upperThreshold (W Qbar p))
            (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(residue_degree_trace_compat W hW Ω Ω).2 _ _ D₀ (survives f₀), (residue_degree_trace_compat W hW R R).2 _ _ D₁ (survives f₁), (residue_degree_trace_compat W hW L L).2 _ _ D₂ (survives f₂), (reductionAxioms_holds W hW Qbar L).1, eventually_prime2] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨exists_cartier_operator p (upperThreshold (W Qbar p)) _ _ _ E₁ pp g₁, exists_cartier_operator p (upperThreshold (W Qbar p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 _ ∘ t) (residueImage2 _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(algebraMap_reduce _ _).symm, rfl]
  have e2 : residueImage2 (W L p) ∘ Z t y ι = Z (residueImage2 _ ∘ t) (residueImage2 _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(algebraMap_reduce _ _).symm, (h _ _).symm]
  have := slotDegree (W Qbar p) (W Ω p) (W R p)
  have := slotDegree (W Qbar p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact cartier_span_product_statement p (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) τ κ (residueImage2 _ ∘ t) (residueImage2 _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (upperThreshold (W L p)) I ι' C' hC'
end
end UniformBounds2.FiberPowerReductionProof
