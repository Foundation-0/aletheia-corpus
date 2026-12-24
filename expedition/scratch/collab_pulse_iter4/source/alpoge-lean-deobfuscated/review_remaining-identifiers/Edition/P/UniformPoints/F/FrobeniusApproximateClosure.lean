/- Reading edition
Defines exponent conditions along a filter of primes and approximate closure of submodules
under Cartier-type operators, and proves product identities for Frobenius lifts of spans
built from transcendental coordinates.
-/

import P.UniformPoints.C.CartierOperatorEstimates
import P.AdditionalResults.C.CoordinateBoundFrobeniusAssembly
import P.AdditionalResults.O.OperatorChainStabilizationProof

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ReductionAndGaloisComparison.V
open BoundContext Submodule Set Filter UniformBounds2 UniformBounds2.FiberPowerReductionProof
open Fintype (card)
open DerivationHeights.Frame2 (IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan exists_cartier_operator)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (mem_reduceSpan_iff reduce_mul4 reduce_prod2)
open DerivationHeights.ModPReduction.GradedModuleValuations (algebraMap_reduce eventually_reduceSpan_prod eventually_reduceSpan_span_pow eventually_prime2 fg_finset_prod reduce_one3)
open Coordinates4 (Qbar)
open DifferentialHeightBounds.CoordinateBoundAssembly (nz eventually_frobenius_mul_pow bound_mem_span_mul)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Algebra Ω L] [Algebra Qbar L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def ExponentVector (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [Corresponds (W Ω p) (W R p)], (upperThreshold (W R p) →+ upperThreshold (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] C j, IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def approxClosure (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  ExponentVector W t y s r fun p _ C j => ∀ g ∈ residueImageSpan (W Ω p) (W R p) U ^ (a * j) * residueImageSpan _ _ H, C g ∈ residueImageSpan (W Ω p) (W R p) V
variable {W : ValuationFamily Qbar} {ι : I → R →ₐ[Ω] L} [IsScalarTower Qbar Ω R] [IsScalarTower Qbar Ω L] [boundedStrip Qbar Ω] [boundedStrip Qbar R] [boundedStrip Qbar L] {t : τ → Ω} {y : κ → R}
theorem power_bound_of_integral_basis_change (lim : ExistsGrowthSubmodule) (hW : IntegralChangeOfBasis W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, IsDiscreteValuationRingOver Ω O → ∀ m g γ, HasLogJacobianValuationBound D₁ O m g γ ↔ HasLogJacobianValuationBound D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (hHFG : H.FG) (hSpanLe23 : U ≤ inWidth D s)
    (hHLe17 : H ≤ inWidth D ((r + 1) * a + 1)) : approxClosure W t y s r a U H (inWidth D (a + 1)) := by
  obtain ⟨v, hvSub, rfl⟩ := fg_def.1 fU
  obtain ⟨h, hhSub, rfl⟩ := fg_def.1 hHFG
  have hFinRange := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := Qbar) hFinRange).pow n
  have f2 := (fg_span (R := Qbar) hvSub).pow a
  obtain ⟨M, -, hLimSpec, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span hhSub)) D₁ f₁
  have hMemLevel : ∀ g ∈ M, g ∈ inWidth D (a + 1) := fun g hg => mem_in_width_iff_height_conductor_bound.2 fun O o => (rel O o _ _ _).1 (by
    have o' : IsDiscreteValuationRingOver Qbar O := o.dropUnit
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨bound_mul_of_mem_span_pow t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (mem_in_width_iff_height_conductor_bound.1 (hSpanLe23 (subset_span hx)) O o),
        bound_mem_span_mul t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (mem_in_width_iff_height_conductor_bound.1 (hHLe17 (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold approxClosure ExponentVector
  unfold DerivationHeights.ModPReduction.Good at hLimSpec
  filter_upwards [hLimSpec, (reductionAxioms_holds W hW Qbar R).1, (reductionAxioms_holds W hW Qbar Ω).1, (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives f₀), eventually_prime2, ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span hhSub)).1, eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hFinRange (card τ * s), eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hFinRange (card τ * (r + 1)),
    eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hvSub a, (reductionAxioms_holds W hW Qbar R).2.2.1 _ hhSub, (reductionAxioms_holds W hW Ω R).2.2.1 _ hvSub, (reductionAxioms_holds W hW Ω R).2.2.1 _ hhSub] with p hLimSpec one_mem_pow2 hIntegral80 f2 hp b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size hNoInfinite hBoundRest c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := exists_cartier_operator p _ _ τ _ E hp f2
  have e1 : residueImage2 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 _ ∘ t)) := by
    rw [image_insert_eq, reduce_one3, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebraMap_reduce _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds2.FieldTensorLift.semilinear_mem_of_pbasis_span (k := upperThreshold (W Qbar p)) p C hC.lin (residueImage2 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := hLimSpec C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [b1.1, b2.1, first_index_card_le_two_pow_T, first_construction_cost_le_size, hNoInfinite, hBoundRest.1, mul_pow_mul_eq_collect_left_powers, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', hMemLevel x' hx', e⟩
theorem eventually_frobenius_lift_bound (hW : IntegralChangeOfBasis W) (t : τ → Ω) {M 𝒦 B : Submodule Qbar L} (hMFG3 : M.FG) (hKFG2 : 𝒦.FG) (hB : B = span Qbar (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Qbar p) (W L p)] [Corresponds (W Ω p) (W L p)] j, p = s * j + (r + 1) → residueImageSpan (W Qbar p) (W L p) (M ^ a * B ^ (q * s)) ^ j * residueImageSpan _ _ (𝒦 * B ^ (q * r)) =
      span (upperThreshold (W Qbar p)) (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) ^ (q * (p - 1)) * (residueImageSpan _ _ M ^ (a * j) * residueImageSpan _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have hBFG2 : B.FG := hB ▸ fg_span f
  filter_upwards [((reductionAxioms_holds W hW Qbar L).2.2.2 _ _ (hMFG3.pow a) (hBFG2.pow (q * s))).1, ((reductionAxioms_holds W hW Qbar L).2.2.2 _ _ hKFG2 (hBFG2.pow (q * r))).1, eventually_reduce_pow hW hMFG3 a, eventually_reduce_pow hW hBFG2 (q * s),
    eventually_reduce_pow hW hBFG2 (q * r), (reductionAxioms_holds W hW Qbar L).2.2.1 _ f] with p a1 a2 b1 b2 first_index_card_le_two_pow_T c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have hSpanEq : residueImageSpan (W Qbar p) (W L p) B = span (upperThreshold (W Qbar p)) (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, reduce_one3, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebraMap_reduce _ _).symm)
  rw [e1, a1.1, a2.1, b1, b2, first_index_card_le_two_pow_T, hSpanEq]
  exact mul_pow_mul_eq_collect_right_powers _ _ _ _ _ _ _ _
theorem one2 (cartier_span_product_statement : CartierProductCompatibility) (lim : ExistsGrowthSubmodule) (hW : IntegralChangeOfBasis W) {D₀ D₁ D₂} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : TranscendenceBasisWithDualDerivations (k := Qbar) (Z t y ι) D₂) (un : ∀ D, TranscendenceBasisWithDualDerivations (k := Qbar) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule Qbar L} (fU : U.FG) (hKFG3 : K.FG) (hVFG2 : V.FG)
    (hMFG3 : M.FG) (hKFG2 : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : approxClosure W t y s r a U K V) (hSpanK2 : span Ω (𝒦 : Set L) = pm ι K)
    (hKGrowth : ∀ g ∈ 𝒦, Good Qbar t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, Good Qbar t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule Qbar L, M'.FG ∧
      (∀ g ∈ M', Good Qbar t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ ExponentVector W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ residueImageSpan (W Ω p) (W R p) V, IsRightInvertible p (residueImage2 _ ∘ y) C (span _ (residueImage2 (W R p) '' G) ^ (a * j) * residueImageSpan _ _ K) F → ReductionSpanGenerated W ι p G M → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span Qbar (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have hBFG2 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := eventually_frobenius_lift_bound hW t hMFG3 hKFG2 hB s (card τ) r a
  have cr := exists_nonzero_common_multiplier cartier_span_product_statement hW f₀ f₁ f₂
  obtain ⟨M', hFG, hMPrimeSpec, combinedGenSystem, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((hMFG3.pow a).mul (hBFG2.pow (card τ * s))) (hKFG2.mul (hBFG2.pow (card τ * r))) D₂ f₂
  unfold approxClosure ExponentVector at cl
  unfold ExponentVector
  have hSpanLe23 := combinedGenSystem Ω (pm ι V) (fg_finset_prod Finset.univ fun i => hVFG2.map (ι i).toLinearMap) (by
    unfold DerivationHeights.ModPReduction.Good
    filter_upwards [eventually_corresponds_all_pairs Ω R L hW, hom ι hW, cr, ke, cl, eventually_reduce_prodMap ι hW hVFG2, eventually_reduce_prodMap ι hW fU, eventually_reduce_prodMap ι hW hKFG3, eventually_span_reduce_comm Ω hW hKFG2] with p o hm cr ke cl bV hReduceU gens6 hSpanReduceK _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := slotDegree (W Qbar p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (mem_pm_pow_mul_of_mem_span_pow_mul ι' (residueImage2 _ ∘ t) (M := residueImageSpan (W Qbar p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := mem_reduceSpan_iff.1 x
        exact mem_reduceSpan_iff.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (hReduceU ι' h).le) (Eq.trans hSpanReduceK (by rw [hSpanK2]; exact gens6 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := mem_reduceSpan_iff.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', hFG, fun g hg => ⟨fun D hD O relativeDimGain => ?_, hSpanLe23 hg⟩, ?_⟩
  · rw [un D hD]
    refine right_base_of_compatible_forms relativeDimGain.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O relativeDimGain) (fun g x => hKGrowth g x D₂ f₂ O relativeDimGain) fun β hBetaMem h => val O relativeDimGain a β hBetaMem h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold DerivationHeights.ModPReduction.Good at hMPrimeSpec
    filter_upwards [eventually_corresponds_all_pairs Ω R L hW, hom ι hW, cr, ke, eventually_reduce_prodMap ι hW hKFG3, eventually_span_reduce_comm Ω hW hKFG2, hMPrimeSpec] with p o hm cr ke gens6 hSpanReduceK hgMem8 _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := slotDegree (W Qbar p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (span_reduced_prod_eq_prodMap h h' lF)
    have hReduceProd := span_products_eq_prod_map_span ι' (residueImage2 (W R p)) (fun g => residueImage2 (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (reduce_prod2 _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (upperThreshold (W Ω p)) (residueImage2 (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on hReduceProd
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ residueImageSpan (W Qbar p) (W L p) M, span (upperThreshold (W Ω p)) (M₀ : Set (upperThreshold (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ residueImageSpan _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) hReduceProd.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * residueImageSpan _ _ 𝒦) on.2 (by rw [span_pow_mul_of_tower, e₀, hSpanReduceK, hSpanK2, gens6 ι' h, prodMap_pow_mul])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), hgMem8 C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem submodule_comparison_of_integral_basis_change (hW : IntegralChangeOfBasis W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (hVFG2 : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (hKFG3 : ∀ i ≤ n, K i ≠ ⊥) (ch : ImportedChain (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (hIndexJ : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), approxClosure W t y s (s * (N + i)) a U (K i) V) : ExponentVector W t y s 0 fun p _ C _ => ∀ G ≤ residueImageSpan (W Ω p) (W R p) U,
      residueImageSpan (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ residueImageSpan (W Ω p) (W R p) V,
        IsRightInvertible p (residueImage2 _ ∘ y) C (G ^ (a * j) * residueImageSpan _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (residueImage2 (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 hVFG2
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η hEta2 hEntryNe5 using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (hKFG3 i i.is_le)
  have hFiniteInsert := (finite_range z).insert 1
  unfold approxClosure ExponentVector at cl
  unfold ExponentVector
  filter_upwards [eventually_all.2 cl, (reductionAxioms_holds W hW Qbar Ω).1, (reductionAxioms_holds W hW Qbar R).1, eventually_prime2, (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives f₀), (residue_degree_trace_compat W hW R R).2 _ _ D₁ (survives f₁),
    (residue_degree_trace_compat W hW R R).2 _ _ D₃ (survives f₃), (reductionAxioms_holds W hW Ω R).2.2.1 _ (finite_range g), eventually_reduceSpan_prod reductionAxioms_holds hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (hEntryNe5 i), nz hW r,
    eventually_frobenius_mul_pow hW (fg_span (R := Ω) hFiniteInsert) (fg_span_singleton ρ) J, (reductionAxioms_holds W hW Ω R).2.2.1 _ hFiniteInsert, (reductionAxioms_holds W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : primesAtTop ≤ atTop)] with p c1 one_mem_pow2 hIntegral80 pp k1_2 hShiftedCoeffMem hCoeffMem40 htPos2 hReduceU hEtaVal2 hRhoAux6 b1 b2 first_index_card_le_two_pow_T size2 _ C j hC hp G hBaseLe13 hImage23
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨E₀, g₀, -⟩ := k1_2
  obtain ⟨Δ, f, hΔ⟩ := hShiftedCoeffMem
  obtain ⟨hFieldPrep, g₃, -⟩ := hCoeffMem40
  obtain ⟨C₃, hCartierSpec⟩ := exists_cartier_operator p (upperThreshold (W Qbar p)) _ _ _ hFieldPrep pp g₃
  have := slotDegree (W Qbar p) (W Ω p) (W R p)
  have hReduceElim : ∀ y : κ → R, residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 (W Ω p) ∘ t) (residueImage2 (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(algebraMap_reduce _ _).symm, rfl]
  rw [hReduceElim] at f hC hCartierSpec
  have hSpanEq2 : residueImageSpan (W Ω p) (W R p) V = span _ (range (residueImage2 (W R p) ∘ g)) :=
    (congrArg (residueImageSpan (W Ω p) (W R p)) hg.symm).trans (htPos2.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hReduceMul : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → residueImage2 _ a * residueImage2 _ b ∈ residueImageSpan (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, reduce_mul4 p q⟩
  have hProdBound := hReduceU
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at hProdBound
  rw [b1, b2.1, first_index_card_le_two_pow_T.1, image_singleton, image_insert_eq, reduce_one3, ← range_comp] at hImage23
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans size2).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, hX1Spec⟩ := DifferentialHeightBounds.FieldTensorLift.main_holds2 p (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := hX1Spec (G ^ a) (residueImageSpan _ _ V) (fun i => residueImageSpan _ _ (K i)) n (j + n) (by rw [hSpanEq2]; exact fg_span (finite_range _))
    (by rw [hSpanEq2]; exact ((finrank_range_le_card (residueImage2 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v hvMem η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := mem_reduceSpan_iff.1 (hProdBound.ge (pow_le_pow_left' hBaseLe13 a hvMem))
      obtain ⟨η, e1, e2, rfl⟩ := mem_reduceSpan_iff.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨hReduceMul v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨hReduceMul (hΔ _ v v2).1 e2 (a2 a).1, hReduceMul v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' hBaseLe13 _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := exists_smul_monomial_image_ne_zero C lin hCartierSpec.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) hRhoAux6) (hEtaVal2 ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, map_monomial_mul_mem_of_pow_semilinear C lin _ hImage23 (succ_mul_le_of_split_exponent (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans size2) hIndexJ) (show _ ∈ residueImageSpan (W Ω p) (W R p) (K i) from subset_span ⟨_, hEta2 ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end UniformPoints2.ReductionAndGaloisComparison.V
