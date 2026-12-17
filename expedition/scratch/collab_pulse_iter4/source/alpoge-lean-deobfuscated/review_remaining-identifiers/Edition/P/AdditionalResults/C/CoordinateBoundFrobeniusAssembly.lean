/- Reading edition
Proves eventual statements over primes p ≡ 1 modulo m about Frobenius lifted submodules,
products of powers, nonvanishing of reductions, and chain stabilization used to assemble
coordinate bounds.
-/

import P.AdditionalResults.M.ModPReductionStatementChain
import P.AdditionalResults.T.TensorProductValuationLemmas
import P.AdditionalResults.R.ReducedProductSubmodules
import P.AdditionalResults.F.FrobeniusSemilinearSpanDescent

set_option autoImplicit false
noncomputable section
namespace DifferentialHeightBounds.CoordinateBoundAssembly
open BoundContext Submodule Set Filter UniformBounds2 UniformBounds2.FiberPowerReductionProof Pointwise
open DerivationHeights.Frame2 (IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan exists_cartier_operator)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (mem_reduceSpan_iff reduce_mul4)
open DerivationHeights.ModPReduction.GradedModuleValuations (algebraMap_reduce reduce_surjective2 eventually_reduceSpan_prod eventually_reduceSpan_span_pow eventually_prime2 fg_finset_prod reduce_one3)
open Coordinates4 (Qbar)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Algebra Ω L] [Algebra Qbar L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def EventuallyForReductions (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [Corresponds (W Ω p) (W R p)], (upperThreshold (W R p) →+ upperThreshold (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)] C j, IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def approxClosure (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  EventuallyForReductions W t y m fun p _ C j => ∀ g ∈ residueImageSpan (W Ω p) (W R p) U ^ j * residueImageSpan _ _ H, C g ∈ residueImageSpan (W Ω p) (W R p) V
variable {W : ValuationFamily Qbar} {ι : I → R →ₐ[Ω] L} [IsScalarTower Qbar Ω R] [IsScalarTower Qbar Ω L] [boundedStrip Qbar Ω] [boundedStrip Qbar R] [boundedStrip Qbar L] {t : τ → Ω} {y : κ → R}
theorem power_bound_of_integral_basis_change (lim : ExistsGrowthSubmodule) (hW : IntegralChangeOfBasis W) {D₀ D₁} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (degree5 : v.Finite)
    (hFinite42 : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, IsDiscreteValuationRingOver Qbar O → DerivativeDichotomy D₁ O m (span Qbar (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span Qbar v)
      (span Qbar (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span Qbar h) g) → g ∈ V) : approxClosure W t y m (span Ω v) (span Ω h) V := by
  have hFinRange := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := Qbar) hFinRange).pow n
  obtain ⟨M, -, hMSub, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span degree5)) ((f1 (Fintype.card τ)).mul (fg_span hFinite42)) D₁ f₁
  have hMSubV : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold approxClosure EventuallyForReductions
  unfold DerivationHeights.ModPReduction.Good at hMSub
  filter_upwards [hMSub, (reductionAxioms_holds W hW Qbar R).1, (reductionAxioms_holds W hW Qbar Ω).1, (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives f₀), eventually_prime2, ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span degree5)).1,
    ((reductionAxioms_holds W hW Qbar R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span hFinite42)).1, eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hFinRange (Fintype.card τ * m), eventually_reduceSpan_span_pow reductionAxioms_holds hW Qbar hFinRange (Fintype.card τ),
    (reductionAxioms_holds W hW Qbar R).2.2.1 _ degree5, (reductionAxioms_holds W hW Qbar R).2.2.1 _ hFinite42, (reductionAxioms_holds W hW Ω R).2.2.1 _ degree5, (reductionAxioms_holds W hW Ω R).2.2.1 _ hFinite42] with p hMSub one_mem_pow2 hIntegral80 f2 hp b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size hNoInfinite hBoundRest c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := exists_cartier_operator p _ _ τ _ E hp f2
  have e1 : residueImage2 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 _ ∘ t)) := by
    rw [image_insert_eq, reduce_one3, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebraMap_reduce _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds2.FieldTensorLift.semilinear_mem_of_pbasis_span (k := upperThreshold (W Qbar p)) p C hC.lin (residueImage2 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := hMSub C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [b1.1, b2.1, first_index_card_le_two_pow_T, first_construction_cost_le_size, hNoInfinite.1, hBoundRest.1, pow_mul_pow_combine, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', hMSubV x' hx', e⟩
theorem eventually_frobenius_lift_bound (hW : IntegralChangeOfBasis W) (t : τ → Ω) {M B : Submodule Qbar L} (𝒦 : Submodule Qbar L) (hMFG3 : M.FG) (hB : B = span Qbar (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Qbar p) (W L p)] [Corresponds (W Ω p) (W L p)] j, p = m * j + 1 → residueImageSpan (W Qbar p) (W L p) (M * B ^ (q * m)) ^ j * residueImageSpan _ _ 𝒦 =
      span (upperThreshold (W Qbar p)) (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) ^ (q * (p - 1)) * (residueImageSpan _ _ M ^ j * residueImageSpan _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have hBFG2 : B.FG := hB ▸ fg_span f
  filter_upwards [((reductionAxioms_holds W hW Qbar L).2.2.2 _ _ hMFG3 (hBFG2.pow (q * m))).1, eventually_reduce_pow hW hBFG2 (q * m), (reductionAxioms_holds W hW Qbar L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have hSpanEq : residueImageSpan (W Qbar p) (W L p) B = span (upperThreshold (W Qbar p)) (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, reduce_one3, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebraMap_reduce _ _).symm)
  rw [e1, a.1, b, hSpanEq]
  exact mul_pow_mul_eq_collect_right_powers _ _ _ _ _ _
theorem one2 (cartier_span_product_statement : CartierProductCompatibility) (lim : ExistsGrowthSubmodule) (hW : IntegralChangeOfBasis W) {D₀ D₁ D₂} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : TranscendenceBasisWithDualDerivations (k := Qbar) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule Qbar L} (fU : U.FG) (hHFG : H.FG) (hVFG2 : V.FG) (hUnit11 : 𝒰.FG) (hKFG2 : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (hFrobEq : span Ω (𝒰 : Set L) = pm ι U) (hSpanK2 : span Ω (𝒦 : Set L) = pm ι H) (cl : approxClosure W t y m U H V) : ∃ M : Submodule Qbar L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, IsDiscreteValuationRingOver Qbar O → DerivativeDichotomy D₂ O m (𝒰 * span Qbar (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      EventuallyForReductions W t y m fun p _ C j => ∀ F ≤ residueImageSpan (W Ω p) (W R p) V, IsRightInvertible p (residueImage2 _ ∘ y) C (residueImageSpan _ _ U ^ j * residueImageSpan _ _ H) F → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span Qbar (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have hBFG2 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := eventually_frobenius_lift_bound hW t 𝒦 hUnit11 hB m (Fintype.card τ)
  have cr := exists_nonzero_common_multiplier cartier_span_product_statement hW f₀ f₁ f₂
  obtain ⟨M, hMFG3, hMSpan, hMBound, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (hUnit11.mul (hBFG2.pow (Fintype.card τ * m))) hKFG2 D₂ f₂
  unfold approxClosure EventuallyForReductions at cl
  unfold EventuallyForReductions
  have hGenSys := hMBound Ω (pm ι V) (fg_finset_prod Finset.univ fun i => hVFG2.map (ι i).toLinearMap) (by
    unfold DerivationHeights.ModPReduction.Good
    filter_upwards [eventually_corresponds_all_pairs Ω R L hW, hom ι hW, cr, ke, cl, eventually_reduce_prodMap ι hW hVFG2, eventually_reduce_prodMap ι hW fU, eventually_reduce_prodMap ι hW hHFG, eventually_span_reduce_comm Ω hW hUnit11, eventually_span_reduce_comm Ω hW hKFG2] with p o hm cr ke cl bV hReduceU hReduceH bu hSpanReduceK _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := slotDegree (W Qbar p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (mem_pm_pow_mul_of_mem_span_pow_mul ι' (residueImage2 _ ∘ t) (M := residueImageSpan (W Qbar p) (W L p) 𝒰)
      (Eq.trans bu (by rw [hFrobEq]; exact hReduceU ι' h)).le (Eq.trans hSpanReduceK (by rw [hSpanK2]; exact hReduceH ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := mem_reduceSpan_iff.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, hMFG3, fun g hg => ⟨hGenSys hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold DerivationHeights.ModPReduction.Good at hMSpan
  filter_upwards [eventually_corresponds_all_pairs Ω R L hW, hom ι hW, cr, ke, eventually_reduce_prodMap ι hW fU, eventually_reduce_prodMap ι hW hHFG, eventually_span_reduce_comm Ω hW hUnit11, eventually_span_reduce_comm Ω hW hKFG2, hMSpan] with p o hm cr ke hReduceU hReduceH bu hSpanReduceK hgMem8 _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := slotDegree (W Qbar p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (span_reduced_prod_eq_prodMap h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (residueImageSpan _ _ 𝒰 ^ j * residueImageSpan _ _ 𝒦) on.2 (by rw [span_pow_mul_of_tower, bu, hSpanReduceK, hFrobEq, hSpanK2, hReduceU ι' h, hReduceH ι' h, prodMap_pow_mul])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), hgMem8 C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : IntegralChangeOfBasis W) {a : R} (h : a ≠ 0) : ∀ᶠ p in primesAtTop, residueImage2 (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := reduce_mul4 m m'
  rw [mul_inv_cancel₀ h, reduce_one3] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem eventually_frobenius_mul_pow (hW : IntegralChangeOfBasis W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Ω p) (W R p)], residueImageSpan (W Ω p) (W R p) (U ^ j * K) = residueImageSpan _ _ U ^ j * residueImageSpan _ _ K := by
  filter_upwards [eventually_reduceSpan_prod reductionAxioms_holds hW (Finset.range j) fun _ => f, ((reductionAxioms_holds W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem submodule_comparison_of_integral_basis_change (main_holds2 : OperatorChainStabilizes) (hW : IntegralChangeOfBasis W) {D₀ D₁} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (hVFG2 : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (hKFG3 : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : ImportedChain (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), approxClosure W t y m U (U ^ (n - i) * K i) V) :
    EventuallyForReductions W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ residueImageSpan (W Ω p) (W R p) V, IsRightInvertible p (residueImage2 _ ∘ y) C (residueImageSpan _ _ U ^ j * residueImageSpan _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (residueImage2 (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 hVFG2
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η hEta2 hEntryNe5 using fun i : Fin (n + 1) => exists_ne_zero_mem_pow_mul y r hρ (hKFG3 i i.is_le).2 (n - i)
  have hFinite := (finite_range y).insert 1
  unfold approxClosure EventuallyForReductions at cl
  unfold EventuallyForReductions
  filter_upwards [eventually_all.2 cl, (reductionAxioms_holds W hW Qbar Ω).1, (reductionAxioms_holds W hW Qbar R).1, eventually_prime2, (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives f₀), (residue_degree_trace_compat W hW R R).2 _ _ D₁ (survives f₁),
    (reductionAxioms_holds W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => eventually_frobenius_mul_pow hW fU (hKFG3 i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (hEntryNe5 i), nz hW r,
    eventually_frobenius_mul_pow hW (fg_span (R := Ω) hFinite) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (reductionAxioms_holds W hW Ω R).2.2.1 _ hFinite, (reductionAxioms_holds W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 one_mem_pow2 hIntegral80 pp k1_2 hShiftedCoeffMem htPos2 gens6 hEtaVal2 hRhoAux6 b1 b2 first_index_card_le_two_pow_T _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨E₀, g₀, -⟩ := k1_2
  obtain ⟨Δ, f, hΔ⟩ := hShiftedCoeffMem
  have := slotDegree (W Qbar p) (W Ω p) (W R p)
  have hReduceComp : residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 (W Ω p) ∘ t) (residueImage2 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(algebraMap_reduce _ _).symm, rfl]
  rw [hReduceComp] at f hC
  have hSpanEq2 : residueImageSpan (W Ω p) (W R p) V = span _ (range (residueImage2 (W R p) ∘ g)) :=
    (congrArg (residueImageSpan (W Ω p) (W R p)) hg.symm).trans (htPos2.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hReduceMul : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → residueImage2 _ a * residueImage2 _ b ∈ residueImageSpan (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, reduce_mul4 p q⟩
  have e : ∀ i : Fin (n + 1), residueImageSpan (W Ω p) (W R p) U ^ (j + n - i) * residueImageSpan _ _ (K i) = residueImageSpan _ _ U ^ j * residueImageSpan _ _ (U ^ (n - i) * K i) := fun i => by
    rw [gens6 i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have hSpanLe : span (upperThreshold (W Ω p)) {residueImage2 (W R p) ρ} * span _ (insert 1 (range (residueImage2 (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ residueImageSpan (W Ω p) (W R p) U := by
    have : residueImageSpan (W Ω p) (W R p) _ ≤ residueImageSpan (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [b1, b2.1, first_index_card_le_two_pow_T.1, image_singleton, image_insert_eq, reduce_one3, ← range_comp, mul_comm] at this
  obtain ⟨x1, hxSpec⟩ := main_holds2 p (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := hxSpec (residueImageSpan _ _ U) (residueImageSpan _ _ V) (fun i => residueImageSpan _ _ (K i)) n (j + n) (by rw [hSpanEq2]; exact fg_span (finite_range _))
    (by rw [hSpanEq2]; exact ((finrank_range_le_card (residueImage2 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v hvMem η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := mem_reduceSpan_iff.1 hvMem
      obtain ⟨η, e1, e2, rfl⟩ := mem_reduceSpan_iff.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨hReduceMul v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨hReduceMul (hΔ _ v v2).1 e2 (a2 a).1, hReduceMul v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j hRhoAux6) (hEtaVal2 i))
  exact ⟨i, F, lF, on, _, h0, map_monomial_mul_mem_of_pow_semilinear C lin _ hSpanLe hp pp.two_le (show _ ∈ residueImageSpan (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, hEta2 i, rfl⟩) on.1 c α⟩
end DifferentialHeightBounds.CoordinateBoundAssembly
