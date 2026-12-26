/- Reading edition
Assembles many previously established frameworks, including local Jacobian bounds, control
assignments and frame parametrizations, to prove one inductive fiber-power reduction step.
-/

import P.AdditionalResults.M.ModPReductionAndFiberPowerSteps
import P.AdditionalResults.R.ReductionFiltrationAndTensorSpans
import P.AdditionalResults.C.ControlledElementsAndSpans

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TranscendenceDescentArguments
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
theorem fiber_power_reduction_step_proof : UniformBounds2.FiberPowerReductionBundleStep := by
  intro hLeftSupp conductor_bounds_of_weight_zero_quotient fin control_assignment_properties_proof convex_frame_parametrization_proof hConstruction bounded_family_equation_replacement hSchemeBound hBoundLtOne Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ hBaseInput tb hFinFamily hInterp sys W hW
  have := charZero_of_algebra Qbar Ω
  obtain ⟨m₀, m0, n, s, s0, hs, hSSpec⟩ := form_homogeneous_quotient control_assignment_properties_proof hFinFamily sys.hundred_le_lam
  obtain ⟨M, a, c, x, θ, yx, top, hAdjoinEq, a0, c0, hx, ld⟩ := hConstruction Ω R τ κ t y D μ hBaseInput tb hFinFamily hInterp sys W hW m₀ m0 n s s0 (fun i => (hs i).2) hSSpec
  obtain ⟨hBound, wK⟩ := inversePowerScale control_assignment_properties_proof hFinFamily conductor_bounds_of_weight_zero_quotient m0 hs hx yx
  replace hBound := hBound a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld hBound m1
  obtain ⟨finCount, x', hx'⟩ := sys.fin
  obtain ⟨V, hFormula, hV⟩ := exists_fg_submodule_of_control control_assignment_properties_proof hFinFamily fin hx' m
  have hFG := hBaseInput.trans hFinFamily.fg
  obtain ⟨D₀, f₀, -⟩ := (hLeftSupp Qbar Ω hBaseInput τ t tb).1
  obtain ⟨D', f', -⟩ := (hLeftSupp Qbar R hFG _ _ (isTranscendenceBasis_sum_elim tb hFinFamily.tb)).1
  obtain ⟨c', d, d0, hc⟩ := convex_frame_parametrization_proof Ω R M x θ hAdjoinEq (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.base_proof f' c).1 a).symm⟩) hFormula
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, hKLast⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) hKLast
  have hPos : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have hKSpec6 : ∀ i ≤ ρ, ∀ g ∈ K i, AdaptedHeightBound D μ.one2 (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ UniformLevelControl D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (hPos i) g (hK i h p)
  generalize m₀ * c * q = N at ld hPos hKSpec6
  have hKFG : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((span_range_fg x).pow _)).of_le (hK i h)
  have hReplace := bounded_family_equation_replacement Ω R τ κ t y D μ hBaseInput tb hFinFamily hInterp sys W hW m m1 N ρ V K hFormula hV fun i h => ⟨hKFG i h, fun g p => (hKSpec6 i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, AdaptedHeightBound D μ.one2 w (fun _ => 1) g ∧ UniformLevelControl D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), toFamily2 Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, ForAllIndependentEmbeddings Qbar Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, IsControlledGrowthFunction Qbar μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.exists_bounded_family3 w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (span_range_fg s)).mul ((span_range_fg x).pow _)) hBound
  choose rankSeq gens6 hNormProd3 profileSeq hRankEq2 hK' using fun i : Fin (ρ + 1) => init _ (hPos i) _ (hKFG i i.is_le) (hKSpec6 i i.is_le)
  have hRangeMem : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * toFamily2 Ω s * toFamily2 Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ toFamily2 Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ toFamily2 Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * toFamily2 Ω s * toFamily2 Ω x ^ a = E at ld s₀ hBound hRangeMem
  have hELeV : E ≤ V := fun g p => (hV g).2 (hBound g p).1
  have hENeBot : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (hRangeMem _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a hAdjoinEq))
  have hAdjoinTop : RatiosGenerate Ω (E : Set R) := top_unique (hSSpec.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, hRangeMem g p, _, hRangeMem g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a hAdjoinEq)).symm⟩))
  have ev := hSchemeBound Ω R τ κ t y D μ hBaseInput tb hFinFamily hInterp sys W hW m m1 N ρ E V K D' f' hFormula ρV hELeV ch hReplace ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (gens6 i))).fin_param
  have := hBaseInput.hFlatRep
  have := hFG.hFlatRep
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, AuxiliaryBounds W t y m N ρ E V K p G) → AuxiliaryBounds W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, AuxiliaryBounds W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨hELeV a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨hELeV a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG slotDegree using key
  have ex : ∀ᶠ p in primesAtTop, p % m = 1 → AuxiliaryBounds W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (DerivationHeights.ModPReduction.reductionAxioms_holds W hW Ω R).1, (DerivationHeights.ModPReduction.reductionAxioms_holds W hW Qbar R).1, (DerivationHeights.ModPReduction.residue_degree_trace_compat W hW R R).2 _ _ D' f'.survives, DerivationHeights.ModPReduction.GradedModuleValuations.eventually_prime2,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : primesAtTop ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp size2 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := DerivationHeights.Frame2.exists_cartier_operator p (upperThreshold (W Qbar p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (size2.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact slotDegree p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, hFormula, hENeBot, hELeV, hAdjoinTop, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι hIota => ?_⟩
  have hBoundApplied := hBoundLtOne Ω R τ κ t y D μ hBaseInput tb hFinFamily hInterp sys W hW I L ι hIota V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, IsControlledGrowthFunction Qbar μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule Qbar L, U.FG ∧ span Ω U = ∏ i, (toFamily2 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, IsControlledGrowthFunction Qbar μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (span_range_prod_eq_prod_map ι g), fun f q => weightBound_of_mem_span control_assignment_properties_proof (forall_mem_range.2 fun J => mono34 (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι hIota)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule Qbar L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, IsControlledGrowthFunction Qbar μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, hTransBound, hSpan37⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (gens6 i)) _).trans subset_union_right) (q L ι hIota)
      exact ⟨U, fun _ => ⟨hKFG i h, u1, by rw [hTransBound, hRankEq2], c, hSpan37⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 hClosed16 using this
  have it : ∀ a, ∃ M : Submodule Qbar L, M.FG ∧ (∀ g ∈ M, IsControlledGrowthFunction Qbar μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      consistentBlockSum W t y m N fun p _ C J => ∀ F n, SubmoduleSequence W y ρ E V K p C J F n → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨mono34 (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono hELeV) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(hBoundApplied M₀ hFormula a1).1 E hELeV a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, hTransBound, hSpan37⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (hBoundApplied M hFormula u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) hReplace hClosed16 hTransBound
      refine ⟨M', v1, fun g q => ⟨mono34 (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [hSpan37, v3] with p h h' _ C j J c1 c2 finiteness_branch_of_auxiliary_results F n q
      exact h' C j J c1 c2 finiteness_branch_of_auxiliary_results _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 finiteness_branch_of_auxiliary_results F n q)
  obtain ⟨M, u1, hTransBound, hSpan37⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨mono34 (hTransBound g q).1 (by omega) subset_rfl, (hTransBound g q).2⟩, ?_⟩
  filter_upwards [hSpan37, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, finiteness_branch_of_auxiliary_results, q, hSpec⟩ := h' pm
  rw [hSpec, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 finiteness_branch_of_auxiliary_results F n q
end UniformBounds2.TranscendenceDescentArguments
