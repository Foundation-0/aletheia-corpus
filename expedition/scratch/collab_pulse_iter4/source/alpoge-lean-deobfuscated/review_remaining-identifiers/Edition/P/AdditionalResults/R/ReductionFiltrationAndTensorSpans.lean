/- Reading edition
Establishes dual-derivation and tensor-product span lemmas, defines stabilized iterative
submodule chains with integral residue lifts over reduced rings, and assembles the
resulting characteristic-p filtration implication.
-/

import P.AdditionalResults.C.CartierReductionChains
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.F.FrameMatrixMainAssembly

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
theorem FinitelyGeneratedExtension.hFlatRep {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  { charZero_of_algebra Qbar K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem TranscendenceBasisWithDualDerivations.survives {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : TranscendenceBasisWithDualDerivations z D) : Frame2 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.sector_and_auxiliary_inputs⟩
theorem dual_deriv_option_one_eq_one {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : TranscendenceBasisWithDualDerivations y D) :
    wronskian9 (D ·) (Option.elim · 1 y) = 1 := by
  rw [wronskian9, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem span_range_prod_eq_prod_map {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (toFamily2 Ω g).map (ι i).toLinearMap := by
  simp only [toFamily2, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def SubmoduleSequence [Corresponds (W Ω p) (W R p)] (C : upperThreshold (W R p) →+ upperThreshold (W R p)) (J : ℕ) (F : ℕ → Submodule (upperThreshold (W Ω p)) (upperThreshold (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = residueImageSpan _ _ E ∧ ∀ a, n a ≤ ρ ∧ residueImageSpan _ _ E ≤ F a ∧ F a ≤ residueImageSpan _ _ V ∧ IsRightInvertible p (residueImage2 _ ∘ y) C (F a ^ (J - n a) * residueImageSpan _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def AuxiliaryBounds (G : Set R) : Prop := ∃ (_ : Corresponds (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ SubmoduleSequence W y ρ E V K p C J F n ∧ G = exists_finite_orbit_representatives2 W V p (F ρ)
end
theorem reduction_filtration_assembly : ReductionSpanAssembly := by
  intro hLeftSupp _ pow model cert init fin hVanishing hTranslateAux hConnectedFamily pairing_eq_pure_add_cross hAssemble Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb hFinFamily interp gt W hW
  have := charZero_of_algebra Qbar Ω
  obtain ⟨M, x, θ, e, N, hPeriodModel⟩ := model Ω R hFinFamily.fg κ y D hFinFamily gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos hPeriodModel.pos (Nat.succ_pos _))
  have hCert := (cert Ω R hFinFamily.fg κ y D hFinFamily M x θ e N hPeriodModel).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ TaggedIndex D m (fun _ => 1) g := ⟨_, fun _ => mem_weightedDerivationSpace_iff⟩
  have hVFG : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R hFinFamily.fg κ y D hFinFamily Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (span_range_fg μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have hFG := hBaseInput.trans hFinFamily.fg
  obtain ⟨D₀, f₀, -⟩ := (hLeftSupp Qbar Ω hBaseInput τ t tb).1
  obtain ⟨D', f', -⟩ := (hLeftSupp Qbar R hFG _ _ (isTranscendenceBasis_sum_elim tb hFinFamily.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, hdSpec, d0, hLattice⟩ := hVanishing Ω R hFinFamily.fg κ y D hFinFamily M x θ e N hPeriodModel τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.base_proof f' c).1 a).symm⟩) hVFG (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have hKFG : ∀ i ≤ ρ, (K i).FG := fun i h => (subFamily_fg _ x θ _ _).of_le (hK i h)
  have hConnected := hConnectedFamily Ω R τ κ t y D hBaseInput tb hFinFamily interp gt W hW m m1 (e * l) ρ V K hVFG hV fun i h => ⟨hKFG i h, fun g p => wt i ▸ hCert _ _ (sd i h) g (hK i h p)⟩
  have ld := hTranslateAux Ω R τ κ t y D hBaseInput tb hFinFamily interp gt W hW M x θ e N l (K 0) hPeriodModel m hm d hdSpec d0 hLattice
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init Qbar Ω R τ κ t y D hBaseInput tb hFinFamily interp gt M x θ e N hPeriodModel (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose rankSeq gens6 hNormProd3 profileSeq hRankEq2 _ hK' using fun i : Fin (ρ + 1) =>
    init Qbar Ω R τ κ t y D hBaseInput tb hFinFamily interp gt M x θ e N hPeriodModel _ _ (sd i i.is_le) _ (hK i i.is_le)
  have hSubLeV : SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ hCert _ 1 (by omega) g p)
  have hScaledMem : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J hIndexJ using fun o : Option κ => hPeriodModel.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [SubFamily, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ HasUniformBound Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext hIndexJ)).trans (dual_deriv_option_one_eq_one hFinFamily)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ toFamily2 Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ hSubLeV hScaledMem
  have ev := pairing_eq_pure_add_cross Ω R τ κ t y D hBaseInput tb hFinFamily interp gt W hW m m1 (e * l) ρ E V K D' f' hVFG ρV hSubLeV ch hConnected ld
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (gens6 i))).fin_param
  have hThetaPowNe := pow_ne_zero (Fintype.card κ + 2) hPeriodModel.ne
  have x1 := hScaledMem 1 (hPeriodModel.mem (.inl rfl))
  have := hBaseInput.hFlatRep
  have := hFG.hFlatRep
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, AuxiliaryBounds W t y m (e * l) ρ E V K p G) → AuxiliaryBounds W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, AuxiliaryBounds W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨hSubLeV a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨hSubLeV a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG slotDegree using key
  have ex : ∀ᶠ p in primesAtTop, p % m = 1 → AuxiliaryBounds W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (DerivationHeights.ModPReduction.reductionAxioms_holds W hW Ω R).1, (DerivationHeights.ModPReduction.reductionAxioms_holds W hW Qbar R).1, (DerivationHeights.ModPReduction.residue_degree_trace_compat W hW R R).2 _ _ D' f'.survives, DerivationHeights.ModPReduction.GradedModuleValuations.eventually_prime2,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : primesAtTop ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp size2 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := DerivationHeights.Frame2.exists_cartier_operator p (upperThreshold (W Qbar p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (size2.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact slotDegree p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, hVFG, fun z => hThetaPowNe (by simpa [z] using x1), hSubLeV, top_unique (hPeriodModel.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, hScaledMem a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ hThetaPowNe]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι hIndex => ?_⟩
  have hAssembled := hAssemble Ω R τ κ t y D hBaseInput tb hFinFamily interp gt W hW I L ι hIndex V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, Good Qbar t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule Qbar L, U.FG ∧ span Ω U = ∏ i, (toFamily2 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, Good Qbar t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (span_range_prod_eq_prod_map ι g), fun f q => mem_growthSpace_iff.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => mem_growthSpace_iff.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι hIndex)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule Qbar L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, Good Qbar t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, hTransBound, hSpan37⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (gens6 i)) _).trans subset_union_right) (q L ι hIndex)
      exact ⟨U, fun _ => ⟨hKFG i h, u1, by rw [hTransBound, hRankEq2], c, wt i ▸ hSpan37⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 hClosed16 using this
  have it : ∀ a, ∃ M : Submodule Qbar L, M.FG ∧ (∀ g ∈ M, Good Qbar t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      consistentBlockSum W t y m (e * l) fun p _ C J => ∀ F n, SubmoduleSequence W y ρ E V K p C J F n → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono hSubLeV) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(hAssembled M₀ hVFG a1).1 E hSubLeV a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, hTransBound, hSpan37⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (hAssembled M hVFG u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) hConnected hClosed16 hTransBound
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [hSpan37, v3] with p h h' _ C j J c1 c2 finiteness_branch_of_auxiliary_results F n q
      exact h' C j J c1 c2 finiteness_branch_of_auxiliary_results _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 finiteness_branch_of_auxiliary_results F n q)
  obtain ⟨M, u1, hTransBound, hSpan37⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(hTransBound g q).1.mono (by omega) subset_rfl, (hTransBound g q).2⟩, ?_⟩
  filter_upwards [hSpan37, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, finiteness_branch_of_auxiliary_results, q, hSpec⟩ := h' pm
  change ReductionSpanGenerated W ι p (G p) M
  rw [hSpec, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 finiteness_branch_of_auxiliary_results F n q
end UniformBounds2
