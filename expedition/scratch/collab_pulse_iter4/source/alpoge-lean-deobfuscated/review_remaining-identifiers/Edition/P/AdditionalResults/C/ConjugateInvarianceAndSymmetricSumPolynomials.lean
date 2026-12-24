/- Reading edition
Shows that field automorphisms fixing a base field preserve approximate relations, proves
fixed elements lie in the adjoined field, and builds bounded-degree polynomials expressing
symmetric sums over conjugate point sets.
-/

import P.AdditionalResults.A.ApproximateRelationIterationEstimates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra Qbar Ω] {E : IntermediateField ℚ Qbar}
def FixesSubfield2 (E : IntermediateField ℚ Qbar) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap Qbar Ω c) = algebraMap Qbar Ω c
theorem GenericPair.isAut_unipotent_real {P : PairRel N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : FixesSubfield2 E g)
    (h : GenericPair P k ξ η) : GenericPair P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : Qbar →+* Qbar, ∀ c, algebraMap Qbar Ω (g₀ c) = g.symm (algebraMap Qbar Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
    haveI : IsScalarTower ℚ Qbar Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal Qbar, g'.restrictNormal_commutes Qbar⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι Qbar), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, AlgIndependent x → AlgIndependent (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap Qbar Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem mem_adjoin_of_fixed (fix : GaloisFixedDescent) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin Qbar (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, FixesSubfield2 E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin Qbar (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap Qbar (IntermediateField.adjoin Qbar (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap Qbar _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem aeval_valuation_bounded [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι Qbar} {D : ℕ} (h : p.totalDegree ≤ D) :
    BoundedPoleOrder Qbar z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (maxValuation2 O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem exists_rational_trace_expression (int : IntegralityDegreeBound) (fix : GaloisFixedDescent) (evalRight : FieldEnlargementBound) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (E : IntermediateField ℚ Qbar)
    (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (ξ basePoint23 : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    filtrationScore S T → TranscendenceDegreeBound S N → AlgIndependent ξ → basePoint23 ∈ C → C.card ≤ T → (∀ η ∈ C, AlgIndependent η ∧ On2 S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, FixesSubfield2 E g → g ∘ basePoint23 ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : hMulBound6 N, Corresponds E A ∧ Corresponds E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ basePoint23 C l h d hWitness i m cd hC st => ?_⟩
  obtain ⟨i0, hi0⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, FixesSubfield2 E g → g ∘ basePoint23 ∈ C → g (∑ η ∈ C, (basePoint23 l - η l)) = ∑ η ∈ C, (g (basePoint23 l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, FixesSubfield2 E g → g ∘ basePoint23 = basePoint23 → g (∑ η ∈ C, (basePoint23 l - η l)) = ∑ η ∈ C, (basePoint23 l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (basePoint23 l) = basePoint23 l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : hMulBound6 N, r.totalDegree ≤ T ^ c ∧ aeval basePoint23 r ≠ 0 ∧ BoundedPoleOrder Qbar basePoint23 (T ^ c) (aeval basePoint23 r * (basePoint23 l - η l)) := by
    intro η hη
    have o : On2 (fourFoldSystem S) (quadrupleCoords ξ basePoint23 ξ η) := on_fourfold_iff.2 ⟨hi0, hi0, (hC η hη).2⟩
    have j := algIndep_fourfold_slice i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, hValBound16, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (fourfold_degree_bound d) (top_fourfold hWitness j o)
      (fun s => mem_closure_iff_is_algebraic_adjoin.1 (range_subset_closure hWitness j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (hValBound16 (1, l) O hO) (hValBound16 (3, l) O hO)⟩
  choose! r r1 r2 hValBound16 using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin Qbar (range basePoint23)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (mem_closure_iff_is_algebraic_adjoin.1 (((hWitness.eq i (hC η hη).1 (hC η hη).2).trans
      (hWitness.eq i i0 hi0).symm).le (subset_closure2 _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (totalDegree_prod_le2 s fun η hη => r1 η (hs hη)).trans
    (mul_le_pow_of_le h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := exists_aeval_of_valuation_degree_bound i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (aeval_mem_of_mem8 (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (mem_adjoin_of_fixed fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval basePoint23), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (aeval_valuation_bounded basePoint23 (dp _ (C.erase_subset η)) O hO) (hValBound16 η hη O hO)
  obtain ⟨A', B', hScaledLe, hTagCapacity, hIndexCard, hCostLe, hSizeLe, hFirstBound⟩ := evalRight N E Ω basePoint23 _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => ne_zero_of_aeval_ne_zero (r2 η hη)) (a1.trans (add_le_pow_of_lt h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (pow_le_pow_of_le h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', hScaledLe, hTagCapacity, hIndexCard, hCostLe, hSizeLe, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, AlgIndependent x → defectIdeal Qbar x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := isAut_unipotent_real ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ hFirstBound
  rw [map_mul, show τ (∑ η ∈ C, (basePoint23 l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (aeval_comp_alg_hom τ.toAlgHom basePoint23 B')).trans (this.trans (aeval_comp_alg_hom τ.toAlgHom basePoint23 A').symm)
theorem Place2.sum2 {O : ValuationSubring Ω} {r : Ω → Qbar} (P : Place2 O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.topPath
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : GenericIntegralityTransfer) (hq : HeightAxioms2) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : AdelicMeasure E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → Qbar)
    (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (ξ basePoint23 : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : hMulBound6 N) (Dg : PairRel N) (H : ℝ), 2 ≤ T → filtrationScore S T → TranscendenceDegreeBound S N → AlgIndependent ξ → basePoint23 ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → SeparatingCoefficients (N := N) μ P cc → Corresponds E A → Corresponds E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → denseSpecializations ξ basePoint23 (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, AlgIndependent η ∧ On2 S (Sum.elim ξ η) ∧
      GenericallyHolds ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → projLogHeight b ≤ H ∧
        ∀ i, μ.pairDistance (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ basePoint23 C l A B Dg H h d hWitness i m c1 c2 hFiniteBranch slotLabels selectByKeyOrder hOpen hBlockBVal dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : hMulBound6 N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, Place2 O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → projLogHeight (r ∘ η) ≤ H ∧
        ∀ i, μ.pairDistance (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, quotOfSize_one, hDvd28, hUpper39⟩ := hC η hη
    obtain ⟨ρ, r1, r2, hValBound16⟩ := int T S Ω _ Sum.inl q h d (hWitness.top2 i o) (range_subset_closure_of_rank_le i (range_subset_range_sumElim_left ξ η) (hWitness Ω ξ η i o)) quotOfSize_one hDvd28
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨hTraceBounds, topGram⟩ := hValBound16 O r P a b
    rw [Sum.comp_elim] at topGram
    exact ⟨fun l => hTraceBounds (.inr l), hUpper39 _ _ (P.ideal_le_reduction_pair a fun l => hTraceBounds (.inr l)) topGram⟩
  choose! ρ r1 r2 hValBound16 using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (add_le_pow_of_lt h
    ((totalDegree_rename_le _ _).trans ((totalDegree_prod_le2 C r1).trans (mul_le_pow_of_le h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := exists_valuation_specialization3 j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ basePoint23 = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => hValBound16 η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have hEvalRatio : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (aeval_mem Q.over3 (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.sum2 C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, logHeightOne (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := selectByKeyOrder _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (eval_mem_of_coeffs hOpen (dg _ _ p).2) (eval_mem_of_coeffs hBlockBVal (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg logHeightOne (hEvalRatio _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans slotLabels, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.nonarchimedean2 x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ basePoint23) A / eval (r ∘ basePoint23) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hEvalRatio]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) hFiniteBranch]
theorem exists_bounded_quotient_pullback_iterate {f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N} {L W i t : ℕ} {U : ℝ} (s : HeightGrowthHyp f L W U) (hi : i ≤ L)
    (over3 : ∀ j < L, ∀ l, Corresponds E ((f j).F l)) {ψ} {B : hMulBound6 N} (h : IsRationalOver E (W ^ t) ψ B) {b : Fin N → Qbar} (o : withinBounds f 0 i b)
    (n : eval (shiftedOrbit f 0 b i) B ≠ 0) : ∃ B', IsRationalOver E (W ^ (t + 3 * i + 1)) (fun y => ψ (shiftedOrbit f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, hABound, hAGrowth⟩ := h
  obtain ⟨p, p1, p2, hTwoPowLeAck⟩ := exists_pullback_clearing_denominator (iterComp f 0 i) A a3
  obtain ⟨q, quotOfSize_one, hDvd28, hUpper39⟩ := exists_pullback_clearing_denominator (iterComp f 0 i) B hABound
  have v : ∀ j < i, ∀ l, Corresponds E ((f (0 + j)).F l) := fun j _ => over3 _ (by omega)
  have d : ∀ p : hMulBound6 N, p.totalDegree ≤ W ^ t * (iterComp f 0 i).d → (p * denominatorProduct5 f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (add_le_pow_of_lt s.two (k.trans (mul_le_pow_of_le s.two le_rfl (s.composite_degree_bounds (by omega)).2 le_rfl))
      (s.chainDen_totalDegree_le (by omega)) (by omega))
  refine ⟨q * denominatorProduct5 f 0 i, ⟨p * denominatorProduct5 f 0 i, (coeffSubring4 E _).mul_mem (p2 E a1 (composite_coeffs_mem v)) (chainDen_coeffs_mem v),
    (coeffSubring4 E _).mul_mem (hDvd28 E a2 (composite_coeffs_mem v)) (chainDen_coeffs_mem v), d p p1, d q quotOfSize_one, fun y k => ?_⟩,
    mul_ne_zero (ne_zero_of_aeval_ne_zero ((hUpper39 _ b o.iterComp.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.iterComp.1) (o.iterComp.2 ▸ n)))) (ne_zero_of_aeval_ne_zero (defined_iff_chainDen_ne_zero.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (defined_iff_chainDen_ne_zero.2 k.2).iterComp
  have e1 : eval y p = _ * eval _ A := hTwoPowLeAck _ y o.1
  have e2 : eval y q = _ * eval _ B := hUpper39 _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact hAGrowth _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end SupplementaryConditions.K
