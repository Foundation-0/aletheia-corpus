/- Reading edition
Gives a variant of the bounded algebraic relation lemmas and matrix presentations, where
the graded family structure omits a regularity field. It then assembles the existence of
integral adjoint presentations.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.I.IteratedFormHeightsOverBaseField
import P.AdditionalResults.T.TensorPowerMatricesAndHomogeneousQuotients
import P.AdditionalResults.S.ShiftAutomorphismsAndCramerRelations

set_option autoImplicit false
namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P ValuationHeights3.P.Specialize
variable [HeightEliminationData]
open MvPolynomial IntermediateField BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
noncomputable section
namespace Specialize
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem bounded_relation_mono5 {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : HasBoundedAlgebraicRelation4 k g y a) (l : g ≤ g') : HasBoundedAlgebraicRelation4 k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem bounded_relation_of_injective_reindex {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : HasBoundedAlgebraicRelation4 k g y a) : HasBoundedAlgebraicRelation4 k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (exists_relation_of_injective_extension i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem bounded_relation_of_alg_of_size [CharZero L] {y : τ → L} {a : L} (h : AlgOfSize2 g y a) : HasBoundedAlgebraicRelation4 ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem bounded_relation_aeval_of_degree_le (al : AlgebraicDependenceBound4) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : ModPReduction ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : HasBoundedAlgebraicRelation4 ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := bracket2 d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : depth4 M κ δ} (R : ArithmeticDescentData D k j G U) [Algebra R.Ω L]
theorem fourPermutations {x : τ → Fin (M + 1) → L} (h : AlgIndependent R.I κ x) (i : τ) (n : ℕ) (H : FinSuccPolynomial M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.interp R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (FinSuccPolynomial M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : FinSuccPolynomial M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [Frame2.N.aeval_smul_of_isHomogeneous25 p, Frame2.N.aeval_mem_of_total_degree_le, z, map_zero, mul_zero]
  refine algebraic_relation_transfer R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem valuation_criterion_of_bound {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.polynomialFromCoefficients (R.β ∘ c))) ≤ maxValuation2 O x ^ e := (aeval_homogeneous_form (R.β ∘ c) x).symm ▸ valuation_homogeneous_eval_le O (fun _ => h _) x
omit [Algebra R.Ω L] in
def weightedColumnBlocks : DerivationHeights.S.StructuralData ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.interp, R.dim, fun i => C.polynomialFromCoefficients (R.β ∘ R.f i),
  fun _ => is_homogeneous_form _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => valuation_criterion_of_bound R O hO _ x) ?_
    rcases eq_or_ne (maxValuation2 O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine InfiniteDepthScaling.map_sup_valuation_le O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.polynomialFromCoefficients (R.β ∘ R.c i l) * C.polynomialFromCoefficients (R.β ∘ R.f l)) = 0 := hx (R.bounded_integral_coefficient_space i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (valuation_criterion_of_bound R O hO _ x) (InfiniteDepthScaling.valuation_le_sup_valuation O (map_mem2 (fun i => C.polynomialFromCoefficients (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (maxValuation2 O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, maxValuation2 O ((map_mem2 (weightedColumnBlocks R).F)^[ν] (x i)) ^ w) = (maxValuation2 · (intStep R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [valuation_fibre_interp_int, show map_mem2 (weightedColumnBlocks R).F = fun (x : Fin (M + 1) → L) l => hFixedPair ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => aeval_homogeneous_form _ x]
  rfl
omit [Algebra R.Ω L] in
def MatrixPresentation {r : ℕ} (P : Fin r → FinSuccPolynomial M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n IsUniformizingCoord (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), DualTranscendenceBasis ℚ IsUniformizingCoord y →
    AlgIndependent R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex IsUniformizingCoord (η * (C.map (algebraMap R.Ω L) *ᵥ toTensor2 P x) J) (δ ^ ν) (maxValuation2 · (intStep R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → FinSuccPolynomial M R.Ω}
theorem segre_closed_of_polynomial_maps {N N' : FinSuccPolynomial M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : MatrixPresentation R P w m ν) : MatrixPresentation R Q w m ν := by
  obtain ⟨C, hPderivC, f⟩ := f
  refine ⟨C * ofFunction m B, by rw [det_mul]; exact mul_ne_zero hPderivC (tensor_power_det_ne_zero d), fun L _ _ _ _ n₀ IsUniformizingCoord y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ IsUniformizingCoord y x c i u
  have originalWittFamily : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => TensorHeightEstimates.aeval_mem _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (fourPermutations R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (originalWittFamily s N) (originalWittFamily s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (fourPermutations R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := hScaledBound (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (weightedSimplex IsUniformizingCoord · _ _) this).mpr (f J)
theorem one2 (al : AlgebraicDependenceBound4) (hFlatRep : CommonDenominatorBound3) (l1 : M + δ ≤ k) (routing_lower_bound : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : MatrixPresentation R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → FinSuccPolynomial M R.Ω),
      AlgIndependent R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, hPderivC, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.periodPoints2 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (right_independent_of_basis_change R.top R.weightedColumnBlocks.1 (fun l => (bounded_relation_of_alg_of_size (R.weightedColumnBlocks.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, hYEq⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have hInduction : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, hYEq]
    cases ε a
    exacts [v _, u _]
  have originalWittFamily : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose IsUniformizingCoord hD using fun a => TensorHeightEstimates.exists_derivation_of_transcendenceBasis3 t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n IsUniformizingCoord y x ⟨t1, hD⟩ i (hInduction (· ∈ adjoin R.Ω (Set.range x.uncurry)) (originalWittFamily 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have hKappaLe : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => DynamicalHeightDescent.P.special_sets_and_minimal_closure
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (add_le_tower_succ (u 1 _ (by omega)) (u 1 _ (by omega)))
  have hCardSumLe : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := card_sum_le_tower card_fin_le_tower card_fin_le_tower
  have hCardProdLe : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := card_prod_le_tower (card_option_le_tower card_fin_le_tower) (u 1 _ (by simp; omega))
  have hTThreeBound : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := add_le_tower_succ (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (mul_le_tower_succ (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (add_le_tower_succ (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → ModPReduction ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (self_le_T 3 j).trans l
    refine ⟨t1.1, (add_le_tower_succ n1 hCardSumLe).trans l, fun b => bounded_relation_of_injective_reindex ε.symm ε.symm.injective hYEq ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := bounded_relation_of_alg_of_size (R.weightedColumnBlocks.2.2 b)
      obtain ⟨q, n', d', e'⟩ := ValuationHeights3.Specialize.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact bounded_relation_of_injective_reindex (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact bounded_relation_mono5 (bounded_relation_of_alg_of_size (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : ModPReduction ℚ (T 8 (T 3 j)) y (intStep R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (add_le_tower_succ n1 ((Fintype.card_fin _).trans_le hCardProdLe)).trans (self_le_T _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := hDist7 (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := bounded_relation_aeval_of_degree_le al (F _ le_rfl) (u 3 1 (by omega)) (d.trans hTThreeBound)
    rw [e] at this
    rw [Function.comp_apply, intStep, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := hFlatRep ℚ L n IsUniformizingCoord y ⟨t1, hD⟩ _ _ _ _ _ (F _ (self_le_T _ _)) F' (Set.range_subset_iff.2
    (hInduction (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [TensorHeightEstimates.max_valuation_comp_equiv] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ toTensor2 P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => TensorHeightEstimates.aeval_mem _ (originalWittFamily s) (P (T s))))
  choose p dp hEvalEq using fun u => k _ (mem_adjoin_rat_of_mem_adjoin R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have hTFortyThree : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (T_comp_le (k := 12) (T_comp_le (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => exists_homogenization12 R.β (x1 0) ((dp u).trans hTFortyThree)
  obtain ⟨C', hCPrime, e⟩ := modular_uniform_below_budget hPderivC fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, hCPrime, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← hEvalEq, mul_assoc, ← e]
  rfl
end Specialize
open Specialize

theorem uniform_integral_adjoints_bound (ne : HomogeneousReductionInterpolation) (al : AlgebraicDependenceBound4) (hFlatRep : CommonDenominatorBound3) : UniformIntegralAdjointsBound := fun M κ δ k j G U D R l1 routing_lower_bound => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : IncidenceData R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, MatrixPresentation R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (weightedColumnBlocks R) R.t (fun i l => C.polynomialFromCoefficients (R.β ∘ R.c i l)) fun i => ⟨R.bounded_integral_coefficient_space i, fun _ => is_homogeneous_form _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n IsUniformizingCoord y x c i u => ?_⟩⟩
    rw [← Specialize.wt]
    exact h.2 L n IsUniformizingCoord y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, hPderivC, p⟩ := one2 R al hFlatRep l1 routing_lower_bound (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, hQSpec, N, n, N', n', hN, hN', b⟩ := swap (fourPermutations R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 hPderivC
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (card_le_pow_of_isHomogeneous_linearIndependent_mk (hom a) (ind a))).trans (pow_le_tower_add_two2 (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (add_le_tower_succ le_rfl DynamicalHeightDescent.P.special_sets_and_minimal_closure)) card_fin_le_tower)
  have d : T 43 j + 1 ≤ T 50 j := le_T_of_le_T (add_le_tower_succ le_rfl DynamicalHeightDescent.P.special_sets_and_minimal_closure)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, le_T_of_le_T (add_le_tower_succ (add_le_tower_succ (le_T_of_le_T le_rfl) (c 0)) (le_T_of_le_T (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    hQSpec, fun a m ν => let ⟨_, d, e⟩ := b a; segre_closed_of_polynomial_maps R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := hQSpec l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end DynamicalHeightDescent.P
