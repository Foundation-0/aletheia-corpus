/- Reading edition
Combines local valuation estimates, logarithmic Jacobian hypotheses and matrix height
bounds to obtain uniform height bounds for transformed tensors of polynomial evaluations.
-/

import P.AdditionalResults.I.IteratedHomogeneousMapsAndValuations
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DerivationHeights.TensorHeightEstimates
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal InfiniteDepthScaling Matrix
noncomputable section
variable {σ : InfiniteDepthScaling} {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q]

theorem exists_derivations_and_coords_in_adjoin (Φ : StructuralData ℚ Ω) {a : Ω} (ha : ¬ IsAlgebraic ℚ a) {L ι : Type} [Field L] [CharZero L] [Algebra Ω L] [Finite ι]
    (z : ι → L) (alg : Algebra.IsAlgebraic (adjoin Ω (Set.range z)) L) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Derivation ℚ L L) (y : Fin (n + 1) → L), DualTranscendenceBasis ℚ D y ∧ ∀ i, y i ∈ adjoin Ω (Set.range z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range (algebraMap Ω L ∘ Φ.b) ∪ Set.range z := ⟨_, rfl⟩
  have s1 : ∀ a ∈ S, a ∈ (adjoin ℚ S).toSubfield := fun a h => subset_adjoin ℚ S h
  have s2 : ∀ c, c ∈ (adjoin ℚ S).toSubfield.comap (algebraMap Ω L) := fun c => mem_of_mem_adjoin4 (Ω := ℚ) (s := Set.range Φ.b) _
    (fun q => SubfieldClass.ratCast_mem _ q) (Set.forall_mem_range.2 fun i => s1 _ (hS.ge (Or.inl ⟨i, rfl⟩))) (Φ.top.ge mem_top)
  have le : (adjoin Ω (Set.range z)).toSubfield ≤ (adjoin ℚ S).toSubfield := fun c hc =>
    mem_of_mem_adjoin4 (Ω := Ω) (s := Set.range z) (adjoin ℚ S).toSubfield s2 (fun c h => s1 _ (hS.ge (Or.inr h))) hc
  obtain ⟨n, y, tb, hy⟩ := exists_finite_transcendence_basis3 (K := ℚ) (s := S) (((Set.finite_range _).union (Set.finite_range z)).subset hS.le)
    ⟨fun c => (alg.isAlgebraic c).ringHom_of_comp_eq (S := adjoin ℚ S)
      (Subfield.inclusion le) (RingHom.id L) (RingHom.injective _) rfl⟩
  cases n with
  | zero =>
    exact (ha ((isAlgebraic_algHom_iff (algebraMap Ω L).toRatAlgHom (algebraMap Ω L).injective).1
      ((tb.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic _))).elim
  | succ n =>
    choose D hD using fun a => exists_derivation_of_transcendenceBasis3 tb fun b => if a = b then 1 else 0
    refine ⟨n, D, y, ⟨tb, hD⟩, fun i => ?_⟩
    obtain ⟨j, h⟩ | h := hS.le (hy i)
    · rw [← h]; exact IntermediateField.algebraMap_mem _ (Φ.b j)
    · exact subset_adjoin _ _ h

abbrev wt (Φ : StructuralData ℚ Ω) {L : Type} [Field L] [Algebra Ω L] {l m : ℕ} (b : Fin l → Ω) (c w ν : ℕ) (z : Fin m → Fin (Φ.M + 1) → L)
    (O : ValuationSubring L) : O.ValueGroup :=
  max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, maxValuation2 O ((map_mem2 Φ.F)^[ν] (z i)) ^ w
theorem exists_unit_tuple_with_weight_bound (loc : LocalLogApproximationAndSeparation) (Φ : StructuralData ℚ Ω) {L τ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Ω L] [Fintype τ] {l m n : ℕ}
    (b : Fin l → Ω) (c w ν : ℕ) {z : Fin m → Fin (Φ.M + 1) → L} {D : Fin (n + 1) → Derivation ℚ L L} {y : Fin (n + 1) → L}
    (boundedPolyCount_bound : DualTranscendenceBasis ℚ D y) (E : IntermediateField Ω L) (hy : ∀ i, y i ∈ E) (hZMem12 : ∀ i j, z i j ∈ E) (hIdealLe10 : ∀ i, Φ.I ≤ defectIdeal Ω (z i))
    (z0 : ∀ i ν, (map_mem2 Φ.F)^[ν] (z i) ≠ 0) (g : τ → L) (hGMem21 : ∀ J, g J ∈ E) (hg : ∀ J, weightedSimplex D (g J) (Φ.δ ^ ν) (wt Φ b c w ν z)) :
    ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, logJacobianDet2 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) →
      ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ maxValuation2 O g ^ Φ.δ ^ ν ≤ O.valuation (logJacobianDet2 D u) ^ Φ.δ ^ ν *
        (wt Φ b c w ν z O * max 1 (maxValuation2 O (algebraMap Ω L ∘ Fin.append Φ.b b)) ^ Φ.δ ^ ν) := by
  obtain ⟨l₁, s, s0, hsBound, hs⟩ : RealizedByMaxValuation E (wt Φ b c w ν z) :=
    ((RealizedByMaxValuation.opt (a := algebraMap Ω L ∘ b) fun i => E.algebraMap_mem (b i)).pow (c * Φ.δ ^ ν)).mul
      (RealizedByMaxValuation.abelianProd (fun i => (RealizedByMaxValuation.of_dist_le2 (z0 i ν) (iterate_mem E Φ.F ν (hZMem12 i))).pow w) Finset.univ)
  obtain ⟨l₂, s', -, hsBoundPow, hs'⟩ := RealizedByMaxValuation.abelianProd (fun i => (RealizedByMaxValuation.of_dist_le2 (a := z i) (z0 i 0) (hZMem12 i)).pow w) Finset.univ
  obtain ⟨U, hU, hO⟩ := loc ℚ L n D y boundedPolyCount_bound (E.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q) (Φ.δ ^ ν) _ _ _ _
    (g ∘ (Fintype.equivFin τ).symm) s s' (algebraMap Ω L ∘ Fin.append Φ.b b) hy (fun i => hGMem21 ((Fintype.equivFin τ).symm i)) hsBound hsBoundPow
    (fun i => E.algebraMap_mem (Fin.append Φ.b b i)) (pow_pos (two_pos.trans_le Φ.two) ν) s0
    (fun i O u h => (hg ((Fintype.equivFin τ).symm i) O u h).trans_eq (congrArg _ (hs O).symm)) fun O h1 h2 => by
      have h3 : maxValuation2 O (algebraMap Ω L ∘ b) ≤ 1 :=
        Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (by simpa using h2 (Fin.natAdd _ i))
      simp only [hs, hs', wt]
      rw [max_eq_left h3, one_pow, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by
        rw [max_valuation_iterate_eq_pow Φ O (fun q => by simpa using h1 q) (fun i => by simpa using h2 (Fin.castAdd _ i)) ν _ (hIdealLe10 i),
          pow_right_comm]
  exact ⟨U, hU, fun O h => by simpa only [hs, max_valuation_comp_equiv] using hO O h⟩
theorem push (Φ : StructuralData ℚ Ω) {L Q τ : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] [Fintype τ] {l l' m : ℕ}
    (e : L →ₐ[Ω] Q) (b : Fin l → Ω) (b' : Fin l' → Ω) (c w ν A : ℕ) (z : Fin m → Fin (Φ.M + 1) → L) (η j : L) (v : τ → L)
    (O : ValuationSubring Q) {O' : ValuationSubring L} (hO : O' = O.comap e.toRingHom)
    (h : maxValuation2 O' (η • v) ^ A ≤ O'.valuation j ^ A * (wt Φ b c w ν z O' * max 1 (maxValuation2 O' (algebraMap Ω L ∘ b')) ^ A)) :
    (∀ u, O'.valuation u = 1 → O.valuation (e u) = 1) ∧ O.valuation (e η ^ A) * maxValuation2 O (e ∘ v) ^ A ≤ O.valuation (e j) ^ A *
      (wt Φ b c w ν (fun i => e ∘ z i) O * max 1 (maxValuation2 O (algebraMap Ω Q ∘ b')) ^ A) := by
  subst hO
  obtain ⟨φ, hPhiSpec, hPhiComp⟩ := exists_monotone_comap_value_group_map e.toRingHom O
  have hAlgComp : ∀ {ι : Type} (b : ι → Ω), e.toRingHom ∘ algebraMap Ω L ∘ b = algebraMap Ω Q ∘ b := fun b =>
    _root_.funext fun i => e.commutes _
  refine ⟨fun u hu => (hPhiComp u).symm.trans (by rw [hu, map_one]), ?_⟩
  replace h := hPhiSpec h
  rw [sup_valuation_smul] at h
  simp only [wt, map_pow, map_mul, map_prod, hPhiSpec.map_max, map_one, hPhiComp, map_max_valuation hPhiSpec hPhiComp, hAlgComp] at h
  rw [map_pow, ← mul_pow]
  simp only [wt, ← algHom_comp_iterate_eval]
  exact h
theorem mul_height_le_of_valuation_bound {B κ τ : Type} [Fintype B] [Fintype κ] [Fintype τ] {j : B → σ.Q} {u : B → κ → σ.Q} (fb : σ.HasUltraPlaceBound j u 0)
    (v : τ → σ.Q) {g : σ.Q} (hStepAux5 : g ≠ 0) (A : ℕ) {f c} (hb : SupportingContext.HeightAndValuationLemmas.ResidueBox σ f c) (key : ∀ O : ValuationSubring σ.Q, Over Qbar O →
      ∃ β, (∀ i, O.valuation (u β i) = 1) ∧ O.valuation g * maxValuation2 O v ^ A ≤ O.valuation (j β) ^ A * f O) : A * σ.indicatorWeight v ≤ c := by
  rcases eq_or_ne v 0 with rfl | v0
  · exact ((congrArg _ (σ.ultralimit_height_const 0)).trans (mul_zero _)).trans_le zero_le
  obtain ⟨_, _, v', v1, v2, -⟩ := σ.exists_pow_tuple_valuation_height v A
  obtain ⟨_, _, t, -, t1, t2⟩ := hb
  simp only [← v1, ← t1] at key
  have m1 := σ.height_add_mass_le_of_place_bounds t (v2 v0) fb A 0 1 hStepAux5 ∅ ∅ (fun O h => (key O h).imp fun _ h => by rw [pow_one]; exact h.2)
    (fun q _ => (key _ (σ.placeSubring_over q)).imp fun _ h => ⟨h.1, by rw [pow_one]; exact h.2⟩) fun _ h => h.elim
  have hKey := σ.mul_height_le_of_valuation_bound2 v v' v0 A 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, v1]
  simp only [σ.placeMass_empty, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 hKey
  exact hKey.trans (m1.trans t2)
theorem three_step_bound_combination {A m c w W : ℕ} {x β₁ β₂ H : ℝ≥0∞} (hAPos10 : 0 < A) (h1 : m ≤ A) (h2 : w ≤ W)
    (h : A * x ≤ (c * A : ℕ) * β₁ + m * (w * H) + A * β₂) : x ≤ c * β₁ + W * H + β₂ := by
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 hAPos10.ne') (natCast_ne_top _)).1 (h.trans ?_)
  rw [mul_add, mul_add, Nat.cast_mul, mul_comm (c : ℝ≥0∞) A, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 h1) (mul_le_mul' (Nat.cast_le.2 h2) le_rfl))) le_rfl
omit [CharZero Ω] in
theorem map_tensor_mulVec_and_mem_adjoin {L Q : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] (e : L →ₐ[Ω] Q) {M m r : ℕ} (P : Fin r → FinSuccPolynomial M Ω)
    (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (z : Fin m → Fin (M + 1) → L) (T : Subfield Q)
    (h1 : ∀ a, algebraMap Ω Q a ∈ T) (h2 : ∀ i j, e (z i j) ∈ T) :
    (C.map (algebraMap Ω Q) *ᵥ toTensor2 P fun i => e ∘ z i) = e ∘ (C.map (algebraMap Ω L) *ᵥ toTensor2 P z) ∧
      (∀ J, (C.map (algebraMap Ω L) *ᵥ toTensor2 P z) J ∈ adjoin Ω (Set.range z.uncurry)) ∧
      ∀ a ∈ adjoin Ω (Set.range z.uncurry), e a ∈ T := by
  refine ⟨_root_.funext fun J => ?_, fun J => sum_mem fun K _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => aeval_mem _ (z := z i) (fun j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) _), fun a h => mem_of_mem_adjoin4 (T.comap e.toRingHom)
      (fun c => by simpa using h1 c) (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j) h⟩
  simp only [Function.comp_apply, mulVec, dotProduct, toTensor2, map_sum, map_mul, map_prod, algHom_aeval4, Matrix.map_apply,
    AlgHom.commutes]
theorem exists_transcendental4 (Φ : StructuralData ℚ Ω) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.indicatorWeight (algebraMap Ω σ.Q ∘ y₀) ≠ 0) :
    ∃ a : Ω, ¬ IsAlgebraic ℚ a := not_forall.1 fun h => h₀ (height_eq_zero_of_rat_coords fun p =>
  (IntermediateField.mem_bot.1 (Φ.reg (y₀ p) (h _))).imp fun q e =>
    (congrArg (algebraMap Ω σ.Q) e).symm.trans (map_ratCast (algebraMap Ω σ.Q) q))

theorem exists_uniform_matrix_tensor_bound (degree5 : FiniteHeightLogJacobianCondition) (loc : LocalLogApproximationAndSeparation) (matrix_height_statement : HomogeneousReductionInterpolation) (Φ : StructuralData ℚ Ω) (T : Subfield σ.Q) (hT : ∀ a ∈ T, firstRadius a ∧ σ.indicatorWeight ![1, a] ≠ ⊤)
    (hPos22 : ∀ a, algebraMap Ω σ.Q a ∈ T) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.indicatorWeight (algebraMap Ω σ.Q ∘ y₀) ≠ 0)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) :
    ∃ (A : IncidenceData Φ.I) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
      C.det ≠ 0 ∧ ∀ x : Fin m → Fin (Φ.M + 1) → σ.Q, (∀ i j, x i j ∈ T) →
        (∀ i ν, (map_mem2 Φ.F)^[ν] (x i) ≠ 0 ∧ σ.indicatorWeight ((map_mem2 Φ.F)^[ν] (x i)) ≤ H) → AlgIndependent Φ.I Φ.κ x → σ.indicatorWeight (C *ᵥ toTensor2 (A.P a) x) ≤ C₀ := by
  obtain ⟨A, l, c, b, w, hA⟩ := matrix_height_statement Ω Φ
  obtain ⟨a₀, h₀⟩ := exists_transcendental4 Φ y₀ h₀
  have k : ∀ {l : ℕ} (b : Fin l → Ω), ∃ β ≠ ⊤, SupportingContext.HeightAndValuationLemmas.ResidueBox σ (fun O => max 1 (maxValuation2 O (algebraMap Ω σ.Q ∘ b))) β := fun b =>
    ⟨_, σ.ultraHeight_ne_top_of_coords (algebraMap Ω σ.Q ∘ b) fun j => (hT _ (hPos22 (b j))).2, height_bound_option_one _⟩
  obtain ⟨β₁, f1, hFirstBound⟩ := k b
  obtain ⟨β₂, f2, hSecondBound⟩ := k (Fin.append Φ.b b)
  refine ⟨A, c * β₁ + (∑ a, w a : ℕ) * H + β₂, add_ne_top.2 ⟨add_ne_top.2 ⟨mul_ne_top (natCast_ne_top _) f1,
    mul_ne_top (natCast_ne_top _) hH⟩, f2⟩, fun a m => ?_⟩
  obtain ⟨C, hC, hN⟩ := hA a m m
  clear hA
  refine ⟨C.map (algebraMap Ω σ.Q), by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero], fun x hx hg hi => ?_⟩
  have hHtBound : ∀ i, SupportingContext.HeightAndValuationLemmas.ResidueBox σ (maxValuation2 · ((map_mem2 Φ.F)^[m] (x i))) H := fun i =>
    ⟨_, inferInstance, _, (hg i m).1, fun _ => rfl, (hg i m).2⟩
  have hProdBound := ((hFirstBound.pow (c * Φ.δ ^ m)).mul (SupportingContext.HeightAndValuationLemmas.ResidueBox.abelianProd fun i => (hHtBound i).pow (w a))).mul (hSecondBound.pow (Φ.δ ^ m))
  obtain ⟨L, _, _, _, e, z', hz, alg⟩ := exists_algClosed_model (K := Ω) x.uncurry
  obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin (Φ.M + 1) → L, z' = z.uncurry := ⟨Function.curry z', rfl⟩
  obtain rfl : x = fun i => e ∘ z i := funext₂ fun i j => (hz (i, j)).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  obtain ⟨n, D, y, boundedPolyCount_bound, hy⟩ := exists_derivations_and_coords_in_adjoin Φ h₀ _ alg
  replace hi := of_algHom2 e hi
  obtain ⟨η, hEtaSpec, hEtaBound, hη⟩ := hN L n D y z boundedPolyCount_bound hi hy
  clear hN
  obtain ⟨ev, hEv, eT⟩ := map_tensor_mulVec_and_mem_adjoin e (A.P a) C z T hPos22 hx
  rw [ev]
  generalize C.map (algebraMap Ω L) *ᵥ toTensor2 (A.P a) z = v at hη hEv
  obtain ⟨U, hU, hO⟩ := exists_unit_tuple_with_weight_bound loc Φ b c (w a) m (z := z) boundedPolyCount_bound _ hy
    (fun i j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) (fun i => (hi.1 i).1)
    (fun i ν h => (hg i ν).1 ((algHom_comp_iterate_eval e Φ.F ν (z i)).symm.trans (by rw [h]; exact _root_.funext fun _ => map_zero e)))
    (η • v) (fun J => mul_mem hEtaSpec (hEv J)) hη
  have fb := degree5 σ T hT L e.toRingHom _ D y U boundedPolyCount_bound (fun i => eT _ (hy i)) fun u hu => ⟨(hU u hu).1, fun i => eT _ ((hU u hu).2 i)⟩
  refine three_step_bound_combination (pow_pos (two_pos.trans_le Φ.two) m) ((Fintype.card_fin m).trans_le (Nat.lt_pow_self Φ.two).le)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (mul_height_le_of_valuation_bound fb _ (pow_ne_zero (Φ.δ ^ m) ((map_ne_zero e).2 hEtaBound)) _ hProdBound fun O h => ?_)
  obtain ⟨u, u1, huSpec, huBound⟩ := hO (O.comap e.toRingHom) fun q =>
    ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact ratio_mem2 h q)
  obtain ⟨p1, p2⟩ := push Φ e b _ c (w a) m _ z η _ v O rfl huBound
  exact ⟨⟨u, u1⟩, fun i => p1 _ (huSpec i), p2⟩

section
variable {k Q ι : Type} [Field k] [Field Q] [Algebra k Q] {M : ℕ}
theorem exists_descent_model [IsAlgClosed Q] (E : IntermediateField k Q) {I : Ideal (FinSuccPolynomial M Q)} {F : Fin (M + 1) → FinSuccPolynomial M Q} (coefficientDescent_holds : sectionDefect E I F)
    (pr : I.IsPrime) (hom : Hom I) {δ t : ℕ} (mapFilt : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ I, bind₁ F P ∈ I)
    (G : Fin (M + 1) → Fin (M + 1) → FinSuccPolynomial M Q) (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧
      ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E) {J : Ideal (FinSuccPolynomial M E)}
    (hIndexJ : J = I.comap (MvPolynomial.map (algebraMap E Q))) : ∃ (F' : Fin (M + 1) → FinSuccPolynomial M E) (G' : Fin (M + 1) → Fin (M + 1) → FinSuccPolynomial M E),
      Hom J ∧ (∀ (L : Type) [Field L] [Algebra E L], (J.map (MvPolynomial.map (algebraMap E L))).IsPrime) ∧
      Algebra.trdeg E (FinSuccPolynomial M E ⧸ J) = Algebra.trdeg Q (FinSuccPolynomial M Q ⧸ I) ∧ (∀ j, (F' j).IsHomogeneous δ) ∧ (∀ P ∈ J, bind₁ F' P ∈ J) ∧
      map_mem2 (L := Q) F' = map_mem2 F ∧ (∀ i j, (G' i j).IsHomogeneous t) ∧ ∀ i, X i ^ (t + δ) - ∑ j, G' i j * F' j ∈ J := by
  choose F' hF using fun j => nonempty_lift_int (K := E) (F j) fun α => ⟨⟨_, coefficientDescent_holds.1 j α⟩, rfl⟩
  choose G' hG' using fun i j => nonempty_lift_int (K := E) (G i j) fun α => ⟨⟨_, ((hG i).2 j).2 α⟩, rfl⟩
  have hh : ∀ {P : FinSuccPolynomial M E} {P' m}, MvPolynomial.map (algebraMap E Q) P = P' → P'.IsHomogeneous m → P.IsHomogeneous m :=
    fun e h => IsHomogeneous.of_map (algebraMap E Q).injective (by rw [e]; exact h)
  have d2 : J.map (MvPolynomial.map (algebraMap E Q)) = I := by rw [hIndexJ]; exact coefficientDescent_holds.2
  have hMemJ : ∀ P, P ∈ J ↔ MvPolynomial.map (algebraMap E Q) P ∈ I := fun P => by rw [hIndexJ, Ideal.mem_comap]
  have p2 : (J.map (MvPolynomial.map (algebraMap E Q))).IsPrime := by rw [d2]; exact pr
  refine ⟨F', G', fun P hP m => ?_, fun L _ _ => interp J p2, (trdeg_quotient_eq_of_map_isPrime J p2).trans (by rw [d2]), fun j => hh (hF j) (mapFilt j),
    fun P hP => ?_, funext₂ fun x j => ?_, fun i j => hh (hG' i j) ((hG i).2 j).1, fun i => ?_⟩
  · have e : MvPolynomial.map (algebraMap E Q) (homogeneousComponent m P) =
        homogeneousComponent m (MvPolynomial.map (algebraMap E Q) P) := MvPolynomial.ext _ _ fun α => by
      simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp
    rw [hMemJ, e]; exact hom _ ((hMemJ P).1 hP) m
  · rw [hMemJ, map_bind₁, _root_.funext hF]; exact maps _ ((hMemJ P).1 hP)
  · change aeval x (F' j) = aeval x (F j)
    rw [← hF, aeval_map_algebraMap]
  · simpa only [hMemJ, map_sub, map_pow, map_X, map_sum, map_mul, hF, hG'] using (hG i).1
theorem exists_adjoin_lift [Algebra ℚ Q] (y : ι → Q) (T : Subfield Q) (h : ∀ i, y i ∈ T) : ∃ y' : ι → adjoin ℚ (Set.range y),
    algebraMap _ Q ∘ y' = y ∧ (∀ a, a ∈ Subfield.closure (Set.range y')) ∧ ∀ a : adjoin ℚ (Set.range y), algebraMap _ Q a ∈ T := by
  let y' : ι → adjoin ℚ (Set.range y) := fun p => ⟨y p, subset_adjoin _ _ ⟨p, rfl⟩⟩
  refine ⟨y', rfl, fun a => ?_, fun a => mem_of_mem_adjoin4 T (fun q => by simp) (Set.forall_mem_range.2 h) a.2⟩
  obtain ⟨a', h1, h2⟩ := mem_of_mem_adjoin4 (Ω := ℚ) (s := Set.range y) (a := a.1) ((Subfield.closure (Set.range y')).map (algebraMap _ Q))
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    (by rintro _ ⟨p, rfl⟩; exact ⟨y' p, Subfield.subset_closure ⟨p, rfl⟩, rfl⟩) a.2
  rwa [← show a' = a from Subtype.ext h2]
end
theorem quartic_symmetries (D : DenseDynamicalData σ) (hom : ∀ j, (D.F j).IsHomogeneous D.δ) {H : ℝ≥0∞}
    (hb : ∀ x : Fin (D.M + 1) → σ.Q, x ∈ D.P → σ.indicatorWeight x ≤ H) (ν : ℕ) {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) :
    (map_mem2 D.F)^[ν] x ≠ 0 ∧ σ.indicatorWeight ((map_mem2 D.F)^[ν] x) ≤ H := by
  obtain ⟨c, hc⟩ : ∃ c : σ.Q, c • (map_mem2 D.F)^[ν] x ∈ D.P := by
    induction ν with
    | zero => exact ⟨1, by rw [one_smul]; exact hx⟩
    | succ ν ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', h⟩ := D.diagonal_equalizer_stable _ hc
      rw [eval_smul2 hom, smul_smul, ← Function.iterate_succ_apply' (map_mem2 D.F)] at h
      exact ⟨_, h⟩
  exact ⟨right_ne_zero_of_smul hc.1, (σ.height_smul_of_ne_zero2 _ (left_ne_zero_of_smul hc.1)).ge.trans (hb _ hc)⟩

theorem uniform_tensor_bounds_of_local_inputs : special_conjugation_invariance := by
  intro ha2 hb degree5 loc matrix_height_statement σ D
  obtain ⟨T, hT⟩ := exists_subfield_algebraic_finite σ
  obtain ⟨H, hH, hb⟩ := hb σ D
  obtain ⟨-, hom, cert⟩ := ha2 σ D.toFrameReduction
  obtain ⟨t, G, hG⟩ := cert _ D.coefficientDescent_holds
  obtain ⟨F, G', d1, d2, d3, hWidth, hCost, ap, hDerivSix, hData⟩ := exists_descent_model D.E D.coefficientDescent_holds D.prime D.hom hom D.maps G hG (J := D.J) rfl
  have hMemT : ∀ x ∈ D.P, ∀ i, x i = 1 → ∀ j, x j ∈ T := fun x hx i hi j =>
    (hT _).2 ⟨hx.2.2.1 j, ne_top_of_le_ne_top hH ((pair_height_le_of_coord_eq_one hi j).trans (hb x hx))⟩
  obtain ⟨y, hyMem, y2, hyBound⟩ := exists_adjoin_lift D.y.uncurry T fun p => hMemT _ (D.mem p.1).1 0 (D.mem p.1).2 p.2
  obtain ⟨s, b, top, hS2⟩ := exists_generators_for_max_valuation (two_pos.trans_le D.two).ne' D.J F G' hWidth hDerivSix hData y y2
  obtain ⟨A, C₀, h0, h⟩ := exists_uniform_matrix_tensor_bound degree5 loc matrix_height_statement
    { s := s, M := D.M, κ := D.κ, δ := D.δ, b := b, top := top, reg := fun a => reg2 a ((hT _).1 (hyBound a)).1, two := D.two
      pos := D.pos, I := D.J, hom := d1, interp := d2, dim := d3.trans D.dim, F := F, mapFilt := hWidth, maps := hCost
      right_base_of_compatible_forms := fun L _ _ O x _ => hS2 L O x } T (fun a => (hT a).1) hyBound y (by rw [hyMem, D.one]; exact one_ne_zero) hH
  refine ⟨A, C₀, h0, fun a m => ?_⟩
  obtain ⟨C, h1, h2⟩ := h a m
  refine ⟨C, h1, fun x hx hi => h2 x (fun i => (hi.1 i).2.elim (hMemT _ (hx i))) (fun i ν => ?_) hi⟩
  dsimp only
  rw [ap]
  exact quartic_symmetries D.toDenseDynamicalData hom hb ν (hx i)

end
end DerivationHeights.TensorHeightEstimates
