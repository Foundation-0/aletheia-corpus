/- Reading edition
Develops algebraic-closure and transcendence-rank lemmas, reduction maps from valuation
rings that specialize generic points, and derives genericity and distance-preservation
statements from earlier effective hypotheses.
-/

import P.AdditionalResults.I.IterateCompositionDegreeAndCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra Qbar Ω] {E : IntermediateField ℚ Qbar}
def valClosure (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid Qbar Ω).closure s
theorem mem_closure_iff_is_algebraic_adjoin {s : Set Ω} {a : Ω} : a ∈ valClosure s ↔ IsAlgebraic (Algebra.adjoin Qbar s) a := by
  rw [valClosure, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem subset_closure2 (s : Set Ω) : s ⊆ valClosure s := Matroid.subset_closure _ _ (subset_univ _)
theorem closure_subset_closure_of_subset {s t : Set Ω} (h : s ⊆ valClosure t) : valClosure s ⊆ valClosure t := Matroid.closure_subset_closure_of_subset_closure h
theorem generated_closure_mono {s t : Set Ω} (h : s ⊆ t) : valClosure s ⊆ valClosure t := closure_subset_closure_of_subset (h.trans (subset_closure2 t))
theorem mem_closure_of_mem_adjoin5 {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin Qbar s) : a ∈ valClosure s :=
  mem_closure_iff_is_algebraic_adjoin.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin Qbar s)))
theorem rank_le_of_range_subset_closure {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ valClosure (range z')) : growthRate Qbar z ≤ growthRate Qbar z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem encard_range_le_card2 [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem rank_le_card2 [Fintype ι] (z : ι → Ω) : growthRate Qbar z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (encard_range_le_card2 z)
theorem algIndep_iff_card_le_rank {ξ : Fin N → Ω} : AlgIndependent ξ ↔ (N : ℕ∞) ≤ growthRate Qbar ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [growthRate, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := encard_range_le_card2 ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid Qbar Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem range_subset_closure_of_rank_le {ξ : Fin N → Ω} (h : AlgIndependent ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : growthRate Qbar z ≤ N) :
    range z ⊆ valClosure (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid Qbar Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (algIndep_iff_card_le_rank.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem algIndep_of_ideal_le {Ω' : Type} [Field Ω'] [Algebra Qbar Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : defectIdeal Qbar z' ≤ defectIdeal Qbar z) (e : κ → ι)
    (k : AlgIndependent (z ∘ e)) : AlgIndependent (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem aeval_mem_of_mem8 {F : IntermediateField Qbar Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι Qbar) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem iterate_mem_of_mem {F : IntermediateField Qbar Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, shiftedOrbit f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← aeval_affineComponent]; exact aeval_mem_of_mem8 ih _) (by rw [den, ← aeval_affineComponent]; exact aeval_mem_of_mem8 ih _)
theorem vanishingIdeal_le_of_specializes {z : ι → Ω} {a : ι → Qbar} (h : defectIdeal Qbar z ≤ defectIdeal Qbar a) {q : MvPolynomial ι Qbar} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem totalDegree_prod_le2 {J : Type} (s : Finset J) {q : J → MvPolynomial ι Qbar} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure Place2 (O : ValuationSubring Ω) (r : Ω → Qbar) : Prop where
  over3 : Over Qbar O
  red : IsResidueMap Qbar O r
theorem exists_valuation_specialization3 {z : ι → Ω} {a : ι → Qbar} (h : defectIdeal Qbar z ≤ defectIdeal Qbar a) : ∃ O r, Place2 O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι Qbar →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι Qbar →ₐ[Qbar] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* Qbar, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := BoundContext.exists_valuationSubring_extending_hom φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose over3 k1_2 using fun c => k (C c) _ (aeval_C z c)
  choose m k2 using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨over3, is_reduction_of_ring_hom over3 ρ
    (fun c => (k1_2 c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), k2, eval_X]
namespace Place2
variable {O : ValuationSubring Ω} {r : Ω → Qbar} (P : Place2 O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι Qbar) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.over3 h q
theorem topPath : r 0 = 0 := by simpa using P.red.const 0
theorem defectIdeal (h : ∀ i, z i ∈ O) : defectIdeal Qbar z ≤ defectIdeal Qbar (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.topPath])
theorem ideal_le_reduction_pair {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    BoundContext.defectIdeal Qbar (Sum.elim ξ η) ≤ BoundContext.defectIdeal Qbar (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.defectIdeal (by rintro (i | i); exacts [h i, k i])
theorem mem_of_diagonalEqualizer [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : BoundedPoleOrder Qbar z D a) : a ∈ O := by
  have := k O P.over3
  rwa [max_eq_left (show maxValuation2 O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem mem_of_mul_mem_of_residue_ne_zero {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end Place2
def GenericIntegralityTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type)
  [Field Ω] [Algebra Qbar Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z →
  range z ⊆ valClosure (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ Qbar, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, Place2 O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem genericIntegrality_of_integrality (h : IntegralityDegreeBound) : GenericIntegralityTransfer := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => mem_closure_iff_is_algebraic_adjoin.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have hValCond := fun i => P.mem_of_mul_mem_of_residue_ne_zero (aeval_mem P.over3 (y := z ∘ e) m ρ) k (P.mem_of_diagonalEqualizer (z := z ∘ e) m (h3 i))
    refine ⟨hValCond, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.mem_of_diagonalEqualizer (z := z ∘ e) m h4) _ (aeval_mem P.over3 hValCond q), ← P.ev hValCond, q0,
      mul_zero]⟩

abbrev PairRel (N : ℕ) := (Fin N → Qbar) → (Fin N → Qbar) → Prop
def vanishingPolys (P : PairRel N) (k : ℕ) : Set (BinaryPolynomial2 N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : PairRel N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem On2.mono_of_le3 (h : On2 (vanishingPolys P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : On2 (vanishingPolys P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem denseSpecializations.mono (h : denseSpecializations ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : denseSpecializations ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem denseSpecializations.on (h : denseSpecializations ξ η k P) : On2 (vanishingPolys P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem denseSpecializations.withinBounds_of_dense {f f' : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N} {j n : ℕ} (h : denseSpecializations ξ η k P) (m : ∀ a b, P a b → withinBounds f j n a ∧ withinBounds f' j n b) :
    withinBounds f j n ξ ∧ withinBounds f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨defined_iff_chainDen_ne_zero.2 ?_, defined_iff_chainDen_ne_zero.2 ?_⟩
  · simpa [aeval_rename] using vanishingIdeal_le_of_specializes i (q := rename Sum.inl (denominatorProduct5 f j n)) (by simpa [eval_rename] using defined_iff_chainDen_ne_zero.1 (m a b p).1)
  · simpa [aeval_rename] using vanishingIdeal_le_of_specializes i (q := rename Sum.inr (denominatorProduct5 f' j n)) (by simpa [eval_rename] using defined_iff_chainDen_ne_zero.1 (m a b p).2)
theorem denseSpecializations.push {Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N} (e : Φ'.d = Φ.d) (h : denseSpecializations ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (act2 Φ a) (act2 Φ' b)) :
    denseSpecializations (act2 Φ ξ) (act2 Φ' η) k P' := fun q d n => by
  choose p p1 p2 using exists_pair_pullback_poly e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, hMemF4, hWitness38⟩ := m a b h1
  exact ⟨_, _, hWitness38, fun Q hQ => (p2 Q _ a b m1 hMemF4).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 hMemF4).2 h3⟩
theorem dense_specializations_of_vanishing (g : GenericSpecializationBound2) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : PairRel N) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (vanishingPolys P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → On2 (vanishingPolys P (k + T ^ c)) (Sum.elim ξ η) →
      denseSpecializations ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, hRSpec⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (hRSpec _ (fun q hq => hq.2 a b (m a b p)) h)
def TranscendenceDegreeBound (S : Set (BinaryPolynomial2 N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), AlgIndependent ξ →
  On2 S (Sum.elim ξ η) → growthRate Qbar (Sum.elim ξ η) ≤ m
theorem TranscendenceDegreeBound.top {S : Set (BinaryPolynomial2 N)} {m : ℕ} (h : TranscendenceDegreeBound S m) (i : AlgIndependent ξ) (o : On2 S (Sum.elim ξ η)) (r : m ≤ growthRate Qbar (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (algIndep_of_ideal_le l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem distance_bound_for_family (h : ProximityReduction) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : AdelicMeasure E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N)
    (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → Qbar)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AlgIndependent ξ →
    (∀ j, ∃ B, IsRationalOver E R (ψ j) B ∧ aeval η B ≠ 0) →
    denseSpecializations ξ η (Φ.d ^ c) (fun a b => Condition Φ H a ∧ Condition Φ' H b ∧ ∀ j, μ.pairDistance (cc j) (ψ j) a b ≤ β₀) → ∃ q : BinaryPolynomial2 N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → Condition Φ H a → Condition Φ' H b →
          ∀ j, μ.pairDistance (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 hIterTwoPowAckLe hIterAckFive hIterAckSix a7 t g => by
    choose B t1 t2 using t
    choose q quotOfSize_one hDvd28 hUpper39 using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 hIterTwoPowAckLe hIterAckFive hIterAckSix a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, totalDegree_prod_le2 _ fun j _ => quotOfSize_one j, ?_, fun a b i n s s' j => hUpper39 j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hDvd28 j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def SeparatingCoefficients {p₀ D : ℕ} {θ : ℝ} (μ : AdelicMeasure E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → Qbar) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → Qbar) → Qbar) (a b : Fin N → Qbar) (y : J → Fin N → Qbar), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ logHeightOne (ψ j b) ≤ θ * P ∧ ∀ i, μ.pairDistance (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem exists_separating_coefficients (h : PigeonholeApproximation) (d : AdelicDistancePseudometric) {p₀ D : ℕ} {θ : ℝ} (μ : AdelicMeasure E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → Qbar, (∀ i x, c i x ∈ E) ∧ SeparatingCoefficients (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, hMemF4, hWitness38, hPointwiseEq⟩ := m j hj
    refine ⟨m1, hMemF4, hWitness38, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := hPointwiseEq i
    simp only [AdelicMeasure.pairDistance, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have hOneLePPow : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end SupplementaryConditions.K
