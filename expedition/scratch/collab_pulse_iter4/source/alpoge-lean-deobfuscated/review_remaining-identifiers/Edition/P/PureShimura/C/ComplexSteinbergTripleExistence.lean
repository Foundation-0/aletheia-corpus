/- Reading edition
Constructs a Steinberg-type triple over ℂ from a full symmetric frame, characterizes the
property by annihilator conditions, and bounds its definability complexity effectively.
-/

import P.PureShimura.S.SteinbergTriplesFromRootData
import P.SpecialPoints.P.PadicRootsAndLinearAlgebraBounds
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.I.IteratedGrowthBoundInstances

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix PureShimura2.L PureShimura2.LT.A Polynomial IntermediateField PureShimuraBounds2.W
variable {D : Datum2}
theorem _root_.PureShimuraBounds2.W.exists_complex_torsion_values (h : hasBoundedFullSymmetricFrame D) : ∃ Z, hBetaLe5 D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, hRProp, r2⟩ := h
  have t := degree_blockSum_ge P
  have hASymm : ∀ i j, A i j = A j i := fun i j => congrFun₂ hRProp j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, hWitnessMem, p⟩ := P.isActiveSlot.1.pos
    refine absurd ((P.isActiveSlot.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, hASymm j i] at this
    have : A i j ≤ -2 := by have := P.isActiveSlot.1.neg i j d; have := n i j d; omega
    nlinarith [hWitnessMem i, hWitnessMem j]
  obtain ⟨θ, hTheta, -, hSelfAdj, pl, T, T1, hSizeBounds⟩ := sum_product_of_injective_placement cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Vec2 D.n ℂ →+ Vec2 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ generatedLieSubmodule D.L P.e P.f, ∀ y ∈ generatedLieSubmodule D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.stabilizer_proj_eq_of_cond_indep F (fun p => n (hSizeBounds _ m _ m' (p θ hTheta hSelfAdj)).symm) a b, galoisMap_bracket]
  have hMatrixRelation := isTranslationBound_of_root_pair t d a (hASymm j i ▸ a)
  generalize hDataZ : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at hMatrixRelation
  have mZ : ∀ p q, Z p q ∈ generatedLieSubmodule D.L P.e P.f ∧ Support2 E (Z p q) := hDataZ ▸ forall_entries_three_by_three_matrix (fun x => x ∈ generatedLieSubmodule D.L P.e P.f ∧ Support2 E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨e_mem_generated i, t.hMemSmul i⟩ ⟨bracket_mem_generated (e_mem_generated i) (e_mem_generated j), (t.hMemSmul i).monoElt (t.hMemSmul j)⟩ ⟨f_mem_generated i, t.hMem54 i⟩ ⟨e_mem_generated j, t.hMemSmul j⟩
    ⟨bracket_mem_generated (f_mem_generated j) (f_mem_generated i), (t.hMem54 j).monoElt (t.hMem54 i)⟩ ⟨f_mem_generated j, t.hMem54 j⟩
  suffices H : hBetaLe5 D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨hMatrixRelation.map Φ (P := (· ∈ generatedLieSubmodule D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨bracket_mem_generated a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst hDataZ; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [bracket_antisymm]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine generators_mem_of_invariant_submodule t P.isActiveSlot.1 hASymm (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, galoisMap_bracket]; exact id' _ m _
    · rw [← t.bracket_h_e_self, Submodule.mem_comap, ← one σ m _ (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) _ (e_mem_generated i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).eq_zero_of_zsmul_eq_zero cm
  · rw [(t.hMemSmul k).congr h]; exact (al σ m k).1
  · rw [(t.hMemSmul k).conj h, (t.hMemSmul k).swapLabel cm, t.isFormula_set_eq]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.PureShimuraBounds2.W.torsionValues_complex_iff {Z} : hBetaLe5 D (K := ℂ) Z ↔ IsTranslationBound (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : SquareMatrix D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := exists_matrix_kernel_eq2 W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end PureShimura2.SubdataAndModularForms.M
namespace PureShimuraBounds2.W
open PureShimura2 PureShimura2.SubdataAndModularForms.M K Polynomial IntermediateField
variable {D : Datum2} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem torsionValues_definable_bound (adjugateTracePairing : complexEquivalenceExtension) (b : ScaleAtLeast65536 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    coeffBound2 (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => hBetaLe5 D p.2 := by
  have := adjugateTracePairing.hcLe3 b
  have : levelPowerOperator (hcLe3 b) D.n 0 := ⟨l⟩
  have : ∀ i, smallCols ℂ (hcLe3 b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (smallCols.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [torsionValues_complex_iff, SubdataAndModularForms.M.IsTranslationBound, ad]
  exact predicate_bound_at_level (hcLe3 b) 40
theorem identity_bound_le_ackermann (R : ℕ) : factorialHeightBound ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [factorialHeightBound, resultantBound]
  exact N.ground_le_iterated_scale _
theorem exists_padic_torsion_values_of_frame (adjugateTracePairing : complexEquivalenceExtension) (wi : complexFiberWitnesses) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) (fl : boundedPrimitiveElementStatement) (li : algebraicHeightProperties) (b : ScaleAtLeast65536 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : SubdataAndModularForms.hasBoundedFullSymmetricFrame D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, hBetaLe5 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := exists_complex_torsion_values h
  have : levelPowerOperator (hcLe3 b) D.n 0 := ⟨l⟩
  have c : lexKey ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := le_affineLineGrading_of_le (hcLe3 b) _ 40
  have c0 : ∀ x, lexKey ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have hContainsSL : ScaleAtLeast65536 (A 40 R) := b.trans (P.le_ack_iterate2 _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ hContainsSL (c0 _) c _ (torsionValues_definable_bound adjugateTracePairing b l hc) () () Z h).1
  replace u := mem_roots_map_of_eval_eq_zero.1 _ _ _ (hContainsSL.trans (P.le_ack_iterate2 2 _)) (c0 _) (c.trans (P.le_ack_iterate2 2 _)) () Z nofun u
  have hContainsSLIter : ScaleAtLeast65536 (A 1 (A 2 (A 40 R))) := (hContainsSL.trans (P.le_ack_iterate2 _ _)).trans (P.le_ack_iterate2 _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u hContainsSLIter
  obtain ⟨-, -, ζ, ⟨Q, q0, hBoundedPredsDef, hExistsScalars, hEvalAdEqNeg⟩, i, e, -⟩ := fl R' (.range (FiniteCoords.e (K := ℂ) Z)) hContainsSLIter (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i hEvalAdEqNeg
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := copyIndex i ((natDegree_le_of_dvd d q0).trans hBoundedPredsDef) fun z m =>
    (li _ z ⟨Q, q0, hBoundedPredsDef, hExistsScalars, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.le_ack_iterate2 1 _).trans_lt r1
  refine ⟨r, r2.trans (identity_bound_le_ackermann _), ‹_›, (P.eq_zero_of_zsmul_eq_zero hContainsSLIter).trans r1.le, _, (hBetaLe5.torsionValues_of_algebraMap (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => norm_le_one_of_factorial_mul_integral ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end PureShimuraBounds2.W
