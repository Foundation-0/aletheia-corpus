/- Reading edition
Defines a definability-style statement asserting that uniform level bounds are expressible
within a fixed formula complexity, and derives it from the conductor, cell, orbit, index
and transition bound inputs.
-/

import P.PureShimura.E.ExponentialArithmeticLevelBounds
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.LevelBoundAlgebraic
open Matrix NumberField Finset
open W (reindexRat AdmissibleExtension)
open GeometricPointStabilizers (absoluteConstsBounded)
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s}
set_option maxHeartbeats 800000 in
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def extractPredicate {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
def definableLevelBoundStatement [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] (S : Scheme2) : Prop := ∀ D D' : Datum2, SubdataAndModularForms.hasBoundedRepresentationData D → PureShimuraBounds2.T.ExponentVector ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.affineLineGrading 8) PureShimuraBounds2.T.Condition fun c₁ : ℕ =>
  ∀ level9 r z, extractPredicate (fun h : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2 c₁) level9 r z → PureShimuraBounds2.T.ExponentVector ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.affineLineGrading 8) PureShimuraBounds2.T.Condition fun n : ℕ =>
    ∀ j : ℕ, PureShimuraBounds2.T.ExponentVector ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.affineLineGrading 8) PureShimuraBounds2.T.Condition
      (rowSchedule fun h : rowSchedule (fun h : GeometricPointStabilizers.uniformLevelBound ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D D' h.2) n => h j)
theorem definable_level_bound_of_inputs [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] [hzPrimeBound] : ∀ S, T.boundedAbelianFrameLift → T.conductorBoundStatement → T.liftedCellExistsStatement → cellCountingStatement → T.cellOrbitBoundStatement → AdmissibleFamilyFromBasis → T.BoundedIndexPreimageSubgroup → T.ModularImageFiniteIndex → T.ModelTransitionBounds → T.divisorCountBounds → definableLevelBoundStatement S := by
  intro S boundedAbelianFrameLift_of_parts hScaleSpec8 liftedCellExists_of_inputs hAuxHyp cell_orbit_bound_of_fixed_point set idempotent_bound_holds modularImageFiniteIndex_of_inputs exists_bounded_algebraic_lift divisor_bound_holds D D' cr
  have hWD : W.isIrreducibleDatum D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.chartData2.1
  obtain ⟨a₁, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts D D' hWD
  obtain ⟨a₂, hScaleSpec8⟩ := hScaleSpec8 D D'
  obtain ⟨a₃, idempotent_bound_holds⟩ := idempotent_bound_holds D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  have hMonoC := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hc.le
  obtain ⟨n, hnSpec, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts c (by omega) (20 * c ^ 6)
  obtain ⟨cBound, hScaleSpec8⟩ := hScaleSpec8 c (by omega)
  obtain ⟨C₃, idempotent_bound_holds⟩ := idempotent_bound_holds c (by omega)
  obtain ⟨c₁, b₁, liftedCellExists_of_inputs⟩ := liftedCellExists_of_inputs D D' c n
  obtain ⟨b₂, modularImageFiniteIndex_of_inputs⟩ := modularImageFiniteIndex_of_inputs C₃ c c₁
  obtain ⟨b₃, exists_bounded_algebraic_lift⟩ := exists_bounded_algebraic_lift c c₁
  obtain ⟨C', liftedCellExists_of_inputs⟩ := liftedCellExists_of_inputs (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, modularImageFiniteIndex_of_inputs⟩ := modularImageFiniteIndex_of_inputs (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, exists_bounded_algebraic_lift⟩ := exists_bounded_algebraic_lift (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨constAux, cell_orbit_bound_of_fixed_point⟩ := cell_orbit_bound_of_fixed_point c₁
  have hBudgetC : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition c) (Nat.mul (Nat.pow 1000 1) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetN : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition n) (Nat.mul (Nat.pow 1000 2) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetN1 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition hnSpec) (Nat.mul (Nat.pow 1000 3) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetS : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition cBound) (Nat.mul (Nat.pow 1000 4) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetC3 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition C₃) (Nat.mul (Nat.pow 1000 5) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetC1 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition c₁) (Nat.mul (Nat.pow 1000 6) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetB1 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition b₁) (Nat.mul (Nat.pow 1000 7) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetB2 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition b₂) (Nat.mul (Nat.pow 1000 8) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetB3 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition b₃) (Nat.mul (Nat.pow 1000 9) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetCPrime : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition C') (Nat.mul (Nat.pow 1000 10) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetK1 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition k₁) (Nat.mul (Nat.pow 1000 11) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetK2 : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition k₂) (Nat.mul (Nat.pow 1000 12) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetAux : PureShimuraBounds2.T.FieldInequalityAt ((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')) (PureShimuraBounds2.T.Condition constAux) (Nat.mul (Nat.pow 1000 13) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  refine ⟨c₁, fun level9 r z hSpec2 => ?_⟩
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  have hMono := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hk.le
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * level9 + 1 + 1) * constAux := ⟨_, rfl⟩
  have hMonoE3 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₃.le
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  have hMonoE4 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₄.le
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (hnSpec + (C' + e₄)) * cBound * 3 := ⟨_, rfl⟩
  have hMonoE5 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₅.le
  obtain ⟨cd, divisor_bound_holds⟩ := divisor_bound_holds e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((hnSpec + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  have hMonoE6 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₆.le
  have hBudgetK : PureShimuraBounds2.T.FieldInequalityAt ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.Condition k) (Nat.mul (Nat.pow 1000 15) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hTowerProp4 : PureShimuraBounds2.T.FieldInequalityAt ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.Condition e₃) (Nat.mul (Nat.pow 1000 16) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hTowerProp2 : PureShimuraBounds2.T.FieldInequalityAt ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.Condition e₄) (Nat.mul (Nat.pow 1000 17) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hTowerProp : PureShimuraBounds2.T.FieldInequalityAt ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.Condition e₅) (Nat.mul (Nat.pow 1000 18) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hBudgetCd : PureShimuraBounds2.T.FieldInequalityAt ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.Condition cd) (Nat.mul (Nat.pow 1000 19) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  have hTowerProp3 : PureShimuraBounds2.T.FieldInequalityAt ((((PureShimuraBounds2.T.Condition D).conj2 (PureShimuraBounds2.T.Condition D')).conj2 (PureShimuraBounds2.T.Condition level9)).conj2 (PureShimuraBounds2.T.Condition j)) (PureShimuraBounds2.T.Condition e₆) (Nat.mul (Nat.pow 1000 20) (PureShimuraBounds2.T.affineLineGrading 7)) := inferInstance
  refine ⟨e₆ + hnSpec + hnSpec * cBound + 3, fun y y' U U' t B β e e' ψ P gp ex hHypSpec hHypAux => ?_⟩
  obtain ⟨K, hKProp, hKCond, hKAux, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts P
  refine ⟨K, hKProp, by omega, fun p E x 𝔱 δ pp hP tor hCond => ?_⟩
  obtain ⟨witness, boundedAbelianFrameLift_of_parts⟩ := boundedAbelianFrameLift_of_parts y U t E x 𝔱 δ hP tor
  refine ⟨witness.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' tNext δ' N hSpec _ hCond2 hAux hClass ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := boundedAbelianFrameLift_of_parts y' U' B β e e' ψ p p' x' tNext δ' N gp ex hHypSpec hHypAux pp hSpec hCond2 hCond hAux hClass ir hN
  have hNPos : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have hPowDiv2 : 2 ≤ W := by omega
  rcases hScaleSpec8 _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((pow_le_pow_mul3 hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := liftedCellExists_of_inputs _ q s τ₀ hKCond
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have hTauNLeN : τ.N ≤ N := Nat.le_of_dvd hNPos (prod_pow_dvd _ _ fun l m => (τ.pl l m).2.2.1)
  have hDivisorsCardPos : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 hNPos.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hqAddWLeU : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ hDivisorsCardPos).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases hundred_le_lam : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ pow_le_pow_mul3 (h.trans (pow_le_pow_mul3 (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) hundred_le_lam)) _)) 3
    have h2 := (divisor_bound_holds (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_mul3 (add_le_pow_succ3 hPowDiv2 (hq₁.trans (pow_le_pow_mul3 (add_le_pow_succ3 hPowDiv2 hq
      (hPowDiv2.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (divisor_bound_holds N hNPos).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hNPos.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (abs_le_bound hPowDiv2 _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace hundred_le_lam := not_le.1 hundred_le_lam
  obtain ⟨lv, hLevelSpec, R, R', r1, r2, hShiftProp, hShiftCond, hShiftSpec, hShiftAux⟩ := hAuxHyp _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := modularImageFiniteIndex_of_inputs _ _ _ _ s τ q₁ κ
  obtain ⟨hKappaProp, hKappaCond⟩ := prod_pos_and_le κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have hMLeNCube : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.quarterMin.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (hundred_le_lam.le.trans hTauNLeN)) (Nat.pow_le_pow_left hTauNLeN 2))
  have quarterMin := κ.b.quarterMin.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := hSpec2 κ.D₁ (height_mul2 ℚ κ.b.ι) (q₁ + 3) 3 κ.b.quarterMin.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := quarterMin.1; ⟨a, a0, by omega, a2⟩,
    quarterMin.2.1, quarterMin.2.2.1, quarterMin.2.2.2.1, quarterMin.2.2.2.2.1.trans (by push_cast; omega), quarterMin.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have huLePowK : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have hLogLeUPow : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    log_le_pow_log_of_le_two_mul_pow (le_trans (by omega) (Nat.le_mul_of_pos_right _ hDivisorsCardPos)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.translateWitt R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.proj2.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, hLevelSpec a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (hLogLeUPow _ (hMLeNCube.trans ((Nat.pow_le_pow_right hNPos (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (hLogLeUPow _ (hShiftProp.trans (Nat.mul_le_mul_left 2 ((pow_le_pow_mul3 hMLeNCube _).trans (Nat.pow_le_pow_right hNPos (by omega)))))), g1 R r2 hShiftCond,
    κ.num.2.2.2.1, hMLeNCube.trans (Nat.pow_le_pow_right hNPos (by omega)), by omega, Nat.lt_succ_self _, covering_mono2
      (cell_orbit_bound_of_fixed_point _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.saturation5.1 _ (quarterMin.2.2.2.1 x s.mem_roots_map_of_eval_eq_zero.1.pt.1.1) κ.saturation5.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    exists_bounded_algebraic_lift _ _ _ _ s τ q₁ κ hKAux E _ _ R R' r1 hShiftSpec ((up (by omega) (by omega)).trans_lt hundred_le_lam) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' hRhoSpec h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.ratMatrixToReal_mul _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have hTwoLeU : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact pow_le_pow_mul3 (add_le_pow_succ3      hTwoLeU (pow_le_pow_mul3 (add_le_pow_succ3 hTwoLeU (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (abs_le_bound hTwoLeU 5)) level9)
      (le_trans (by omega) (pow_one u).ge)) constAux
  · rw [hShiftAux]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ hundred_le_lam.le).trans hKappaCond)) (pow_pos κ.b.quarterMin.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (succ_le_mul (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ hRhoSpec fun l m ϱ li => idempotent_bound_holds _ q s τ l m G ρ ρ' ϱ ⟨hRhoSpec, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩
end PureShimura2.PadicLevelBounds.LevelBoundAlgebraic
