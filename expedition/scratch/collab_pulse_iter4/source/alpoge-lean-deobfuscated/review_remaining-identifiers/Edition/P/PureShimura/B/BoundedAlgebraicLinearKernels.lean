/- Reading edition
Bounds the size of algebraic matrices describing kernels and projective solution lines of
linear systems with height-bounded algebraic entries, with explicit polynomial constants,
and assembles these into a slot parameter bound.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatements
import P.SpecialPoints.A.AckermannLevelHeightComparisons

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis
open Matrix MvPowerSeries LatticeModel LatticeModel.TriBits LatticeModel.AuxiliaryHypothesis
open W (IsBoundedAlgebraic)
open W.CramerKernelSpan (mono topPath one2 mul signOf abelianProd ratio_scalar_descends hSizeBound18 representativeOrZero)
open PureShimuraBounds2 (A ScaleAtLeast65536)
open PureShimuraBounds2.QuantitativeReduction (matrix_entry_bounds_of_series_coeff_bounds two_mul_A_le_A_succ A_monotone_level pow_le_two_pow_pow_seven pow_le_two_pow_cube tower_bounds_le_A_one ad_cube_zero_real_cast)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def linearSystemCardBound : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def optionCardBound : ℕ := Fintype.card (Option α) * (linearSystemCardBound ρ (Option α) β + Fintype.card (Option α))
theorem exists_bounded_kernel_matrix : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, HasBoundedDenominator2 B (M i j)) → (∀ i j, HasBoundedDenominator2 B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, IsBoundedAlgebraic (linearSystemCardBound ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [linearSystemCardBound]
  set r := Fintype.card ρ with hr
  intro B M M' hBOne h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', hDenomSpec, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := hSizeBound18 β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, hDenomSpec, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, IsBoundedAlgebraic (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v hWitness => by
    induction hWitness using Submodule.span_induction with
    | mem v hWitness => exact h v hWitness
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => topPath⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, hWitness, e⟩ := row i
    have := ratio_scalar_descends (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (hWitness.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have hrZeroCond : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hBOne hrZeroCond, mul_le_mul_of_nonneg_left hBOne (mul_nonneg hrZeroCond hrZeroCond)]
  · obtain ⟨v, hWitness, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, hWitness.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, hMapRangeEqBot, hPhiMulVecNeZero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine hMapRangeEqBot (sp S _ (fun v hWitness => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, hWitness, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact hPhiMulVecNeZero.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem coords_bounded_of_kernel_line : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, HasBoundedDenominator2 B (M i j)) → (∀ i j, HasBoundedDenominator2 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, HasBoundedDenominator2 (optionCardBound ρ α β * B) (x i) := by
  have h := exists_bounded_kernel_matrix ρ (Option α) β
  rw [optionCardBound]
  generalize linearSystemCardBound ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x hBOne a b c i
  obtain ⟨L, l1, routing_lower_bound⟩ := h B M M' hBOne a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := representativeOrZero (j := none) (hSizeBound18 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((routing_lower_bound _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine uniformGaloisWitnessDegree_mono ⟨_, v0, v2 none, (c v).1 ((routing_lower_bound v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have hrZeroCond : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hBOne (mul_nonneg hrZeroCond hrZeroCond)]
variable {ρ α β}
theorem kernelConstant_le_cube {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : linearSystemCardBound ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [linearSystemCardBound, Fintype.card_prod]
  nlinarith
end
theorem activeIndexCard_le (s : TaggedSlotIndex) {d R : ℕ} (b : ScaleAtLeast65536 R) (n : s.s.N ≤ R) (l : d ≤ R) :
    linearSystemCardBound (NegWeightIndex s d) (Fin s.s.N) (Fin d × extendedDegree d) ≤ A 1 R ∧ optionCardBound (NegWeightIndex s d ⊕ NegWeightIndex s d) (Fin s.s.N) (Fin d × extendedDegree d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, hR1Spec⟩ := tower_bounds_le_A_one b
  have c1 : Fintype.card (extendedDegree d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using pow_le_two_pow_cube b (by omega) (by omega))
  have n1 := (pow_le_two_pow_pow_seven b le_rfl (show 10 ≤ R ^ 3 by have := ad_cube_zero_real_cast b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans hR1Spec)
  clear hR1Spec
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (NegWeightIndex s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have hCardProdLe : Fintype.card (Fin d × extendedDegree d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have hCardOptionLe : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have hCardSum := kernelConstant_le_cube ((Fintype.card_sum (α := NegWeightIndex s d) (β := NegWeightIndex s d)).trans_le (by omega)) hCardOptionLe hCardProdLe
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((kernelConstant_le_cube c2 (by rw [Fintype.card_option] at hCardOptionLe; omega) hCardProdLe).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul hCardOptionLe (Nat.add_le_add hCardSum hCardOptionLe)).trans (by ring_nf; omega)).trans n1⟩
theorem slot_parameter_bound_holds : PureShimuraBounds2.QuantitativeReduction.SlotParameterBound := fun s R b hbProp hs => by
  have hc := fun d => matrix_entry_bounds_of_series_coeff_bounds s d R b hbProp
  have hK := fun d => exists_bounded_kernel_matrix (NegWeightIndex s d) (Fin s.s.N) (Fin d × extendedDegree d)
  have hK' := fun d => coords_bounded_of_kernel_line (NegWeightIndex s d ⊕ NegWeightIndex s d) (Fin s.s.N) (Fin d × extendedDegree d)
  refine ⟨A 3 R, A_monotone_level R (by omega), fun X Λ q W Z hTwoLeX hq hW fibreInterpInt h0 inj f hW' => ?_⟩
  have n1 := activeIndexCard_le s b hbProp.1 (d := negOneWeightCard s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans hbProp.1)
  have hTwoA1LeA3 : 2 * A 1 R ≤ A 3 R := (two_mul_A_le_A_succ 1 R).trans (A_monotone_level R (by omega))
  have hOneLeX : 1 ≤ X := by linarith
  have hScaledPowLe : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [scale2 hTwoLeX k (A 1 R), pow_le_pow_right₀ hOneLeX h]
  have t1 := fun a c => jet_condition_iff_of_conjugate (a := a) (c := c) hq hW (active_keys_bounded_top fibreInterpInt) f
  have t2 := fun b => compat_locus_iff_exists_jet_coeffs (b := b) rfl fibreInterpInt inj fun i => (h0 i).2
  obtain ⟨hWFirst, hWSecond⟩ := hc _ X W hTwoLeX hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, routing_lower_bound⟩ := hK _ _ _ _ (one_le_pow₀ hOneLeX) hWFirst hWSecond
    refine ⟨L, fun i j => bounded_alg_of_bounded_int (mono (l1 i j) (hScaledPowLe _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← routing_lower_bound, ← jet_condition_iff_mul_vec_eq, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (exists_truncated_jet_coeffs c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨hZFirst, hZSecond⟩ := hc _ X Z hTwoLeX hZ'
  have q0 : HasBoundedDenominator2 (X ^ A 1 R) 0 := bounded_alg_of_bounded_int topPath (by positivity)
  refine uniformGaloisWitnessDegree_mono (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ hOneLeX) ?_ ?_ (fun u => ?_) i) (hScaledPowLe _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [hWFirst _ _, q0, q0, hZFirst _ _]
  · rintro (r | r) a
    exacts [hWSecond _ _, hZSecond _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← jet_condition_iff_mul_vec_eq]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => exp_mulVec_coord_eq_zero rfl fibreInterpInt inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (exists_truncated_jet_coeffs c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis
