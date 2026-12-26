/- Reading edition
Defines bounded frames with nonzero log Jacobian, shows they form a finite set of
controlled size, and proves their specialized values and Jacobians stay nonzero.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Arithmetic.P.PairHeightTransferPreliminaries
public import P.Arithmetic.S.SizeBoundsForCoordinatesAndJacobians

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.PairInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.EffectiveHeights

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

def frames (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Set (Fin P.n → P.K) :=
  {u | (∀ i, AlgOfSize2 g (P.x ∘ T) (u i)) ∧ P.logJacobian2 u ≠ 0}

private theorem n_le_succ_of_pair_bounded (hP : PairBounded2 g P T) : P.n ≤ g + 1 := by
  have hT : Function.Injective T := Function.Injective.of_comp hP.2.1.injective
  have h := Fintype.card_le_of_injective T hT
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem val_ne_zero_of_unit {F : Type} [Field F] (z : RationalPoint2 P.K F) {a : P.K} (ha : a ∈ z.A)
    (hai : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 : z.val (1 : P.K) = 1 := by
    rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z z.A.one_mem]
    exact map_one z.φ
  have hm := LiftedPairHeightBounds.val_mul_of_mem z ha hai
  rw [mul_inv_cancel₀ h, h1, h0, zero_mul] at hm
  exact one_ne_zero hm

theorem frames_finite_and_card_le (hG : Good G) (hC : BoundedAlgebraicElementCount G) (hP : PairBounded2 g P T) :
    (frames g P T).Finite ∧ (frames g P T).ncard ≤ G (g + 1) ^ (g + 1) := by
  classical
  have hn := n_le_succ_of_pair_bounded hP
  have hFinite : {f : P.K | AlgOfSize2 (g + 1) (P.x ∘ T) f}.Finite ∧
      {f : P.K | AlgOfSize2 (g + 1) (P.x ∘ T) f}.ncard ≤ G (g + 1) :=
    hC (GaussianChartsFromTransfer.coordinateParameterField P T hP.2.1) (g + 1)
      (by change Fintype.card (Fin P.n) ≤ g + 1; rw [Fintype.card_fin]; exact hn)
  obtain ⟨hfin, hcard⟩ := hFinite
  have hsub : frames g P T ⊆ (Fintype.piFinset fun _ : Fin P.n => hfin.toFinset : Set (Fin P.n → P.K)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact LiftedPairHeightBounds.alg_of_size_mono2 (Nat.le_succ g) (hu.1 i)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htc : hfin.toFinset.card ≤ G (g + 1) := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hpos : 0 < G (g + 1) := lt_of_lt_of_le (by omega) (LiftedPairHeightBounds.add_two_le_growth hG (g + 1))
  exact (Nat.pow_le_pow_left htc _).trans (Nat.pow_le_pow_right hpos hn)

theorem quot_of_size_of_alg (hS : Size2.BoxEstimates G) (hP : PairBounded2 g P T) {f : P.K}
    (hf : AlgOfSize2 g (P.x ∘ T) f) : QuotOfSize2 (G (g + 1)) P.x f := by
  have hn := n_le_succ_of_pair_bounded hP
  have hM := hP.1
  refine hS.2.2.2.2.1 (GaussianChartsFromTransfer.coordinateParameterField P T hP.2.1) (g + 1) (Fin (P.M + 1)) P.x f
    ⟨?_, ?_, fun l => LiftedPairHeightBounds.alg_of_size_mono2 (Nat.le_succ g) (hP.2.2.1 l)⟩
    (LiftedPairHeightBounds.alg_of_size_mono2 (Nat.le_succ g) hf) ?_
  · change Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    omega
  · change f ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.coordinatesGenerateField]
    exact IntermediateField.mem_top

theorem frame_values_ne_zero (hG : Good G) (hS : Size2.BoxEstimates G) (hP : PairBounded2 g P T) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
    {u : Fin P.n → P.K} (hu : u ∈ frames g P T) {F : Type} [Field F] (z : RationalPoint2 P.K F)
    (hz : ContainsAlgebraicElementsOfSize (G^[7] (g + 1)) (P.x ∘ T) z) : (∀ i, z.val (u i) ≠ 0) ∧ z.val (P.logJacobian2 u) ≠ 0 := by
  have hg : g ≤ G (g + 1) := by have := LiftedPairHeightBounds.add_two_le_growth hG (g + 1); omega
  have hu' : ∀ l, QuotOfSize2 (G (g + 1)) P.x (u l) := fun l => quot_of_size_of_alg hS hP (hu.1 l)
  have hKey := GaussianChartsFromTransfer.alg_of_size_coordinates_jacobians hG hS (LiftedPairHeightBounds.pair_bounded_mono hg hP) hD u hu'
  have huNeZero : ∀ l, u l ≠ 0 := by
    intro l hl
    apply hu.2
    refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
    simp [hl]
  refine ⟨fun l => val_ne_zero_of_unit z (hz _ (hKey.2.2.1 l).1) (hz _ (hKey.2.2.1 l).2) (huNeZero l), ?_⟩
  have hj := hKey.2.2.2.1 id id
  rw [Function.comp_id] at hj
  exact val_ne_zero_of_unit z (hz _ hj.1) (hz _ hj.2.1) hu.2

end ArithmeticCore.Complete2.PairInequalityTransfer
