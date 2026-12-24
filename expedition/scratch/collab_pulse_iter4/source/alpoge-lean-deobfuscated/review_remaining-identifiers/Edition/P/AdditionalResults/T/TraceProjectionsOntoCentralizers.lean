/- Reading edition
Transfers trace projection bounds through direct sums and retracts and relates rational
centralizers to commuting with the real matrix attached to a Siegel point.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.R.RealSpanUniformizationLemmas
import P.AdditionalResults.E.ExplicitTracePairingExponentBounds
import P.AdditionalResults.T.TraceDualityAndCongruenceLifting

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.CentralizerTraceProjections
open Matrix
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2)
open GrowthBounds (ScaleAtLeast65536)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem intMatrixCast_one2 {κ : Type} [DecidableEq κ] : intMatrixCast4 ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem cast_matrix_zero {α β : Type} : intMatrixCast4 ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem cast_matrix_from_blocks {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : intMatrixCast4 ℝ (fromBlocks A B C D) = fromBlocks (intMatrixCast4 ℝ A) (intMatrixCast4 ℝ B) (intMatrixCast4 ℝ C) (intMatrixCast4 ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem from_blocks_sub {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem trace_from_blocks {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem mem_end_iff_commute {ι : Type} [Fintype ι] [DecidableEq ι] (L : LatticeRepresentationData Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ intMatrixCast4 ℝ x * L.j = L.j * intMatrixCast4 ℝ x := by
  show (intMatrixCast4 ℝ x * L.j = L.j * intMatrixCast4 ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), intMatrixCast4 ProfiniteIntegers x * L.ρ s = L.ρ s * intMatrixCast4 ProfiniteIntegers x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem proj_end_iff_trace_condition {ι : Type} [Fintype ι] [DecidableEq ι] (L : LatticeRepresentationData Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    intMatrixCast4 ℝ y * L.j = L.j * intMatrixCast4 ℝ y ∧ ∀ z, intMatrixCast4 ℝ z * L.j = L.j * intMatrixCast4 ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, mem_end_iff_commute]

theorem commute_of_commute_neg {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem commute_neg_of_commute {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem trace_projection_of_retract {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : intMatrixCast4 ℝ a * j = M * intMatrixCast4 ℝ a) (hb : intMatrixCast4 ℝ b * M = j * intMatrixCast4 ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, intMatrixCast4 ℝ y * M = M * intMatrixCast4 ℝ y ∧
      ∀ z, intMatrixCast4 ℝ z * M = M * intMatrixCast4 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, intMatrixCast4 ℝ y * j = j * intMatrixCast4 ℝ y ∧
      ∀ z, intMatrixCast4 ℝ z * j = j * intMatrixCast4 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [int_matrix_cast_mul]
    calc intMatrixCast4 ℝ b * intMatrixCast4 ℝ y * intMatrixCast4 ℝ a * j = intMatrixCast4 ℝ b * (intMatrixCast4 ℝ y * M) * intMatrixCast4 ℝ a := by
          rw [Matrix.mul_assoc _ (intMatrixCast4 ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = intMatrixCast4 ℝ b * M * intMatrixCast4 ℝ y * intMatrixCast4 ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (intMatrixCast4 ℝ b * intMatrixCast4 ℝ y * intMatrixCast4 ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : intMatrixCast4 ℝ (a * z * b) * M = M * intMatrixCast4 ℝ (a * z * b) := by
      simp only [int_matrix_cast_mul]
      calc intMatrixCast4 ℝ a * intMatrixCast4 ℝ z * intMatrixCast4 ℝ b * M = intMatrixCast4 ℝ a * (intMatrixCast4 ℝ z * j) * intMatrixCast4 ℝ b := by
            rw [Matrix.mul_assoc _ (intMatrixCast4 ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = intMatrixCast4 ℝ a * j * intMatrixCast4 ℝ z * intMatrixCast4 ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (intMatrixCast4 ℝ a * intMatrixCast4 ℝ z * intMatrixCast4 ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem trace_projection_double {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, intMatrixCast4 ℝ y * M = M * intMatrixCast4 ℝ y ∧
      ∀ z, intMatrixCast4 ℝ z * M = M * intMatrixCast4 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, intMatrixCast4 ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * intMatrixCast4 ℝ y ∧
      ∀ z, intMatrixCast4 ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * intMatrixCast4 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, topRight2, bottomLeft2, bottomRight, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f topRight2) (f bottomLeft2) (f bottomRight), ?_, fun z hz => ?_⟩
  · simp only [cast_matrix_from_blocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨topLeft, topRight, bottomLeft, bottomRight2, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [cast_matrix_from_blocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, from_blocks_sub, fromBlocks_multiply, trace_from_blocks, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem mem_centralizer_iff_commute {h : ℕ} (S : Set (MatrixFamily h ℚ)) (x : MatrixFamily h ℚ) :
    x ∈ ThetaMatrixArithmetic.commutatorPreimage S ((⊥ : Submodule ℚ (MatrixFamily h ℚ)) : Set (MatrixFamily h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [ThetaMatrixArithmetic.commutatorPreimage, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def centralizerSubmodule {h : ℕ} (S : Set (MatrixFamily h ℚ)) : Submodule ℚ (MatrixFamily h ℚ) where
  carrier := ThetaMatrixArithmetic.commutatorPreimage S ((⊥ : Submodule ℚ (MatrixFamily h ℚ)) : Set (MatrixFamily h ℚ))
  add_mem' {x x'} hx hx' := (mem_centralizer_iff_commute S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (mem_centralizer_iff_commute S x).1 hx y hy, (mem_centralizer_iff_commute S x').1 hx' y hy]
  zero_mem' := (mem_centralizer_iff_commute S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (mem_centralizer_iff_commute S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (mem_centralizer_iff_commute S x).1 hx y hy]

theorem lie_image_span_mono {h : ℕ} {a b : Siegel2.Lie h} (hle : a ≤ b) : Siegel2.project2 a ≤ Siegel2.project2 b := by
  unfold Siegel2.project2 Siegel2.realSpan2
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem mem_centralizer_iff_commute_real {h : ℕ} {τ : CoordinateFamily h} (hτ : τ ∈ siegelProof h) (x : MatrixFamily h ℚ) :
    x ∈ centralizerSubmodule (Siegel2.partner τ : Set (MatrixFamily h ℚ)) ↔ Siegel2.toR x * hcLe2 τ = hcLe2 τ * Siegel2.toR x := by
  obtain ⟨-, -, -, hSingleton, hmt⟩ := Siegel2.local_uniformization h
  obtain ⟨𝔷, hZSpec, hZSpec7⟩ := hSingleton {x}
  obtain ⟨hadm, hAdmSpec⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (mem_centralizer_iff_commute _ x).2 fun y hy => ?_⟩
  · have hle : Siegel2.partner τ ≤ 𝔷 := fun y hy => (hZSpec y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((mem_centralizer_iff_commute _ x).1 hx y hy).symm
    exact ((hZSpec7 (hcLe2 τ)).1 (lie_image_span_mono hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : hcLe2 τ ∈ Siegel2.project2 𝔷 := (hZSpec7 (hcLe2 τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((hZSpec y).1 (hAdmSpec 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem bounded_integer_matrix_span_mono {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : ThetaMatrixArithmetic.Small2 U A) (hAB : A ≤ B) : ThetaMatrixArithmetic.Small2 U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem to_real_of_rational_cast {h : ℕ} (z : MatrixFamily h ℤ) : Siegel2.toR (ThetaMatrixArithmetic.queryKey z) = intMatrixCast4 ℝ z := by
  ext i k; simp [Siegel2.toR, ThetaMatrixArithmetic.queryKey]

theorem to_real_of_integral_lift {h : ℕ} (z : MatrixFamily h ℤ) : Siegel2.toR (Siegel2.intToRat z) = intMatrixCast4 ℝ z := by
  ext i k; simp [Siegel2.toR, Siegel2.intToRat]

theorem rational_cast_smul_sub {h : ℕ} (N : ℕ) (x B : MatrixFamily h ℤ) :
    ThetaMatrixArithmetic.queryKey (N • x - B) = (N : ℚ) • ThetaMatrixArithmetic.queryKey x - ThetaMatrixArithmetic.queryKey B := by
  ext i k
  simp only [ThetaMatrixArithmetic.queryKey, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem cast_neg_symplectic_matrix {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem neg_symplectic_form_invariant {h : ℕ} {τ : CoordinateFamily h} (hτ : τ ∈ siegelProof h) :
    TorsionPoints2.IsPolarizationForm2 (fun _ => (1 : ProfiniteIntegers)) (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, hInvariant28, hpos, -⟩ := (Siegel2.complex_structure_properties h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -hcLe2 τ * -hcLe2 τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-hcLe2 τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (hcLe2 τ)ᵀ * Matrix.J (Fin h) ℝ = Siegel2.extendModuli τ := by
      rw [Siegel2.extendModuli]; exact eq_neg_of_add_eq_zero_left hInvariant28
    rw [cast_neg_symplectic_matrix, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [LatticeRepresentationData.ofComplexStructure]

theorem centralizer_condition_of_common_input {h : ℕ} {τ : CoordinateFamily h} (adj : IntegralAdjointsAndTraceNondegeneracy) (hτ : τ ∈ siegelProof h) :
    ThetaMatrixArithmetic.TraceNondegenerate (centralizerSubmodule (Siegel2.partner τ : Set (MatrixFamily h ℚ)) : Set (MatrixFamily h ℚ)) := by
  intro x hx hXProp
  obtain ⟨m, B, hm, hB⟩ := ThetaMatrixArithmetic.Z.exists_int_multiple_matrix x
  have hAdj := (adj Unit (SymplecticIndex h) (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (neg_symplectic_form_invariant hτ)).2
  have hxc := (mem_centralizer_iff_commute_real hτ x).1 hx
  have hActionEq : intMatrixCast4 ℝ B = (m : ℝ) • Siegel2.toR x := by
    rw [← to_real_of_rational_cast, hB]; ext i k; simp [Siegel2.toR]
  have hBMem : B ∈ Hom (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) ⊥ := by
    rw [mem_end_iff_commute]
    show intMatrixCast4 ℝ B * -hcLe2 τ = -hcLe2 τ * intMatrixCast4 ℝ B
    rw [hActionEq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have hTraceZero : ∀ z ∈ Hom (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) (LatticeRepresentationData.ofComplexStructure (-hcLe2 τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [mem_end_iff_commute] at hz
    have hz' : ThetaMatrixArithmetic.queryKey z ∈ centralizerSubmodule (Siegel2.partner τ : Set (MatrixFamily h ℚ)) :=
      (mem_centralizer_iff_commute_real hτ _).2 (by rw [to_real_of_rational_cast]; exact commute_of_commute_neg hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← ThetaMatrixArithmetic.Z.trace_mul_int_cast, hB, Matrix.smul_mul, Matrix.trace_smul, hXProp _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := hAdj B hBMem hTraceZero
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [ThetaMatrixArithmetic.queryKey]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem factor_condition_under_action {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : CoordinateFamily h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ siegelProof h) (hf : IsComplexStructureRetract j τ) (γ : Siegel2.SubFamily h) : IsComplexStructureRetract j (Siegel2.act2 γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, hInvariant28, -, hα⟩ := Siegel2.gram_bounds h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : intMatrixCast4 ℝ (γ⁻¹).1 * intMatrixCast4 ℝ γ.1 = 1 := by rw [← int_matrix_cast_mul, h1, intMatrixCast_one2]
  have hInvCancel : ∀ {μ : Type} (Y : Matrix (SymplecticIndex h) μ ℝ), intMatrixCast4 ℝ (γ⁻¹).1 * (intMatrixCast4 ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : hcLe2 (Siegel2.act2 γ.1 τ) = intMatrixCast4 ℝ γ.1 * hcLe2 τ * intMatrixCast4 ℝ (γ⁻¹).1 := by
    have := ((hα _ (hInvariant28 γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, to_real_of_integral_lift, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hInvCancel]
  · calc intMatrixCast4 ℝ (b * (γ⁻¹).1) * -hcLe2 (Siegel2.act2 γ.1 τ) = -(intMatrixCast4 ℝ b * (hcLe2 τ * intMatrixCast4 ℝ (γ⁻¹).1)) := by
          rw [int_matrix_cast_mul, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, hInvCancel]
      _ = intMatrixCast4 ℝ b * -hcLe2 τ * intMatrixCast4 ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * intMatrixCast4 ℝ (b * (γ⁻¹).1) := by rw [hb, int_matrix_cast_mul, Matrix.mul_assoc]

theorem exists_bounded_trace_projection2 {h R X : ℕ} {τ : CoordinateFamily h} (adj : IntegralAdjointsAndTraceNondegeneracy) (num : NumericalBounds) (hR : ScaleAtLeast65536 R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ siegelProof h) (hc : TorsionPoints2.Core τ X) : ∃ N ≤ scale2 4 R X, (0 < N ∧ ∀ x : Matrix (SymplecticIndex h) (SymplecticIndex h) ℤ, ∃ y,
      intMatrixCast4 ℝ y * -hcLe2 τ = -hcLe2 τ * intMatrixCast4 ℝ y ∧
        ∀ z, intMatrixCast4 ℝ z * -hcLe2 τ = -hcLe2 τ * intMatrixCast4 ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (SymplecticIndex h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := mem_centralizer_iff_commute_real hτ
  have hCentralizerSmall : ThetaMatrixArithmetic.Small2 (centralizerSubmodule (Siegel2.partner τ : Set (MatrixFamily h ℚ)) : Set (MatrixFamily h ℚ)) (scale2 2 R X : ℝ) := by
    obtain ⟨c2, hC2Spec, H2⟩ := ThetaMatrixArithmetic.Z.effective_matrix_subspace_bounds ThetaMatrixArithmetic.trace_duality_and_real_span (SymplecticIndex h) R hR hcard
    have hbot : ThetaMatrixArithmetic.Small2 ((⊥ : Submodule ℚ (MatrixFamily h ℚ)) : Set (MatrixFamily h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (Siegel2.partner τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine bounded_integer_matrix_span_mono h2 ?_
    have : (X + 2) ^ c2 ≤ scale2 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ GrowthBounds.E 2 R
      exact Nat.pow_le_pow_right (by omega) hC2Spec
    exact_mod_cast this
  have hnd := centralizer_condition_of_common_input adj hτ
  obtain ⟨c1, hc1, H1⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (SymplecticIndex h) R hR hcard
  obtain ⟨N, hD, hNBound⟩ :=
    (H1 (centralizerSubmodule (Siegel2.partner τ : Set (MatrixFamily h ℚ))) (scale2 2 R X : ℝ) (Nat.cast_nonneg _) hCentralizerSmall).2 hnd
  have hN : N ≤ scale2 4 R X := by
    have h0 : (scale2 2 R X + 2) ^ c1 ≤ scale2 1 R (scale2 2 R X) := by
      show (scale2 2 R X + 2) ^ c1 ≤ (scale2 2 R X + 2) ^ GrowthBounds.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (scale2 1 R (scale2 2 R X) : ℝ) := hNBound.trans (by exact_mod_cast h0)
    have hNLe : N ≤ scale2 1 R (scale2 2 R X) := by exact_mod_cast h1
    exact hNLe.trans (num.1 1 2 4 R (scale2 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, hBSpec⟩ := hD.2 x
  refine ⟨B, commute_neg_of_commute (by rw [← to_real_of_rational_cast]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : ThetaMatrixArithmetic.queryKey z ∈ centralizerSubmodule (Siegel2.partner τ : Set (MatrixFamily h ℚ)) :=
    (key _).2 (by rw [to_real_of_rational_cast]; exact commute_of_commute_neg hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← ThetaMatrixArithmetic.Z.trace_mul_int_cast, rational_cast_smul_sub]; exact hBSpec _ hz'
  exact_mod_cast this

end TorsionPoints2.P.CentralizerTraceProjections

open Matrix TorsionPoints2 TorsionPoints2.P.CentralizerTraceProjections
open Siegel2 (hcLe2)

theorem TorsionPoints2.P.consequence_of_common_and_shared (adj : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy) (num : TorsionPoints2.NumericalBounds) : TorsionPoints2.SiegelProjectionStatement := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => factor_condition_under_action hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := exists_bounded_trace_projection2 adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(intMatrixCast4 ℝ b * hcLe2 τ) = j * intMatrixCast4 ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (proj_end_iff_trace_condition _ N).2 (trace_projection_of_retract a b hba ha hb hP), (proj_end_iff_trace_condition _ N).2 ?_⟩
  exact trace_projection_of_retract (j := fromBlocks j 0 0 (-hcLe2 τ)) (M := fromBlocks (-hcLe2 τ) 0 0 (-hcLe2 τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [cast_matrix_from_blocks]; simp [fromBlocks_multiply, ha])
    (by rw [cast_matrix_from_blocks]; simp [fromBlocks_multiply, hb]) (trace_projection_double hP)
