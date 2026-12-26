/- Reading edition
Shows that coordinate embeddings can be improved so that the associated arithmetic groups
lie in principal congruence subgroups of a given level. It rescales by weight tori and
bounds denominators.
-/

import P.SpecialSubvarieties.W.WeightTorusRescaling
import P.Shimura.E.EffectiveCongruenceSubgroupIndices
import P.SpecialSubvarieties.E.EmbeddingSizeMonotonicity

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q
open Matrix PureShimura2 MixedShimura3 MixedShimura3.ProjectiveVarieties2 AddSubgroup
def CongruenceLevelEmbedding (F : ℕ → ℕ) : Prop := forAllCoordinateEmbeddings fun _ D μ₀ g r B 𝔲 e => ∀ R N, separatedImageBound e R → 0 < N → N ≤ R → ∃ e' : CoordinateRankEmbedding D μ₀ r B 𝔲, separatedImageBound e' (F R) ∧
  ∀ M Λ, ZilberPink3.logT 9 g M → (F R).factorial ∣ M → e'.IsLevelCompatible M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace SymplecticReduction
open Siegel2 (SymplecticIndex MatrixFamily SubFamily intToRat)
open MixedShimura2 (e3 low FixesLowVectors)
open GrowthBounds (ScaleAtLeast65536 E Le)
variable {g r : ℕ}

section
variable {β : SubFamily (g + r)} (p : FixesLowVectors β)
include p
theorem beta_col_mid_eq_one (j : Fin r) (a) : β.1 a (e3 g r (.inr (.inl j))) = (1 : MatrixFamily (g + r) ℤ) a (e3 g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem beta_row_last_eq_one (j : Fin r) (b) : β.1 (e3 g r (.inr (.inr j))) b = (1 : MatrixFamily (g + r) ℤ) (e3 g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem isFormula_congr {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (MixedShimura2.castBlock β.1 - ε • (1 : MatrixFamily g ℤ)) i j) :
    Support2 c (powAct (c : ℚ) (intToRat β.1) - (ε : ℚ) • (1 : MatrixFamily (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, powAct_apply2 h, Matrix.smul_apply, smul_eq_mul, intToRat, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : MatrixFamily (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = e3 g r (.inl i) ∧ b = e3 g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (e3 g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (e3 g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, beta_col_mid_eq_one p b _⟩, .inr (.inl ⟨0, by rw [omega_inl, omega_inr_inr]; rfl⟩),
      .inr (.inl ⟨0, by rw [omega_inr_inl, omega_inl]; rfl⟩), .inl ⟨o b, beta_col_mid_eq_one p b _⟩, .inr (.inl ⟨1, by rw [omega_inr_inl, omega_inr_inr]; rfl⟩),
      .inl ⟨o a, beta_row_last_eq_one p a _⟩, .inl ⟨o a, beta_row_last_eq_one p a _⟩, .inl ⟨o a, beta_row_last_eq_one p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = e3 g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, MixedShimura2.castBlock, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [omega_inl, omega_inl, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : PureShimuraBounds2.HeightAtMost2 b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem gradingPoly {b : ℕ} {q : ℚ} (h : PureShimuraBounds2.HeightAtMost2 b q) (a) : PureShimuraBounds2.HeightAtMost2 b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (e3 g r).surjective a
  · rw [omega_inl, zpow_zero]
    exact PureShimuraBounds2.B.heightAtMost_mono (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [omega_inr_inl, zpow_one]
  · rw [omega_inr_inr, _root_.zpow_neg_one]
    exact PureShimuraBounds2.B.HeightLinearAlgebra.height_at_most_inv h

variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
def Φ : Matrix (SymplecticIndex (g + r) × SymplecticIndex (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem twistedBlock (X : SquareMatrix n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem mul_frame_eq_one {C : Matrix (Fin n) (SymplecticIndex (g + r) × SymplecticIndex (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := ProjectiveVarieties2.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : SquareMatrix n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← twistedBlock, ← twistedBlock, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : SquareMatrix n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem support_phi_mul_sub_one {c d : ℚ} {G : SquareMatrix n ℚ} {β : MatrixFamily (g + r) ℚ} {δ : SquareMatrix B.D.n ℚ} {ε : ℤ} (s : Support2 d (Φ e)) (i : Support2 1 G) (u : (ε : ℚ) * ε = 1)
    (y : Support2 c (β - (ε : ℚ) • (1 : MatrixFamily (g + r) ℚ)))
    (z : Support2 c (δ - 1)) (h : ProjectiveVarieties2.IsTranslationBound e β δ G) : Support2 (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : SquareMatrix n ℚ, Support2 1 X → Support2 d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← twistedBlock]; exact s.realSquareMatrix x _ _
    have := zsmul_mem ((y.mul (v 1 one_supported_on_one)).sub2 (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [twistedBlock, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show Support2 d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem congruence_level_embedding_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (go : MixedShimura2.growthFunctionExists 9) (F : ℕ → ℕ) (f : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) : CongruenceLevelEmbedding F := by
  intro n D μ₀ _ g r B 𝔲 e R N s hInputs hTarget
  obtain ⟨⟨nR, -⟩, hDimBound, ⟨⟨b, ⟨hnRPrime, -⟩, -⟩, -⟩, sα, hRhoSpec, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (GrowthBounds.E_comp 4 1 R).trans_le (iterate_bound_step (m := 0) f b le_rfl)
  replace b : ScaleAtLeast65536 R := b
  have hFactE := Fact.mk (b.E 1)
  have : ProjectiveVarieties2.N.complementDigitSum (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (GrowthBounds.le_E 1 R))⟩
  have : ProjectiveVarieties2.N.complementDigitSum (E 1 R) (SymplecticIndex (g + r) × SymplecticIndex (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact GrowthBounds.le_E_one_of_Le b (.add (.mul (.add (.pairSub hDimBound) (.pairSub hDimBound)) (.add (.pairSub hDimBound) (.pairSub hDimBound))) (.pairSub hnRPrime))⟩
  have hPhiProp : ∀ ν, ProjectiveVarieties2.N.SizeAtMost2 ν (E 1 R) (Φ e) := fun ν => .sizeAtMost_fromRows (fun p k => EffectiveIndex.matrix_size_of_algebraic_bound algebraic_height_properties (hRhoSpec k) ν p.1 p.2) (EffectiveIndex.matrix_size_of_algebraic_bound algebraic_height_properties sα ν)
  obtain ⟨C, hC, hCSpec⟩ := (hPhiProp 0).exists_bounded_inner_inverse
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := GrowthBounds.le_E_succ_of_Le hFactE.1 (Le.factorial3 (.pairSub le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have hDenProp : Support2 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (hPhiProp 1 p k)
  have iC : Support2 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (hCSpec p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 hDenProp iC
  have hc : N * d * d ≤ E 3 (E 1 R) := GrowthBounds.le_E_succ_of_Le hFactE.1 (.mul (.mul (.pairSub (GrowthBounds.le_E_of_le 2 (hTarget.trans (GrowthBounds.le_E 1 R)))) (.pairSub hd)) (.pairSub hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : PureShimuraBounds2.HeightAtMost2 c (c : ℚ)⁻¹ := PureShimuraBounds2.B.HeightLinearAlgebra.height_at_most_inv ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, hThreeMoreIter, hFrame, -, hDominatesAck⟩ := ShimuraComponentBounds.E.separated_bound_mono s (lt_growth_self f R).le
  refine ⟨rescaledEmbedding e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, hThreeMoreIter, hFrame, fun k p q => ?_, hDominatesAck⟩, fun M Λ lv hLambda G γ m i j => ?_⟩
  · have := PureShimuraBounds2.B.heightAtMost_mono (PureShimuraBounds2.B.heightAtMost_mul (PureShimuraBounds2.B.heightAtMost_mul (gradingPoly t p) (EffectiveIndex.matrix_size_of_algebraic_bound algebraic_height_properties (hRhoSpec k) 3 p q)) (gradingPoly (PureShimuraBounds2.B.HeightLinearAlgebra.height_at_most_inv t) q))
      ((GrowthBounds.le_E_succ_of_Le hFactE.1 (.mul (.mul (.pairSub hc) (.pairSub le_rfl)) (.pairSub hc))).trans l)
    change PureShimuraBounds2.flagWeightsSatisfy _ (powAct (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [powAct_eq_conj2, logHeight2, logHeight2, mul_diagonal, diagonal_mul]
    exact ShimuraComponentBounds.E.flagWeights_of_num_den_le this.1 this.2
  · obtain ⟨β, hBetaSpec, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, hTSpec⟩ := go g M lv
    have hTowerProp := a.b.hMLeB2 g r M κ 𝒯 hTSpec
    have hcDvdM : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (GrowthBounds.E_mono_index (by omega) _)).trans l)).trans hLambda)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := hcDvdM.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (MixedShimura2.castBlock β.1 - ε • (1 : MatrixFamily g ℤ)) i j := by
      obtain w | ⟨hrZeroCond, w⟩ := (hTowerProp.hLiftCongr β hBetaSpec).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (support_phi_mul_sub_one e hDenProp (int_cast_supported_on_one γ.1) u (isFormula_congr ((hTowerProp.mem β).1 hBetaSpec).1 h o w)
      (supportedOn_sub_one_of_dvd fun i j => hcDvdM.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : powAct (c : ℚ)⁻¹⁻¹ (powAct (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * intToRat β.1) =
            powAct (c : ℚ)⁻¹⁻¹ (intToRat β.1 * powAct (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [powAct_mul3 (inv_ne_zero h'), powAct_mul3 (inv_ne_zero h'), powAct_inv_powAct h', powAct_inv_powAct h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, mul_frame_eq_one e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end SymplecticReduction
end ShimuraComponentBounds.Q
