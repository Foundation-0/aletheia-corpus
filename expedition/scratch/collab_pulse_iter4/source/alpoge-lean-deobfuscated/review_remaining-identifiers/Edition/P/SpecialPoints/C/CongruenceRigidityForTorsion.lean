/- Reading edition
Uses bounded integral gradings to show elements congruent to the identity modulo a large
level preserve a Lie subalgebra, and lifts them to integral matrices congruent modulo
three.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.SpecialSubvarieties.C.CongruenceLevelNormalization
import P.SpecialSubvarieties.I.IntegralConjugationAction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.TorsionRigidity
open Matrix Finset HermitianTransfer HermitianTransfer.B HermitianTransfer.ConjugationAction
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex TensorMatrix domain2 siegelProof toR intToRat IsAdmissibleExtension coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization SpecialLieStructure BlockLieProducts LieDomainTransportByIsomorphism TorsionMatrixCompatibility CongruentMod PrimePowerOrbitLocalSpec map_mem2 IsReduced3)
open Siegel4 (IsPlaneNorm graphPoint)
open Siegel4.LevelCongruenceNormalizes (castMatrix_mul5 castMatrix_inv_mul4 isNearInteger_conj isNearInteger_inv)
open GrowthBounds (ScaleAtLeast65536 E Le le_E_succ_of_Le up le_E_of_le)
open PureShimura2 (LieLattice2 periodPoints2 sameValueAt)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}

theorem exists_bounded_factorial_clear_denominators {ι : Type} {f : ι → ℚ} (h : ∀ i, HeightAtMost2 B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : coefficientNorm2) (locUnif : LocalUniformization) (hBlock5 : BlockLieProducts) (hAux48 : Siegel2.ThetaAndLieBounds.LieSizeExponentBound) : ThetaHeightBoundOfGeneratingSet := fun D g m c R ⟨b, _⟩ ⟨hDeg18, _, h1, h2⟩ => by
  obtain ⟨κ, k1_2, k2⟩ := hAux48 g 1 one_pos R b hDeg18 (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, hLt8⟩ := (k2 c.logHeight2 c.τ₀ ((hBlock5 g _).2.1 _ (scaleFilter locUnif (base_point_corresponds c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.logHeight2, (∀ i j, HeightAtMost2 R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.logHeight2 : Set (MatrixFamily g ℚ)) ∧ ∃ z : MatrixFamily g ℤ, x = ThetaMatrixArithmetic.queryKey z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := exists_bounded_factorial_clear_denominators (f := fun p : SymplecticIndex g × SymplecticIndex g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.logHeight2.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (mem_lie_span_iff_rho_add_central c A).1 a
    rw [SetLike.mem_coe, rho_linear_apply, central_linear_apply]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := GrowthBounds.le_E 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast hLt8).trans (up (le_E_succ_of_Le (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.pairSub r | exact Le.pairSub k1_2 | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3

def HasIntegralGrading (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : TensorMatrix g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, intToRat (map_mem2 v A) ∈ 𝔨 ∧ (intToRat A ∈ 𝔨 → map_mem2 v A = (N : ℤ) • A)
theorem parallelogram_identity (s : ℤ) (A : MatrixFamily g ℤ) : intToRat (s • A) = (s : ℚ) • intToRat A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem lie_le_of_near_identity {𝔨 imageSubalg : Lie g} (hPos13 : 0 < N) (p : HasIntegralGrading 𝔨 N B) (p' : HasIntegralGrading imageSubalg N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : MatrixFamily g ℤ}
    (h1 : CongruentMod M ε 1) (h2 : CongruentMod M ε' 1) (h : ∀ A ∈ imageSubalg, intToRat ε * A * intToRat ε' ∈ 𝔨) : imageSubalg ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := Siegel2.ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h1
  obtain ⟨C', rfl⟩ := Siegel2.ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hPos13.ne'
  have k : ∀ A : MatrixFamily g ℤ, intToRat A ∈ imageSubalg → (∀ i j, |A i j| ≤ B) → intToRat A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [castMatrix_mul5, castMatrix_mul5]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (parallelogram_identity N A ▸ (?_ : map_mem2 v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - map_mem2 v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [map_mem2, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := Siegel4.LevelCongruenceNormalizes.exists_int_multiple2 X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← parallelogram_identity, ← (p' A).2 (e ▸ imageSubalg.smul_mem d hX), show intToRat (map_mem2 v' A) = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • intToRat (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [intToRat, map_mem2, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = map_mem2 v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [map_mem2]]
  exact (p' _).1
theorem stabilizes_of_near_identity (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) {c : ℝ} {C : ℕ} (hRed3 : GrowthBounds.projectionEntryBound g c C)
    (red : ∀ σ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (Siegel2.act2 γ.1 σ)) {𝔥 : Lie g} {τ₀ : CoordinateFamily g} (a₀ : IsAdmissibleExtension 𝔥 τ₀) (hN : PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : SubFamily g} (hDelta23 : CongruentMod M δ.1 1) {τ : CoordinateFamily g} (hτ : τ ∈ domain2 𝔥)
    (hτ' : Siegel2.act2 δ.1 τ ∈ domain2 𝔥) : IsPlaneNorm 𝔥 (graphPoint δ) := fun A hA => by
  obtain ⟨-, -, hHeightAux, -⟩ := (hBlock5 g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, hReduce⟩ := routing_lower_bound g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : SubFamily g), ∀ σ ∈ domain2 𝔥, IsReduced3 c (Siegel2.act2 α.1 σ) → ∃ 𝔨, HasIntegralGrading 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ intToRat α.1 * X * intToRat α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := map_arithmeticAction2 g _ (a2 α).1
    obtain ⟨𝔨, powAct⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ powAct
    have o := (f2 σ hσ.1).1 ((hHeightAux σ).1 hσ)
    obtain ⟨v, b, p⟩ := hRed3 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (castMatrix_inv_mul4 α)]; exact powAct⟩
    simpa [map_mem2, intToRat, -zsmul_eq_mul] using congrFun₂ (((overflow_le_bucket_capacity g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, k1_2, k2⟩ := k γ _ hτ' hγ
  obtain ⟨imageSubalg, hReducedMem, hReducedEq⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, castMatrix_mul5, ((hReduce _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have hMulHom : ∀ α β : SubFamily g, intToRat (α * β).1 = intToRat α.1 * intToRat β.1 := fun α β => castMatrix_mul5 _ _
  have le := lie_le_of_near_identity hN.1 k1_2 hReducedMem l (isNearInteger_conj γ (isNearInteger_inv hDelta23)) (isNearInteger_conj γ hDelta23) fun X hX => by
    have i := castMatrix_inv_mul4 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (k2 _).1 ((hReducedEq (intToRat (γ * δ)⁻¹.1 * X * intToRat (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, hMulHom, mul_assoc] using this
  refine ⟨intToRat δ.1 * A * intToRat δ⁻¹.1, (k2 _).2 (by
    simpa only [_root_.mul_inv_rev, hMulHom, mul_assoc] using le ((hReducedEq A).1 hA)), ?_⟩
  have : graphPoint δ = (intToRat δ.1).map (Rat.castHom ℝ) := by ext i j; simp [graphPoint, intToRat]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, castMatrix_inv_mul4, mul_one]

theorem exists_integral_lift_mod_three (exists_singleton_norm_lower_bound : hCoordBounds) (lin : BoundedGeneralizedInverse) {L : LieLattice2 n} {J₀ : Fin n → ℝ} {c : PeriodRepresentation L J₀ g m} (h₀ : J₀ ∈ periodPoints2 L) {R : ℕ} (b : ScaleAtLeast65536 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, HeightAtMost2 R (c.ρ i a b)) (h2 : ∀ i a b, HeightAtMost2 R (c.z i a b)) {a : SubFamily g}
    (z : a ∈ arithmeticSubgroup c.logHeight2) (h : CongruentMod (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, sameValueAt 3 X 1 ∧ UniformPowerComparison c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (SymplecticIndex g × SymplecticIndex g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have hAMulVec : ∀ u p, (A *ᵥ u) p = (rhoLinear ℚ c (u ∘ .inl) + zCombination ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, rho_linear_apply, central_linear_apply, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (rhoLinear ℚ c x + zCombination ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c _) (central_commutes_rho c _) (Matrix.ext fun i j => (hAMulVec (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (hAMulVec _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (hAMulVec (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := exists_bounded_factorial_clear_denominators (f := fun p : Fin n × SymplecticIndex g × SymplecticIndex g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := exists_bounded_factorial_clear_denominators (f := fun p : Fin n × SymplecticIndex g × SymplecticIndex g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := Siegel2.ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h
  have r : ∀ j, c.ρ j = rhoLinear ℚ c (Pi.single j 1) + zCombination ℚ c 0 := fun j => by
    rw [map_zero, add_zero, rhoLinear, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), powAct ℝ a (toR (c.ρ j)) =
      rhoLinear ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + zCombination ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 ((((exists_singleton_norm_lower_bound g).2.2 c.logHeight2).2.1 (powAct ℚ a (c.ρ j))).1 (by
      rw [conj_act_cast_real]
      exact nz z _ (Submodule.subset_span ⟨_, (mem_lie_span_iff_rho_add_central c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : MatrixFamily g ℤ →+* MatrixFamily g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, powAct ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : height_mul2 ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have hConjExpand : powAct ℚ a (c.ρ j) = c.ρ j + (height_mul2 ℚ a * c.ρ j - c.ρ j * height_mul2 ℚ a) * height_mul2 ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), cast_mul_inv, mul_one, add_sub_cancel, powAct_eq_conj]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [hConjExpand, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = height_mul2 ℚ a⁻¹ from rfl]
      generalize height_mul2 ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← conj_act_cast_real, e, toR_add2, to_real_rho_linear, to_real_central_linear]
    refine congrArg (rhoLinear ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := conj_act_preserves_low_lift h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show rhoLinear ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem rowSchedule {T w x y : ℕ} (u1 : y ≤ T) (hLeMul3 : x ≤ T) (hWLe12 : w ≤ T) (u4 : g ≤ T) (hNLe24 : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.pairSub u4).add (.pairSub u4)
  have b : Le 3 T (w * N ^ 2) := (Le.pairSub hWLe12).mul (Le.pow (j := 0) (.pairSub hNLe24) .discriminant_estimates_le_bound)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.pairSub hNLe24).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .discriminant_estimates_le_bound ((Le.factorial3 (j := 3) (.pairSub hLeMul3)).mul (Le.factorial3 (j := 3) (.pairSub u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .discriminant_estimates_le_bound).mul d).mono
theorem sector_and_auxiliary_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (p : DomainPointsHaveHermitianLifts) (o : HermitianPointsHaveDomainLifts) : TorsionRigidityFromInputs := by
  rintro lin hLinAux hRed3 D g m c R hRAux sz ⟨t, t0, t1, red⟩ τ hTauAux
  obtain ⟨N, n1, hLt8⟩ := hLinAux D g m c R hRAux sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := hRAux
  obtain ⟨hDeg18, hHeightR, h1, h2⟩ := sz
  have hHeightLift : ∀ {q}, HeightAtMost2 R q → HeightAtMost2 (E 1 R) q := fun h => ⟨le_E_of_le 1 h.1, le_E_of_le 1 h.2⟩
  have hMemBound := fun a => exists_integral_lift_mod_three exists_singleton_norm_lower_bound lin D.mem (b.E 1) (GrowthBounds.le_E_one_of_Le b ((((Le.pairSub hDeg18).add (.pairSub hDeg18)).mul ((Le.pairSub hDeg18).add (.pairSub hDeg18)) :
    Le 2 R _).mono)) (GrowthBounds.le_E_one_of_Le b (((Le.pairSub nR).add (.pairSub hHeightR) : Le 1 R _).mono)) (fun _ _ _ => hHeightLift (h1 _ _ _))
    (fun _ _ _ => hHeightLift (h2 _ _ _)) (a := a)
  have dl := fun δ τ => stabilizes_of_near_identity routing_lower_bound overflow_le_bucket_capacity hBlock5 map_arithmeticAction2 (hRed3 g t R b hDeg18 t0 t1) red (scaleFilter locUnif (base_point_corresponds c l1)) hLt8 (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have hLeMul3 : E 1 (E 1 R) ≤ E 16 R := up (GrowthBounds.E_comp 1 1 R).le
  have hWLe12 : E 12 R ≤ E 16 R := up le_rfl
  have u4 := le_E_of_le 16 hDeg18
  generalize E 1 (E 1 R) = x at hMemBound hLeMul3
  generalize E 1 R = y, E 12 R = w at hMemBound dl u1 hWLe12
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (le_E_succ_of_Le (k := 16) b (rowSchedule u1 hLeMul3 hWLe12 u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ arithmeticSubgroup c.logHeight2 := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (hTauAux x hx).1 (e ▸ (hTauAux x' hx').1))
  replace h : CongruentMod _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := hMemBound δ z h
  obtain ⟨X', -, hX'⟩ := hMemBound δ⁻¹ (inv_mem z) (isNearInteger_inv h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((power_comparison_unique D.mem (mul37 hX hX') (by rw [mul_inv_cancel]; exact one3)).trans cast_integral_matrix_one.symm))
  have hReduction := is_aut_of_power_comparison D.mem l1 routing_lower_bound p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨hReduction, cg⟩, fun y hy => ?_⟩
  have v1 := hTauAux _ (hReduction.2.subset ⟨y, hy, rfl⟩)
  have v2 := corresponds_of_power_comparison D.mem l1 routing_lower_bound p hX (hTauAux y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end PureShimuraBounds2.B.TorsionRigidity
