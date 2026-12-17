/- Reading edition
Develops commutation lemmas for rational matrix representations. Covers conjugation
invariance, centralizer membership of linear combinations, and lifts, and shows a
congruence perturbation with a small trace bound commutes with a fixed matrix.
-/

import P.PureShimura.L.LieEmbeddingDataAndIntegralLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset PureShimura2.L
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator AdmissibleExtension ExponentVector)
open SubdataAndModularForms (queryKey neatCompatibleMonoid GaussianFiltrationData FixedLocusEmbedding hMem8 complexRho Intertwining2 DualityCondition)
open SubdataAndModularForms.A ModularFunctionBounds ModularFunctionBounds.GaloisTransferData
open ModularFunctionBounds.SubmoduleModel hiding M
variable {D H H' : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a f : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : Vec2 D.n ℝ} {y : Vec2 H.n ℝ} {l α : SquareMatrix D.n ℚ}
theorem rhoLinear_single (i : Fin D.n) : rhoRat ρ (Pi.single i 1) = ρ i := by simp [rhoRat]
theorem generators_one : generators6 (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [generators6, one_mulVec, rhoLinear_single]
theorem complexRho_cast_mulVec (x : Vec2 H.n ℚ) : complexRho ρ (hMem8 φ *ᵥ fun i => (x i : ℂ)) = up ℂ (rhoRat ρ (φ *ᵥ x)) := (hControl5 _).trans (by
  rw [show rhoRat ρ (φ *ᵥ x) = _ from hControl5 (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, up_rat])
theorem mem_commutant_iff {X : SquareMatrix m ℂ} : X ∈ Intertwining2 ρ a φ ↔ ∀ s ∈ generators6 ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => complexRho_cast_mulVec (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, sum_mem_of_generators_mem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem mem_adjoin2 (x : Vec2 H.n ℚ) : rhoRat ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (generators6 ρ a φ) :=
  sum_mem_of_generators_mem (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (generators6 ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem commute_of_mem_centralizer (h : f ∈ Subalgebra.centralizer ℚ (generators6 ρ a φ)) (x : Vec2 H.n ℚ) : Commute f (rhoRat ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (mem_adjoin2 x) fun s k => (h s k).symm
theorem hCommuteSum (p : Pair D m ρ ψ a z t e) (x : Vec2 D.n ℚ) : rhoRat ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem compatibility_of_successive_data (d : GaussianFiltrationData ρ ψ a y₀ z t e) (k : IsPositiveDefiniteAt ρ ψ z y₀) (u : Embedding4 H D φ c) (hy : realMatrix φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ Intertwining2 ρ a φ, b * hMem8 f = hMem8 f * b) (U : DualityCondition ρ ψ a (realMatrix φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, IsAdmissibleData2 ψ a f (Algebra.adjoin ℚ (generators6 ρ a φ)) (Subalgebra.centralizer ℚ (generators6 ρ a (φ * φ'))) ![LinearMap.range (rhoRat ρ),
      LinearMap.range (rhoRat ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (generators6 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (rhoLinear ρ (realMatrix φ *ᵥ y + c))) ∧
    ∀ x, rhoRat ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := exists_poincare_approximants p
  have k1_2 := posDef_condition_transfer p d.cut.chartData2.2.2.2 k hy
  have le : ∀ {H : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (generators6 ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => hCommuteSum p _))
  have n1 := nondegenerate_adjoin_generators p (embedding_data_refl d.cut.chartData2.1) (y := y₀) (by simpa [realMatrix_one] using d.cut.chartData2.2.2.2) (by simpa [realMatrix_one] using k)
  have hCommutant2 : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (generators6 (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.hCommutant2 b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (generators_one.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (generators6 (H := D) ρ a 1) := le_antisymm (fun x r => mem_of_commute_double_centralizer n1 fun b s => commute_of_mem_adjoin (Commute.symm r) (hCommutant2 b s)) le
  have cm : ∀ {H : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (generators6 ρ a φ) ↔ hMem8 b ∈ Intertwining2 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map up_injective5⟩).trans mem_commutant_iff.symm
  have hCornerMap : ∀ {b}, f * b * f = b → hMem8 f * hMem8 b * hMem8 f = hMem8 b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (generators6 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (rhoLinear ρ (realMatrix φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [hCornerMap s, show ∀ v, complexRho ρ (permutationTags v) = Complex.ofRealHom.mapMatrix (rhoLinear ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [complexRho, rhoLinear, Fintype.linearCombination_apply, Matrix.sum_apply, permutationTags, realSquareMatrix, hMem8], ← show _ = hMem8 b from mapMatrix_up Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have hCm := cm.2 U.main_of_bounds.2.2.1
  refine ⟨⟨Ψ, ⟨sk, adjoint_a_eq_neg p, d.pair.2, fun b r => ⟨hCommutant2 b (hS ▸ r), kerFixedField p.cm.2.2.2.1 (hCommutant2 b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, nondegenerate_adjoin_generators p u hy k1_2, fun b r => ⟨?_,
    (Commute.of_map up_injective5 (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.main_of_bounds.1, sk.iff.2 U.main_of_bounds.2.1, hCm⟩, fun b r s k =>
    sk.stabilizer_proj_eq_of_cond_indep ?_ (r s k), fun b r s hProd => ?_, fun g g1 g2 hComp10 hLeftComp hRightComp => ?_⟩, generators_one (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.main_of_bounds.2.2.2 (fun i => x i) (by simpa only [complexRho_cast_mulVec, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact hCommuteSum p _
  · rintro _ ⟨x, rfl⟩; exact hCommuteSum p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ mem_adjoin2 (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [adjoint_a_eq_neg p, adjoint_rational_eq_neg p _]
  · have := hOrderAux p k1_2 _ (commute_doubledPeriodMatrix p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [adjoint_up_comm, ← map_mul, trace_up] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => hProd (up_injective5 ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, hPsiConclusion⟩ := hΨ g _ rfl (sk.wittVariables.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (hMem8 f, hMem8 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (hMem8 f, hMem8 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (hComp10 _ (mul_mem (mul_mem hCm r) hCm) (by simp only [← mul_assoc, U.main_of_bounds.1, mul_assoc _ f f])).eq)
    (mem_span_up_centralizer_of_commute (mem_commutant_iff.1 r))) hLeftComp hRightComp
  refine ⟨h1, h2, sk.wittVariables.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (hMem8 1 *ᵥ fun i => x i)
    rw [complexRho_cast_mulVec, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rhoLinear_single i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := hPsiConclusion fun i => x i
  rw [complexRho_cast_mulVec] at r
  exact ⟨_, sum_mem_of_generators_mem (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem lift_inverse_and_conj (p : Pair D m ρ ψ a z t e) {h : SquareMatrix D.n ℝ} {A : SquareMatrix m ℝ} (u : Lift ρ ψ a h A) :
    degree4 ψ A * A = 1 ∧ A * degree4 ψ A = 1 ∧ ∀ v, A * rhoLinear ρ v * degree4 ψ A = rhoLinear ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((exists_poincare_approximants p).wittVariables.1 u.1)
  ⟨(exists_poincare_approximants p).wittVariables.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem commute_conj_iff {A A' x y : SquareMatrix m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem fixed_iff_commute (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.EquivariantBasisChanges D α) (h : l * α = α * t i) {A : SquareMatrix m ℝ} (u : Lift ρ ψ a (realSquareMatrix α) A)
    (v : Vec2 D.n ℝ) : realMatrix l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * degree4 ψ A) (rhoLinear ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, realSquareMatrix α *ᵥ w = v := ⟨_, (cast_isAutomorphism b).symm.mulVec_mulVec_cancel2 v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (lift_inverse_and_conj p u).2.2, commute_conj_iff (lift_inverse_and_conj p u).1, modularAction (show realMatrix l * realSquareMatrix α = realSquareMatrix α * realMatrix (t i) from (ratMatrixToReal_mul l α).symm.trans (h ▸ ratMatrixToReal_mul _ _))]
  refine (Function.LeftInverse.injective (cast_isAutomorphism b).mulVec_mulVec_cancel2).eq_iff.trans ⟨fun r => (realSpan_le_iff (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (algebraicPeriodicity _).toSubmodule.comap (rhoLinear ρ))).2 (fun x s => show Commute _ (rhoLinear ρ (countable_algebraicClosure_rat x)) from up_rho (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (mem_real_span_iff_rho_add_central.2 fun g => (functional_comp_realMatrix_mulVec g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    mem_of_commuting_rational (S := {e i}) (W := LinearMap.eqLocus (realMatrix (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (realMatrix_mulVec_cast _ x).trans (congrArg countable_algebraicClosure_rat ((k x).2 (s _ rfl).symm))⟩
theorem commute_of_fixed_iff {g g' L : SquareMatrix D.n ℝ} (h : harm D.L g) (i : g * g' = 1) (k : harm D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [modularAction (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have k1_2 : Lᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * L := by rw [← congrArg (· * L) (k.killingMatrix2 j), mul_assoc, j, mul_one]
  have k2 : g'ᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.inv2 i).killingMatrix2 (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine nsmul_injective two_pos (((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * killingMatrix2 D.L ℝ - killingMatrix2 D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * k1_2 - (1 + Lᵀ) * k2 * (L - 1) - k1_2 * g * (L - 1)
theorem Embedding4.upper_companion (u : Embedding4 H D φ c) {g : SquareMatrix D.n ℝ} (h : harm D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, realMatrix φ *ᵥ w = g *ᵥ realMatrix φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : Vec2 H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (realMatrix φ *ᵥ x + c) = realMatrix φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((realMatrix φ *ᵥ · + c) '' H.X) = (realMatrix φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := modularAction (show realMatrix φ * (of w)ᵀ = g * realMatrix φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : harm H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.monoElt]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (realMatrix φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => scaleFactor5.SpanProjection.restrictedStabilizer m j p p') fun v r => ⟨g'' *ᵥ v,
    scaleFactor5.SpanProjection.restrictedStabilizer (m.inv2 j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem computable_nat_mul {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem hDist7 {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : hasBoundedDenominator N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, hRZero, r1, k⟩ := den_dvd_iff_mul_mem_range.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨hRZero, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem smul_mem_lattice2 {q : ℕ} (h : ∃ y : SquareMatrix m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem frameZeroSet {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (rhoRat ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (rhoRat ρ), ← smul_mulVec, ← h]
  simpa only [rhoRat, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : SquareMatrix m ℝ} (h : centralizerSet ψ)
include h
theorem trace_le_of_commute (p : productCoeff ψ J) (e1 : E * E = E) (e2 : degree4 ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (degree4 ψ (k * E) * (k * E)).trace ≤ (degree4 ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : degree4 ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : degree4 ψ E = E)
include g1 g2 e2
theorem comm2 : g * E = E * g := by
  have := congrArg (degree4 ψ) (show degree4 ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.hInvol, map_sub, h.one2, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (hComp10 : g * (J * E) = J' * E * g) (k1_2 : k * E = k) (k2 : E * k = k) (c' : Commute J' k)
include b hComp10 k1_2 k2 c'
theorem map_log_jacobian_det : Commute J (degree4 ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := comm2 h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : degree4 ψ g * k = E * degree4 ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, k2]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + hComp10 * degree4 ψ g * k * g + J' * E * i * k * g + J' * k2 * g - J' * k1_2 * g +
    c'.eq * E * g - k * hComp10 + k * g * b.eq + k * s * J + k1_2 * g * J - i * k * g * J
theorem commute_of_special (p : productCoeff ψ J) (c : Commute J k) {q N : ℕ} (hPos13 : 0 < N) (hScaleMem : ∀ x ∈ Λ m, q • degree4 ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (degree4 ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have hGMem : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := eq_of_trace_bound2 h p c (map_log_jacobian_det h g1 g2 e2 b hComp10 k1_2 k2 c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.hInvol, mul_assoc, trace_mul_comm (degree4 ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • degree4 ψ (q • k) * (q • degree4 ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (hScaleMem _ hk) (add_mem (mul_mem (mul_mem (hScaleMem _ hu) hk) hGMem) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ hPos13))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (degree4 ψ) eg, map_add, h.one2, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end PureShimura2.CommutantLifting
