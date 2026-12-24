/- Reading edition
Develops height bounds for polynomial matrices and Lie representations, then transfers
them through conjugate matrix equations to rational polynomial constructions.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.N.NumberFieldIntegralityStatements
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.G.GaloisTwistedRepresentationLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.TorsionRigidity
open PureShimura2 Matrix Finset MvPolynomial PureShimuraBounds2.AlgebraicHeight
open PureShimura2.Top (TriBits)
open PureShimura2.SubdataAndModularForms (hMem8)
open PureShimura2.LT.M (GaloisTraceDual Q map_eq_of_agree_on_field map_aeval_int21)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem poly_bound_map (f : A →+* A') {P : MvPolynomial σ A} (h : productCoeff R P) : productCoeff R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ height_bound_map f (h.2 w)⟩
theorem productCoeff_of_map_injective (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : productCoeff R (map f P)) : productCoeff R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => bound_of_injective_map f i (coeff_map f P w ▸ h.2 w)⟩
def adjointProjector (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, productCoeff R (M i j)
theorem bounded_map_automorph (s : IsIntegralAutomorph) {M : Matrix τ υ ℂ} (h : Condition R M) : Condition R (M.map s) := fun i j => height_bound_map s.toRingHom (h i j)
theorem matrix_bound_diagonal [DecidableEq ι] (b : ScaleAtLeast65536 R) {v : ι → A} (h : IsIrreducibleClosed R v) : Condition R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, bounded_zero3 (b2 b)]
theorem height_bound_imaginary_unit (b : ScaleAtLeast65536 R) : flagWeightsSatisfy R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (b2 b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (b2 b (k := 2))), by simp⟩
theorem and_of_imp_of_right {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : MonotoneWithAckermannLowerBound F) (b₀ : ScaleAtLeast65536 R)
include g₀ b₀
theorem mul_le_growth {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (Setup6.segmentProfile b₀ (j := 0) p q).trans (ack_le_ground g₀ R)
theorem poly_matrix_bound_mul [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : adjointProjector R M) (v : adjointProjector R N) : adjointProjector (F R) (M * N) := fun i j =>
  permutation_expansion_mono (poly_bound_sum_monomials (c.trans (ground_le_iterated_scale 8 R)) fun k _ => boundedPoly_mul d (u i k) (v k j) (b2 b₀)) (tensor_pow_iterate_le_growth g₀ b₀ (k := 12))
theorem matrix_bound_sub {M N : Matrix τ υ A} (u : Condition R M) (v : Condition R N) : Condition (F R) (M - N) := fun i j => height_bound_sub g₀ b₀ (u i j) (v i j)
theorem weight_zpow {x : ℂ} (h : flagWeightsSatisfy R x) {k : ℤ} (l : |k| ≤ R) : flagWeightsSatisfy (F R) (x ^ k) := by
  have p : flagWeightsSatisfy (F R) (x ^ k.natAbs) := by
    simpa using height_bound_prod g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact bounded_inv p
variable (ln : BoundedLinearSystemSolutions F)
include ln
theorem huSpec3 [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : Condition R M) (v : IsIrreducibleClosed R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : IsIrreducibleClosed (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem vector_bound_of_separating_maps [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, Condition R (T (Pi.single j 1))) → Condition R (T x) → T y = 0) → y = 0) : IsIrreducibleClosed (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, flagWeightsSatisfy R (l (Pi.single j 1))) ∧ flagWeightsSatisfy R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact huSpec3 g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem rho2 {L : LieLattice2 n} (s : BoxRow R L) {ρ : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (Vec2 n ℂ), (∀ u, IsIrreducibleClosed R u → Condition R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    Condition (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have hrSingle : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have hIterStep : ∀ a j v, IsIrreducibleClosed (F^[a] R) v → Condition (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    height_bound_sum_mul g₀ (large_growth_iterate g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => height_bound_single_one (large_growth_iterate g₀ b a) j _
  refine fun p q => vector_bound_of_separating_maps g₀ (large_growth_iterate g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (mul_le_growth g₀ (exists_model_with_given_periods g₀ b) (s.2.1.trans (self_le_ground g₀ R)) (mul_le_growth g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 hUSpec => ⟨h (r.flip u)
    (fun j => (hIterStep 0 j u u1).mono (up g₀ R 1 4)) (show Condition _ (r _ u) from hrSingle.symm ▸ hUSpec.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (self_le_ground g₀ R)
    have v := fun j => hIterStep 0 j _ (height_bound_single_one b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => matrix_bound_sub g₀ (large_growth_iterate g₀ b 3) (hIterStep 2 j _ (vector_height_bound_lie_bracket g₀ s u1 (height_bound_single_one b k))) (matrix_bound_sub g₀ (large_growth_iterate g₀ b 2)
        (matrix_height_bound_mul g₀ (exists_model_with_given_periods g₀ b) c (hUSpec.mono (self_le_ground g₀ R)) (v j)) (matrix_height_bound_mul g₀ (exists_model_with_given_periods g₀ b) c (v j) (hUSpec.mono (self_le_ground g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, hrSingle, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => bounded_zero3 (b2 (large_growth_iterate g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : TriBits} {K : GaloisTraceDual E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.Frame2 β γ K) (cm : m ≤ R) (sβ : Condition R β)
include f cm sβ
omit ci in
theorem bounded_of_bounded_mul {c : Matrix (Fin m) υ ℂ} (h : ∀ t, Condition R (β.map (K.s t) * c)) : Condition (F R) c := fun i q =>
  huSpec3 g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => bounded_map_automorph _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem bounded_of_galois_conj_bounded {X : IsIntegralAutomorph → Matrix ι ι ℂ} {c : SquareMatrix m ℂ} (q : Q β X c) (s : ∀ σ, Condition R (X σ)) : Condition (F (F R)) c :=
  bounded_of_bounded_mul g₀ (exists_model_with_given_periods g₀ b₀) ln f (cm.trans (self_le_ground g₀ R)) (sβ.mono (self_le_ground g₀ R)) fun t => (q (K.s t)).symm ▸ matrix_height_bound_mul g₀ b₀ ci (s _) (bounded_map_automorph _ sβ)
theorem reduced_of_conj_bounded {X : Matrix ι ι ℂ} {c : SquareMatrix m ℚ} (s : Condition R X) (e : β * hMem8 c = X * β) : ReducedFourVertexData (F (F R)) c := fun i j =>
  bound_of_injective_map (Rat.castHom ℂ) Rat.cast_injective (bounded_of_galois_conj_bounded g₀ b₀ ln ci f cm sβ (Q.embed2 e) (fun σ => bounded_map_automorph σ s) i j)
omit ci in
theorem indicatorWeight : Condition (F R) γ := fun i j => (K.cast_val_of_dvd (.refl ℂ)).elim fun u _ => bound_of_injective_map (K.s u).toRingHom (K.s u).injective
  (bounded_of_bounded_mul g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.exists_model_with_given_periods]; split_ifs; exacts [matrix_bound_diagonal b₀ fun _ => height_bound_one b₀, fun _ _ => bounded_zero3 (b2 b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem degree_le_dim [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.one2, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem exists_bounded_polynomial_transfer (hBlock2 : Condition R γ) (cd : K.d ≤ R) {polyMatrix : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (hEntrySize : ∀ p q, SizeAtMost2 R (polyMatrix p q)) :
    ∃ Ψ : SquareMatrix m (MvPolynomial (Fin m × Fin m) ℚ), adjointProjector (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => polyMatrix.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.leftMem p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.rightMem p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.exists_rat_trace_polynomial ((c * polyMatrix.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := mul_le_growth g₀ b₀ cm cm
    have z : ∀ {y : E}, flagWeightsSatisfy R (y : ℂ) → productCoeff (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      boundedPoly_C (alg_bound_mono (bound_of_injective_map (algebraMap E ℂ) Subtype.val_injective a) (self_le_ground g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : adjointProjector (F^[3] R) (b * x * c) := poly_matrix_bound_mul g₀ (large_growth_iterate g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (poly_matrix_bound_mul g₀ (exists_model_with_given_periods g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => poly_bound_X (b2 (exists_model_with_given_periods g₀ b₀)) _) fun _ _ => permutation_expansion_mono (z (hBlock2 _ _)) (l1 2 one_le_two)
    have s2 : adjointProjector (F^[4] R) (polyMatrix.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact permutation_expansion_mono (boundedPoly_bind (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((mul_le_growth g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (b2 (large_growth_iterate g₀ b₀ 3)) (fun i => s1 i.1 i.2) (permutation_expansion_mono (poly_bound_map _ ⟨(hEntrySize u v).1, fun w =>
          of_int_cast_abs_le (K := ℤ) ((hEntrySize u v).2 w) (b2 b₀)⟩) (l 3))) (tensor_pow_iterate_le_growth g₀ (large_growth_iterate g₀ b₀ 3))
    have hIterSix : adjointProjector (F^[6] R) (c * polyMatrix.map (aeval fun i => (b * x * c) i.1 i.2) * b) := poly_matrix_bound_mul g₀ (large_growth_iterate g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (poly_matrix_bound_mul g₀ (large_growth_iterate g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => permutation_expansion_mono (z (hBlock2 _ _)) (l1 4 (by omega))) s2) fun _ _ => permutation_expansion_mono (z (sβ _ _)) (l1 5 (by omega))
    refine productCoeff_of_map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * polyMatrix.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact permutation_expansion_mono (poly_bound_sum_monomials ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => poly_bound_map _ (hIterSix p q)) (tensor_pow_iterate_le_growth g₀ (large_growth_iterate g₀ b₀ 6))
  convert f.ex (X := fun σ => polyMatrix.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.matrixBlock k σ, f.matrixBlock k τ, map_eq_of_agree_on_field f.leftMem e, map_eq_of_agree_on_field f.rightMem e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.matrixBlock k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (polyMatrix.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = polyMatrix.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => map_aeval_int21 θ _ (polyMatrix p q)]
omit g₀ b₀ ci f cm sβ
theorem reindexRat (h : DominatesIterates F G) (ln : BoundedLinearSystemSolutions F) : BoundedDescendedSections G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, hRepr⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have hRMem : Condition R (LieFrameReduction.totalVariationDistance U) := matrix_bound_diagonal b fun p => by
      split_ifs
      exacts [by simpa using of_int_cast_abs_le (K := ℂ) (c := -1) (by simpa using b2 b (k := 1)) (b2 b), height_bound_one b]
    have tt : LieFrameReduction.totalVariationDistance U * LieFrameReduction.totalVariationDistance U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (large_growth_iterate g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => alg_bound_mono (hRepr j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = hMem8 t *ᵥ Pi.single k 1 from (mulVec_single_one (hMem8 t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact matrix_height_bound_mul g (exists_model_with_given_periods g b) (ci.trans (self_le_ground g R)) (matrix_height_bound_mul g b ci hRMem (hRepr k)) (hRMem.mono (self_le_ground g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ alg_bound_mono (v i) (h.iterate_le_dominating_scale R 3)
  obtain ⟨K, γ, _, _, k⟩ := LieFrameReduction.S.codeBit_closed M
  exact Condition.mono (h.iterate_le_dominating_scale R 2) (reduced_of_conj_bounded g b ln ci k.f cm sβ s e)

end PureShimuraBounds2.LatticeExpressionJoinBound.TorsionRigidity
