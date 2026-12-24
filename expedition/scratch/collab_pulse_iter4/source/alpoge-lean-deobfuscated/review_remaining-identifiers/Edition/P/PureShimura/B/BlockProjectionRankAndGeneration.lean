/- Reading edition
Computes complement and rank of diagonal block projections, shows Galois conjugation
preserves rank, and proves the prime-to-p torsion generation statement via descended
conjugators swapping blocks.
-/

import P.PureShimura.G.GaloisTwistedRepresentationLemmas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.LieFrameReduction.S
open Matrix Complex PureShimura2.L PureShimura2.LT.M
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2)
open LT.A (IsIntegralAutomorph Place2)
open Top.U (padicVal hqMem3)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : TriBits} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ}
  {z : SquareMatrix m ℝ} {n : IsIntegralAutomorph → ℤ} {K : GaloisTraceDual E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : IsIntegralAutomorph → weights5 ι} {c : SquareMatrix m ℂ}

theorem blockProjection_compl (U : Finset ι) : blockProjectionMatrix Uᶜ = 1 - blockProjectionMatrix U := by
  rw [blockProjectionMatrix, blockProjectionMatrix, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem rank_blockProjection (U : Finset ι) : (blockProjectionMatrix U).rank = U.card := by
  classical
  rw [blockProjectionMatrix, rank_diagonal]; simp
theorem rank_galois_mapMatrix (σ : IsIntegralAutomorph) (Y : weights5 ι) : (matrixRingEquiv σ Y).rank = Y.rank := rank_map σ.toRingHom Y
theorem leftLeaf (k : AlgebraicTermData J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : weights5 ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : SquareMatrix D.n ℝ}
    {A : SquareMatrix m ℝ} (b : ∀ x, ρ (hMem8 t *ᵥ x) * (G * totalVariationDistance U * G') = G * totalVariationDistance U * G' * ρ x) (r : Intertwines β (G * blockProjectionMatrix U * G') e)
    (o : g * realSquareMatrix t = realSquareMatrix t * g ∧ IsUnit A ∧ A * realSquareMatrix a = realSquareMatrix a * A ∧ ∀ j, A * realSquareMatrix (ϱ j) = (∑ l, g l j • realSquareMatrix (ϱ l)) * A) :
    ∃ X X', Q β X (local_rules A) ∧ Q β X' (local_rules A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * matrixRingEquiv σ (G * blockProjectionMatrix U * G') = matrixRingEquiv σ (G * blockProjectionMatrix V * G') * X σ ∧ matrixRingEquiv σ (G * blockProjectionMatrix U * G') * X' σ = X' σ * matrixRingEquiv σ (G * blockProjectionMatrix V * G') := by
  obtain ⟨hOneLeIOne, hThreeLeTwoPowIOne, hOneLeCo, hKMulCoLeAux⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg local_rules (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hThreeLeTwoPowIOne))
  replace hOneLeIOne := congrArg local_rules hOneLeIOne
  replace hOneLeCo := congrArg local_rules hOneLeCo
  simp only [map_mul, map_one, realToComplex_realCast] at u hOneLeIOne hOneLeCo
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, local_rules A * complexRho ϱ x = complexRho ϱ (local_rules g *ᵥ x) * local_rules A := fun x => by
    have := fun j => congrArg local_rules (hKMulCoLeAux j)
    simp only [map_mul, realToComplex_realCast, localRules_sum_eq_complexRho fun l => g l _] at this
    simp only [complexRho, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize local_rules A⁻¹ = B', local_rules A = B at u u' v hOneLeCo
  obtain ⟨X, q⟩ := k.countable_algebraicClosure_rat hOneLeCo
  obtain ⟨X', q'⟩ := k.countable_algebraicClosure_rat (c := B') (by linear_combination (norm := noncomm_ring) u * hMem8 a * B' - B' * hMem8 a * u' - B' * hOneLeCo * B')
  have w : G * totalVariationDistance U * G' = 1 - (G * blockProjectionMatrix U * G' + G * blockProjectionMatrix U * G') := by
    rw [totalVariationDistance_eq, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, matrixRingEquiv σ (G * blockProjectionMatrix U * G') * matrixRingEquiv σ (G * blockProjectionMatrix U * G') = matrixRingEquiv σ (G * blockProjectionMatrix U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, blockProjection_idempotent]
  have hQConjugate : Q β (fun σ => matrixRingEquiv σ (G * blockProjectionMatrix U * G')) (hMem8 e) := Q.embed2 r
  have hQSumImage := Q.one2.sub2 (hQConjugate.add hQConjugate)
  have t2 := k.f.ext (hQSumImage.mul hQSumImage) .one2 fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have hMatrixActionEq := fun x => k.f.ext ((k.realMatrix (hMem8 t *ᵥ x)).mul hQSumImage) (hQSumImage.mul (k.realMatrix x)) fun σ => by
    have := congrArg (matrixRingEquiv σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← galois_comp_ratMatrix_mulVec] at this
  generalize 1 - (hMem8 e + hMem8 e) = T at hQSumImage t2 hMatrixActionEq
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .one2 u σ
  obtain ⟨l, hl⟩ := k.exists_scalar_of_commute (((hQSumImage.mul q').mul hQSumImage).mul q) (fun x => by
    have := hMatrixActionEq (local_rules g *ᵥ x)
    rw [mulVec_mulVec, ← hOneLeIOne, ← mulVec_mulVec] at this
    have s : B' * complexRho ϱ (local_rules g *ᵥ hMem8 t *ᵥ x) = complexRho ϱ (hMem8 t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * complexRho ϱ (hMem8 t *ᵥ x) * B' - B' * complexRho ϱ (local_rules g *ᵥ hMem8 t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * complexRho ϱ (hMem8 t *ᵥ x) = complexRho ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * hMatrixActionEq x * T + t2 * complexRho ϱ x * T - T * complexRho ϱ (hMem8 t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : matrixRingEquiv σ (G * blockProjectionMatrix Uᶜ * G') = 1 - matrixRingEquiv σ (G * blockProjectionMatrix U * G') := by rw [blockProjection_compl, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (matrixRingEquiv σ (G * blockProjectionMatrix V * G')).trace = V.card := fun V => by
    rw [galoisMatrix_trace, trace_mul_cycle, i', one_mul]; simp [blockProjectionMatrix]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : PrimeToPTorsionGeneration := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr hCommute A1 hAtZero r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := codeBit_closed M
  have cm := M.hControl5.1.mem.2.1
  have := cm.1
  have := index_nonempty2 M.hControl5.1
  have i := o.inv.1
  have hDetNeZeroPair : ∀ {Y Y' : weights5 ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace hAtZero : Intertwines β (1 * blockProjectionMatrix (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : Intertwines β (G * blockProjectionMatrix (U 1) * G') (e 1) := by
    rw [Intertwines, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => matrixRingEquiv σ (1 * blockProjectionMatrix (U 0) * 1)) (hMem8 (e 0)) := Q.embed2 hAtZero
  have hQConjugateOne : Q β (fun σ => matrixRingEquiv σ (G * blockProjectionMatrix (U 1) * G')) (hMem8 (e 1)) := Q.embed2 r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (matrixRingEquiv σ (1 * blockProjectionMatrix (U 0) * 1)).rank ≤ (matrixRingEquiv σ (G * blockProjectionMatrix V₁ * G') * matrixRingEquiv σ (1 * blockProjectionMatrix V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, rank_galois_mapMatrix, rank_galois_mapMatrix, one_mul, one_mul, mul_one, mul_one, rank_blockProjection, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (hDetNeZeroPair i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have reindexRat : ∀ c : SquareMatrix m ℚ, c.rank = (hMem8 c).rank := fun c => (rank_map (Rat.castHom ℂ) c).symm
  have rr : ∀ c : SquareMatrix m ℝ, c.rank = (local_rules c).rank := fun c => (rank_map ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (local_rules p))⟩ := k.f.exists_real_descent (X := fun σ => (if Place2 E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show Place2 E σ (.refl ℂ) ↔ Place2 E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show Place2 E (postcomposeConjugation σ) (.refl ℂ) ↔ Place2 E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show postcomposeConjugation σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], star_map_smul_one, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.exists_poly_of_scalar k.pr k.auxWidth qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, dual_apply_sum_mul_eval (p := f) (hf.trans (congrArg (f.aeval ·) (realToComplex_realCast a).symm)), fun d => ?_, localRules_injective ((map_mul local_rules _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [reindexRat, k.f.rank_eq_sum q0, k.f.rank_eq_sum hQConjugateOne, rank_galois_mapMatrix, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (hDetNeZeroPair i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (hDetNeZeroPair i).1, rank_blockProjection, cr.1]
  · rw [reindexRat, reindexRat, complexMatrix_mul, k.f.rank_eq_sum q0, k.f.rank_eq_sum (hQConjugateOne.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.irreducible_minpoly k.al.1 k.pr k.auxWidth).2
  · simpa [Place2] using k.f.inj qp .topPath (d ▸ map_zero local_rules) (.refl ℂ)
  obtain ⟨leftMatrixZero, hLeftZero, a0, -, hFactorZero⟩ := leftLeaf k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact hCommute x) hAtZero (b 0).2
  obtain ⟨leftMatrixOne, hLeftOne, -, a1, hFactorOne⟩ := leftLeaf k i (fun x => by
    have : G' * (ρ (hMem8 (t 1) *ᵥ x) * G) * totalVariationDistance (U 1) = totalVariationDistance (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (hMem8 (t 1) *ᵥ x) * G * totalVariationDistance (U 1) * G' +
      G * totalVariationDistance (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.cast_val_of_dvd (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.cast_val_of_dvd starRingAut
  simp only [rr, map_mul, realToComplex_realCast]
  rw [k.f.rank_eq_sum (q0.mul qp), k.f.rank_eq_sum ((((hQConjugateOne.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if Place2 E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨leftFactorZero, V₀, v0, hLeftFactorZero, -⟩ := hFactorZero (K.s t)
      obtain ⟨leftFactorOne, V₁, v1, -, hRightFactorOne⟩ := hFactorOne (K.s t)
      rw [one_smul, mul_one (matrixRingEquiv _ _), mul_one (_ * matrixRingEquiv _ _), hRightFactorOne, mul_assoc _ (leftMatrixZero _), hLeftFactorZero, ← mul_assoc _ _ (leftMatrixZero _),
        rank_mul_eq_left_of_det_ne_zero _ _ (hDetNeZeroPair leftFactorZero).2, mul_assoc (hLeftOne _), rank_mul_eq_right_of_det_ne_zero _ _ (hDetNeZeroPair leftFactorOne).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.eq_zero_of_zsmul_eq_zero cm).imp (fun y => GaloisTraceDual.huSpec3 fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (GaloisTraceDual.huSpec3 fun x v => (y x v).trans (u₁ x v)))
end PureShimura2.LieFrameReduction.S
