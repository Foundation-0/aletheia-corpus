/- Reading edition
Proves a contraction fixed-point principle in adically complete rings and shows that chart
ring homs agreeing on coordinates and modulo p plus a nilpotent ideal coincide, then lifts
gauge data uniquely.
-/

import P.PureShimura.F.FirstOrderDeformationOfFrobeniusMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix Ideal.Quotient
open Transfer4 (WeightedLieData)
variable {n l p m : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : LocalAlgebraicChart n m R}

theorem fix' {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A) (o : ι → A) (h0 : ∀ i, T o i - o i ∈ I)
    (h : ∀ k v v', (∀ i, v i - o i ∈ I) → (∀ i, v' i - o i ∈ I) → (∀ i, v i - v' i ∈ I ^ (k + 1)) →
      ∀ i, T v i - T v' i ∈ I ^ (k + 2)) : ∃! v, (∀ i, v i - o i ∈ I) ∧ T v = v := by
  classical
  have hSelfSubMem : ∀ i, o i - o i ∈ I := fun i => by simp
  have s : ∀ v, (∀ i, v i - o i ∈ I) → ∀ i, T v i - o i ∈ I := fun v e i => by
    simpa using add_mem (Ideal.pow_le_self two_ne_zero (h 0 v o e hSelfSubMem (by simpa using e) i)) (h0 i)
  have s' : ∀ v i, T (if ∀ i, v i - o i ∈ I then v else o) i - o i ∈ I := fun v => s _ (by split_ifs <;> assumption)
  obtain ⟨v, e, u⟩ := perm_apply_eq_of_fixes_torsion I (fun v => T (if ∀ i, v i - o i ∈ I then v else o)) fun k v v' e i => by
    cases k with
    | zero => simpa using sub_mem (s' v i) (s' v' i)
    | succ k =>
      have q : (∀ i, v i - o i ∈ I) ↔ ∀ i, v' i - o i ∈ I := forall_congr' fun i => by
        rw [← sub_add_sub_cancel (v i) (v' i), I.add_mem_iff_right (Ideal.pow_le_self k.succ_ne_zero (e i))]
      by_cases c : ∀ i, v i - o i ∈ I
      · rw [ite_eq_left c, ite_eq_left (q.1 c)]; exact h k v v' c (q.1 c) e i
      · rw [ite_eq_right c, ite_eq_right (mt q.2 c)]; simp
  have m : ∀ i, v i - o i ∈ I := e ▸ s' v
  exact ⟨v, ⟨m, (congrArg T (ite_eq_left m)).symm.trans e⟩, fun w q => u w ((congrArg T (ite_eq_left q.1)).trans q.2)⟩
theorem hom_eq_of_coords_eq_mod_nilpotent (o : a.withinBounds p H μ Λ) (P : TorsionApproximation p A) {N : Ideal A} (nil : IsNilpotent N) {x x' : R →+* A}
    (h : AsympMonotone (Ideal.span {(p : A)} ⊔ N) x x') (e : ∀ i, x' (a.t i) = x (a.t i)) : x' = x := RingHom.ext fun f => by
  have := P.2
  refine sub_eq_zero.1 (PureShimura2.IsPrimrecBoundedIndex.eq_zero_of_mem_all_pow (I := Ideal.span {(p : A)}) fun k => ?_)
  have := PureShimura2.IsPrimrecBoundedIndex.isAdicComplete_of_nilpotent (I := (Ideal.span {(p : A)} ⊔ N).map (mk (Ideal.span {(p : A)} ^ k))) (by
    rw [Ideal.map_sup]
    exact (Commute.all _ _).isNilpotent_add ⟨k, (Ideal.map_pow _ _ _).symm.trans (Ideal.map_quotient_self _)⟩
      (nil.imp fun j e => (Ideal.map_pow _ _ _).symm.trans ((congrArg _ e).trans Ideal.map_bot)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (PureShimura2.IsPrimrecBoundedIndex.EtaleIdentityChart.ext o.intervalProjection2 (x := (mk _).comp x) (x' := (mk _).comp x')
    (Ideal.mem_map_of_mem (mk (Ideal.span {(p : A)} ^ k)) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (p : A))))
    (fun f => Ideal.mem_map_of_mem (mk (Ideal.span {(p : A)} ^ k)) (h f)) fun i => congrArg _ (e i)) f)

theorem change_support_weight_bound {I : Ideal B} (a a' : B) (ε y s : Fin m → B) (h : a - (a' - -∑ i, ε i * y i) + ∑ i, ε i * (y i - -s i) ∈ I) :
    ∑ i, ε i * s i + (a - a') ∈ I := by
  convert h using 1
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring
theorem existsUnique_structuralData_lift_of_isAdicComplete (o : a.withinBounds p H μ Λ) (fb : FrobeniusStructureUniqueAt p H μ Λ a) (E : TaggedIndex H μ B) (J : Ideal B) [IsAdicComplete J B]
    (c : IsAdicComplete (Ideal.span {(p : B)} ⊔ J) B) (P : TorsionApproximation p B) (Q : ∀ r, TorsionApproximation p (B ⧸ J ^ r)) {φ : B →+* B} (L' : Lift p φ)
    (j : ∀ r, J ^ (r + 1) ≤ (J ^ (r + 2)).comap φ) {G k₀ : SquareMatrix n B} (w : HasIndexFactorization p H μ Λ G) {z₀ : R →+* B} (k1_2 : isLatticeAutomorphism H Λ k₀)
    (k2 : isWeightTriangular H μ k₀) (hLower8 : ∀ G₁, IsLiftCompatible p H a φ z₀ G₁ → (G * k₀).map (mk (J ^ 1)) = (k₀.map φ * G₁).map (mk (J ^ 1))) :
    ∃! s : (R →+* B) × SquareMatrix n B, StructuralData p H μ Λ a φ G s.1 s.2 ∧ AsympMonotone J z₀ s.1 ∧ FiniteGrowthAlgebra.EntrywiseCongrMod J s.2 k₀ := by
  obtain ⟨g, g1, rfl⟩ := w
  obtain ⟨e, hsCompat⟩ := o.hsCompat
  have hPMemSup := Ideal.mem_sup_left (T := J) (Ideal.mem_span_singleton_self (p : B))
  have h1 : ∀ τ : Fin m → B, ∃ z : R →+* B, (∀ i, τ i - z₀ (a.t i) ∈ J) → AsympMonotone (Ideal.span {(p : B)} ⊔ J) z₀ z ∧ ∀ i, z (a.t i) = τ i :=
    fun τ => (em _).elim (fun h : ∀ i, τ i - z₀ (a.t i) ∈ J => (o.intervalProjection2 B _ c hPMemSup z₀ τ fun i => Ideal.mem_sup_right (h i)).exists.imp
      fun _ q _ => q) fun h => ⟨z₀, fun q => (h q).elim⟩
  choose z hz using h1
  choose G₁ hG hGEq18 using fun x => (fb B φ x P L').1
  choose g₁ a₁ e₁ using fun x => ((fb B φ x P L').2 _ (hG x)).1
  have hLiftBaseEq : z (z₀ ∘ a.t) = z₀ := (o.intervalProjection2 B _ c hPMemSup z₀ _ fun i => by simp).unique (hz _ fun i => by simp) ⟨fun f => by simp, fun _ => rfl⟩
  have hLiftCongruence : ∀ r τ τ', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ r) →
      ∀ f, z τ f - z τ' f ∈ J ^ r := fun r τ τ' h h' e f => Ideal.Quotient.eq.1 (DFunLike.congr_fun (hom_eq_of_coords_eq_mod_nilpotent o (Q r)
    (N := J.map (mk (J ^ r))) ⟨r, (Ideal.map_pow _ _ _).symm.trans (Ideal.map_quotient_self _)⟩ (x := (mk _).comp (z τ'))
    (x' := (mk _).comp (z τ)) (fun f => by
      have := Ideal.mem_map_of_mem (mk (J ^ r)) (sub_mem ((hz τ h).1 f) ((hz τ' h').1 f))
      rwa [sub_sub_sub_cancel_right, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at this)
    fun i => Ideal.Quotient.eq.2 (by rw [(hz τ h).2, (hz τ' h').2]; exact e i)) f)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ r, B ⧸ J ^ (r + 1) →+* B ⧸ J ^ (r + 2), ∀ r b, ψ r (mk _ b) = mk _ (φ b) :=
    ⟨fun r => Ideal.quotientMap _ φ (j r), fun _ _ => rfl⟩
  have vr : ∀ r τ τ', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ (r + 1)) →
      (g₁ (z τ)).map (mk (J ^ (r + 2))) = (g₁ (z τ') - g₁ (z τ') * ad H.L B (∑ j, (τ j - τ' j) • fun c => z τ' (a.A j c))).map
        (mk (J ^ (r + 2))) := fun r τ τ' h h' e => by
    have le := Ideal.pow_le_pow_right (I := J) (r + 1).le_succ
    have b := fun x => map_of_comp_eq2 (hG x) (mk (J ^ (r + 2))) (ψ := (ψ r).comp (factor le)) (RingHom.ext (hψ r))
    have := eq_sub_mul_ad_of_square_zero_difference o fb (Q _) (fun u => by
      obtain ⟨u, rfl⟩ := mk_surjective u
      exact (congrArg (· - _) (hψ r u)).symm ▸ span_natCast_le_comap (mk _) (L' u)) (fun f f' => eq_zero_iff_mem.2 (Ideal.pow_le_pow_right
        (show r + 2 ≤ r + 1 + (r + 1) by omega) ((pow_add J _ _).ge (Ideal.mul_mem_mul (hLiftCongruence _ τ τ' h h' e f) (hLiftCongruence _ τ τ' h h' e f'))))) (fun i => (hψ r _).trans
          (eq_zero_iff_mem.2 (j r (hLiftCongruence _ τ τ' h h' e _)))) (b (z τ')) (b (z τ))
    rw [e₁, e₁, Matrix.map_mul, Matrix.map_mul, pScaling_map, mul_assoc, ← mul_sub] at this
    rw [pScaling_mul_left_cancel (Q _).1 this, Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← ad_map_ringHom]
    congr 3
    ext c
    simp [(hz τ h).2, (hz τ' h').2]
  obtain ⟨K, hK⟩ : ∃ K : (Fin m → B) → SquareMatrix n B → SquareMatrix n B, ∀ τ k, K τ k = g⁻¹ * scaleByWeightDiffPower p H μ (k.map φ) * g₁ (z τ) := ⟨_, fun _ _ => rfl⟩
  have hRegularMapSpec : ∀ (T : Type) [CommRing T] (q : B →+* T) τ k, IsRegular (p : T) → isWeightTriangular H μ ((k.map φ).map q) →
      ((hCofWeight p H μ B * g * k).map q = (k.map φ * G₁ (z τ)).map q ↔ (K τ k).map q = k.map q) := fun T _ q τ k r f => by
    simp only [hK, e₁, Matrix.map_mul, pScaling_map, shift_map3, inv_map (bounded_det2 g1), ← mul_assoc, (E.map q).mul_index_eq_index_mul_shift f]
    simp only [mul_assoc]
    exact ⟨fun h => by rw [← pScaling_mul_left_cancel r h, nonsing_inv_mul_cancel_left _ _ (bounded_det2 (map_ringHom2 g1 q))],
      fun h => by rw [← h, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 g1 q))]⟩
  have K0 := (hRegularMapSpec _ (mk (J ^ 1)) (z₀ ∘ a.t) k₀ (Q 1).1 (isWeightTriangular_map (isWeightTriangular_map k2 _) _)).1 (hLower8 _ (hLiftBaseEq.symm ▸ hG z₀))
  have vK : ∀ r τ τ' k k', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ (r + 1)) →
      FiniteGrowthAlgebra.EntrywiseCongrMod (J ^ (r + 1)) k k' → (K τ k).map (mk (J ^ (r + 2))) =
        (K τ' k' - K τ' k' * ad H.L B (∑ j, (τ j - τ' j) • fun c => z τ' (a.A j c))).map (mk (J ^ (r + 2))) :=
    fun r τ τ' k k' h h' e e' => by
      rw [hK, hK, mul_assoc _ (g₁ _), ← mul_sub, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul (L := _ * _), Matrix.map_mul (L := g⁻¹),
        vr r τ τ' h h' e, shift_map3, shift_map3, show (k.map φ).map (mk (J ^ (r + 2))) = (k'.map φ).map (mk _) from
          Matrix.ext fun u v => Ideal.Quotient.eq.2 (map_sub φ _ _ ▸ j r (e' u v))]
  have hIdealCongruence : ∀ r (I : Ideal B) τ τ' k k', J ^ (r + 2) ≤ I → (∀ i, τ i - τ' i ∈ I) → (∀ i, τ i - z₀ (a.t i) ∈ J) →
      (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ (r + 1)) → FiniteGrowthAlgebra.EntrywiseCongrMod (J ^ (r + 1)) k k' →
      (K τ k).map (mk I) = (K τ' k').map (mk I) := fun r I τ τ' k k' le i h h' e e' => by
    refine (congrArg (·.map (factor le)) (vK r τ τ' k k' h h' e e')).trans (show Matrix.map _ (mk I) = _ from ?_)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← ad_map_ringHom, show mk I ∘ _ = 0 from funext fun c => eq_zero_iff_mem.2 (by
      rw [Finset.sum_apply]; exact sum_mem fun j _ => I.mul_mem_right _ (i j)), L.ad_zero, mul_zero, sub_zero]
  have K1 : ∀ τ k, (∀ i, τ i - z₀ (a.t i) ∈ J) → FiniteGrowthAlgebra.EntrywiseCongrMod J k k₀ → (K τ k).map (mk J) = k₀.map (mk J) := fun τ k h e =>
    (hIdealCongruence 0 J τ (z₀ ∘ a.t) k k₀ (Ideal.pow_le_self two_ne_zero) h h (fun i => by simp) (by simpa using h) (by simpa using e)).trans
      (congrArg (·.map (factor (Ideal.pow_le_self one_ne_zero))) K0)
  have u := E.isUnit_lift_of_lowerTriangular k1_2 k2
  have d := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin m) B, M = of fun i j => z₀ (a.A i (e j).1) := ⟨_, rfl⟩
  have hDetIsUnit : IsUnit M.det := by
    have := hsCompat.map z₀
    rw [RingHom.map_det] at this
    exact hM ▸ this
  obtain ⟨F, hF⟩ : ∃ F : (Fin m → B) → SquareMatrix n B → Fin m → B, ∀ τ k j,
    F τ k j = (((liftToGenericFiber H μ k₀)⁻¹ * adjointProjector H μ B * K τ k) *ᵥ E.h) (e j).1 := ⟨_, fun _ _ _ => rfl⟩
  have mv : ∀ (I : Ideal B) (N N' : SquareMatrix n B) (v v' : Vec2 n B), N.map (mk I) = N'.map (mk I) → mk I ∘ v = mk I ∘ v' → ∀ U c,
      ((U * N) *ᵥ v) c - ((U * N') *ᵥ v') c ∈ I := fun I N N' v v' e e' U c => Ideal.Quotient.eq.1 (congrFun
    (show mk I ∘ _ = mk I ∘ _ by rw [← map_mulVec_comp3, ← map_mulVec_comp3, Matrix.map_mul, Matrix.map_mul, e, e']) c)
  have hVecMulInvMem : ∀ (I : Ideal B) (v : Fin m → B), (∀ i, v i ∈ I) → ∀ i, (v ᵥ* M⁻¹) i ∈ I := fun I v h i =>
    show ∑ j, v j * M⁻¹ j i ∈ I from sum_mem fun j _ => I.mul_mem_right _ (h j)
  have hUpdateCongruent : ∀ τ k, (∀ i, τ i - z₀ (a.t i) ∈ J) → FiniteGrowthAlgebra.EntrywiseCongrMod J k k₀ → ∀ i, (τ + F τ k ᵥ* M⁻¹) i - z₀ (a.t i) ∈ J := fun τ k h e i => by
    rw [Pi.add_apply, add_sub_right_comm]
    refine add_mem (h i) (hVecMulInvMem J _ (fun j => ?_) i)
    have := mv J _ _ E.h _ (K1 τ k h e) rfl ((liftToGenericFiber H μ k₀)⁻¹ * adjointProjector H μ B)
    simp only [← mulVec_mulVec, E.projector_mulVec_mulVec_h_eq_zero k2, mulVec_zero, Pi.zero_apply, sub_zero, hF] at this ⊢
    exact this _
  have hProjectorProductEqNeg : (liftToGenericFiber H μ k₀)⁻¹ * adjointProjector H μ B * (k₀ * weightDiagonal2 H μ B) = -adjointProjector H μ B := by
    rw [mul_assoc, ← mul_assoc _ k₀, ← (E.lowerTriangular_iff_projector.1 k2).1, ← lift_mul_projector_eq.1, mul_assoc, nonsing_inv_mul_cancel_left _ _ d, weightDiagonal2, adjointProjector,
      diagonal_mul_diagonal, diagonal_neg]
    congr; ext i; split_ifs with c <;> simp [*]
  have hUpdateCongruence : ∀ r τ τ' k k', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → FiniteGrowthAlgebra.EntrywiseCongrMod J k' k₀ →
      (∀ i, τ i - τ' i ∈ J ^ (r + 1)) → FiniteGrowthAlgebra.EntrywiseCongrMod (J ^ (r + 1)) k k' →
      ∀ i, (τ + F τ k ᵥ* M⁻¹) i - (τ' + F τ' k' ᵥ* M⁻¹) i ∈ J ^ (r + 2) := fun r τ τ' k k' h h' c e₀ e' i => by
    rw [← Pi.sub_apply, add_sub_add_comm, ← sub_vecMul, ← vecMul_one (τ - τ'), ← mul_nonsing_inv M hDetIsUnit, ← vecMul_vecMul, ← add_vecMul]
    refine hVecMulInvMem _ _ (fun j => ?_) i
    have t1 := mv _ _ _ E.h _ (vK r τ τ' k k' h h' e₀ e') rfl ((liftToGenericFiber H μ k₀)⁻¹ * adjointProjector H μ B) (e j).1
    have t2 := sum_mem fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_mul (e₀ i) (mv J (K τ' k' * weightDiagonal2 H μ B) (k₀ * weightDiagonal2 H μ B)
      (fun c => z τ' (a.A i c)) (fun c => z₀ (a.A i c)) (by rw [Matrix.map_mul, Matrix.map_mul, K1 τ' k' h' c]) (funext fun c =>
        Ideal.Quotient.eq.2 (by simpa [hLiftBaseEq] using hLiftCongruence 1 τ' (z₀ ∘ a.t) h' (fun i => by simp) (by simpa using h') _))
      ((liftToGenericFiber H μ k₀)⁻¹ * adjointProjector H μ B) (e j).1)
    rw [mul_sub, sub_mulVec, ← mul_assoc, ← mulVec_mulVec E.h _ (ad H.L B _), L.ad_mul_vec_antisymm, E.ad_gradingElement, mulVec_neg, mulVec_mulVec,
      mul_assoc _ (K τ' k'), mulVec_sum] at t1
    rw [hProjectorProductEqNeg, ← pow_succ] at t2
    simp only [Pi.sub_apply, Pi.neg_apply, ← hF, Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, neg_mulVec,
      show ∀ v, (adjointProjector H μ B *ᵥ v) (e j).1 = v (e j).1 from fun v => by simp [adjointProjector, mulVec_diagonal, (e j).2.1]] at t1 t2
    rw [hM]
    exact change_support_weight_bound _ _ _ _ _ (add_mem t1 t2)
  obtain ⟨v, ⟨v1, v2⟩, hFixedPoint⟩ := fix' J (ι := Fin m ⊕ Fin n × Fin n) (fun v => Sum.elim
      (v ∘ .inl + F (v ∘ .inl) (of fun i j => v (.inr (i, j))) ᵥ* M⁻¹) fun x =>
        K (v ∘ .inl + F (v ∘ .inl) (of fun i j => v (.inr (i, j))) ᵥ* M⁻¹) (of fun i j => v (.inr (i, j))) x.1 x.2)
    (Sum.elim (z₀ ∘ a.t) fun x => k₀ x.1 x.2) (by
      have := hUpdateCongruent (z₀ ∘ a.t) k₀ (fun i => by simp) fun _ _ => by simp
      rintro (i | ⟨i, j⟩)
      exacts [this i, Ideal.Quotient.eq.1 (congrFun₂ (K1 _ k₀ this fun _ _ => by simp) i j)]) fun r v v' h h' e => by
    have f := hUpdateCongruence r (v ∘ .inl) (v' ∘ .inl) (of fun i j => v (.inr (i, j))) (of fun i j => v' (.inr (i, j))) (fun i => h (.inl i))
      (fun i => h' (.inl i)) (fun i j => h' (.inr (i, j))) (fun i => e (.inl i)) fun i j => e (.inr (i, j))
    rintro (i | ⟨i, j⟩)
    exacts [f i, Ideal.Quotient.eq.1 (congrFun₂ (hIdealCongruence r _ _ _ _ _ le_rfl f (hUpdateCongruent _ _ (fun i => h (.inl i)) fun i j => h (.inr (i, j)))
      (hUpdateCongruent _ _ (fun i => h' (.inl i)) fun i j => h' (.inr (i, j))) (fun i => Ideal.pow_le_pow_right (r + 1).le_succ (f i))
        fun i j => e (.inr (i, j))) i j)]
  obtain ⟨τ, k, rfl⟩ : ∃ (τ : Fin m → B) (k : SquareMatrix n B), v = Sum.elim τ fun x => k x.1 x.2 :=
    ⟨v ∘ .inl, of fun i j => v (.inr (i, j)), funext fun x => by cases x <;> rfl⟩
  have t0 : ∀ i, τ i - z₀ (a.t i) ∈ J := fun i => v1 (.inl i)
  have c0 : FiniteGrowthAlgebra.EntrywiseCongrMod J k k₀ := fun i j => v1 (.inr (i, j))
  have t1 : τ + F τ k ᵥ* M⁻¹ = τ := funext fun i => congrFun v2 (.inl i)
  have t2 : K (τ + F τ k ᵥ* M⁻¹) k = k := Matrix.ext fun i j => congrFun v2 (.inr (i, j))
  rw [t1] at t2
  have lim : ∀ b, (∀ r, mk (J ^ (r + 1)) b = 0) → b = 0 := fun b h => PureShimura2.IsPrimrecBoundedIndex.eq_zero_of_mem_all_pow (I := J) fun r =>
    Ideal.pow_le_pow_right r.le_succ (eq_zero_iff_mem.1 (h r))
  have hMapEqModJ : k.map (mk (J ^ (0 + 1))) = k₀.map (mk _) := Matrix.ext fun i j => Ideal.Quotient.eq.2 (by simpa using c0 i j)
  have hMapRecurrence : ∀ r, k.map (mk (J ^ (r + 2))) = g⁻¹.map (mk _) * scaleByWeightDiffPower p H μ ((k.map (mk _)).map (ψ r)) * (g₁ (z τ)).map (mk _) := fun r => by
    rw [show (k.map (mk _)).map (ψ r) = (k.map φ).map (mk _) from Matrix.ext fun i j => hψ r _, ← shift_map3, ← Matrix.map_mul,
      ← Matrix.map_mul, ← hK, t2]
  have sp : ∀ r, SubFamily H Λ (k.map (mk (J ^ (r + 1)))) := fun r => by
    induction r with
    | zero => exact hMapEqModJ ▸ (map_ringHom2 k1_2 _).2
    | succ r ih => exact hMapRecurrence r ▸ SubFamily.mul (H := H) (S := Λ) (T := Λ) (U := Λ) (SubFamily.mul (H := H) (S := Λ) (U := Λ) (map_ringHom2 (nonsing_inv g1) _).2
        (shift_preserves_subfamily (ih.map _)) fun _ s _ t => Λ.add_mem s t) (map_ringHom2 (a₁ _) _).2 fun _ s _ t => Λ.add_mem s t
  replace sp : SubFamily H Λ k := fun i j c => by_contra fun q => c (lim _ fun r => by_contra fun y => q (sp r i j y))
  have hProjectedMulVecZero : adjointProjector H μ B *ᵥ k *ᵥ E.h = 0 := by
    have y : (liftToGenericFiber H μ k₀)⁻¹ *ᵥ adjointProjector H μ B *ᵥ k *ᵥ E.h = 0 := funext fun c => by_contra fun q => q (by
      have := congrFun (congrArg (· ᵥ* M) (add_eq_left.1 t1)) (e.symm ⟨c, E.activeKeysBounded_inv_projector k1_2.2 u sp c q⟩)
      rwa [vecMul_vecMul, nonsing_inv_mul _ hDetIsUnit, vecMul_one, zero_vecMul, hF, t2, e.apply_symm_apply, ← mulVec_mulVec,
        ← mulVec_mulVec] at this)
    rw [← one_mulVec (_ *ᵥ _), ← mul_nonsing_inv _ d, ← mulVec_mulVec, y, mulVec_zero]
  have c1 : k.map (mk J) = k₀.map (mk J) := Matrix.ext fun i j => Ideal.Quotient.eq.2 (c0 i j)
  have hAdicSpec := E.isUnit_lift_of_isUnit_mod_jacobson (IsAdicComplete.le_jacobson_bot J) (g := k) (by rw [c1]; exact isUnit_lift_map u _)
  have hQuotientConditions : ∀ r, isLatticeAutomorphism H Λ (k.map (mk (J ^ (r + 1)))) ∧ isWeightTriangular H μ (k.map (mk (J ^ (r + 1)))) := fun r => by
    induction r with
    | zero => exact hMapEqModJ ▸ ⟨map_ringHom2 k1_2 _, isWeightTriangular_map k2 _⟩
    | succ r ih =>
      have E' := E.map (mk (J ^ (r + 2)))
      have : isLatticeAutomorphism H Λ (k.map (mk (J ^ (r + 2)))) := hMapRecurrence r ▸ bounded_mul4 (bounded_mul4 (map_ringHom2 (nonsing_inv g1) _)
        (E'.automorphism_of_shift_conj (Q _).1 (map_ringHom2 ih.1 _) (E'.mul_index_eq_index_mul_shift (isWeightTriangular_map ih.2 _)))) (map_ringHom2 (a₁ _) _)
      exact ⟨this, E'.isWeightTriangular_of_projector_kills this (isUnit_lift_map hAdicSpec _) (by
        rw [← E.comp_eq2 (mk _) E', map_mulVec_comp3, ← projector_map (mk (J ^ (r + 2))), map_mulVec_comp3, hProjectedMulVecZero]; rfl)⟩
  have hMatrixCondition : isWeightTriangular H μ k := fun i j h => lim _ fun r => (hQuotientConditions r).2 i j h
  refine ⟨(z τ, k), ⟨⟨⟨⟨(isUnit_iff_isUnit_det _).2 (det_unit_and_eq_inv_mul_vec (IsAdicComplete.le_jacobson_bot J) (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, c1]; exact bounded_det2 (map_ringHom2 k1_2 _))), fun x => Matrix.ext fun i j =>
      sub_eq_zero.1 (lim _ fun r => ?_)⟩, sp⟩, hMatrixCondition, _, hG _, (hRegularMapSpec B (RingHom.id B) τ k P.1 (isWeightTriangular_map hMatrixCondition φ)).2 t2⟩, fun f => by
        simpa [hLiftBaseEq] using hLiftCongruence 1 τ (z₀ ∘ a.t) t0 (fun i => by simp) (by simpa using t0) f, c0⟩, ?_⟩
  · have := (hQuotientConditions r).1.1.2 (mk _ ∘ x)
    rw [map_mulVec_comp3, ad_map_ringHom, ad_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul] at this
    exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this i j))
  rintro ⟨x, k'⟩ ⟨⟨-, f', G', b, c'⟩, m', c''⟩
  have ex : z (x ∘ a.t) = x := (o.intervalProjection2 B _ c hPMemSup z₀ _ fun i => Ideal.mem_sup_right (m' _)).unique (hz _ fun i => m' _)
    ⟨fun f => Ideal.mem_sup_right (m' f), fun _ => rfl⟩
  have s2 : K (x ∘ a.t) k' = k' := (hRegularMapSpec B (RingHom.id B) _ k' P.1 (isWeightTriangular_map f' φ)).1 (by rw [ex, ← hGEq18 x G' b]; exact c')
  have s1 : x ∘ a.t + F (x ∘ a.t) k' ᵥ* M⁻¹ = x ∘ a.t := by
    rw [show F (x ∘ a.t) k' = 0 from funext fun j => by
      rw [hF, s2, ← mulVec_mulVec, ← mulVec_mulVec, E.projector_mulVec_mulVec_h_eq_zero f', mulVec_zero]; rfl, zero_vecMul, add_zero]
  have := hFixedPoint (Sum.elim (x ∘ a.t) fun y => k' y.1 y.2) ⟨by rintro (i | ⟨i, j⟩); exacts [m' _, c'' i j], funext fun y => by
    rcases y with i | ⟨i, j⟩
    exacts [congrFun s1 i, congrFun₂ ((congrArg (K · k') s1).trans s2) i j]⟩
  exact Prod.ext (ex.symm.trans (congrArg z (funext fun i => congrFun this (.inl i))))
    (Matrix.ext fun i j => congrFun this (.inr (i, j)))

end PureShimura2.LatticeModel.TriBits
