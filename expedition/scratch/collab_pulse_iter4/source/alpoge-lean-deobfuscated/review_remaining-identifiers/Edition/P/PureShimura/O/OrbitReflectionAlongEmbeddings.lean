/- Reading edition
Shows the orbit reflection property holds for the identity, is stable under composition
with split injective homomorphisms, and that chain relations follow from chain relations
in all component projections.
-/

import P.PureShimura.C.ChainEquivalenceUnderLieMaps

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : Datum2}

theorem orbit_reflects_id : orbitReflectsAlongEmbedding D D 1 := fun x h h' _ c e _ => by
  rw [ratCastMatrix_one2] at c e
  rw [mul_one, one_mul] at e
  exact ad_injective D.mem e ▸ one_mulVec x ▸ c
theorem orbit_reflects_comp (mem_roots_map_of_eval_eq_zero : rationalEmbeddingSplits) {α β} (r : orbitReflectsAlongEmbedding D G α) (l : IsAdjointIntertwiner G.L H.L β) (i : Function.Injective β.mulVec)
    (f : CoordDual H (LinearMap.range β.mulVecLin)) : orbitReflectsAlongEmbedding D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := mem_roots_map_of_eval_eq_zero G H β l i f
  have l' : IsAdjointIntertwiner G.L H.L (ratMatrixToComplex β) := l.splitting_map ℂ
  have v : ∀ y, γ *ᵥ ratMatrixToComplex β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [ratCastMatrix_mul3] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (cube_of_left_inverse_intertwine u (l' _).symm a) (v _ ▸ chainRelated_map k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, monoElt, ← IsAdjointIntertwiner.monoElt k, show _ *ᵥ ratMatrixToComplex β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem chainRelated_of_components {m : ℕ} {F : Fin m → Datum2} {ι π} (d : IsDirectSumDecomposition D F ι π) {x y : Vec2 D.n ℂ}
    (h : ∀ j, HasBoundedDuplicationModel (monoElt (F j).L ℂ) (ratMatrixToComplex (π j) *ᵥ x) (ratMatrixToComplex (π j) *ᵥ y)) : HasBoundedDuplicationModel (monoElt D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, ratMatrixToComplex (π i) *ᵥ ratMatrixToComplex (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← ratCastMatrix_mul3, d.kernel_iff_of_simple_factors i j e, ratMatrixToComplex, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), HasBoundedDuplicationModel (monoElt D.L ℂ) x (x + ∑ j ∈ s, ratMatrixToComplex (ι j) *ᵥ ratMatrixToComplex (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : Condition D.L (F i).L (ratMatrixToComplex (ι i)) (ratMatrixToComplex (π i)) := (d.scaleChain i).splitting_map ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, ratMatrixToComplex (ι j) *ᵥ ratMatrixToComplex (π j) *ᵥ (y - x) = ratMatrixToComplex (ι i) *ᵥ ratMatrixToComplex (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (ratMatrixToComplex (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (ratMatrixToComplex (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (hasBoundedDuplicationModel_map (ratMatrixToComplex (ι i) *ᵥ · + c) (ratMatrixToComplex (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [monoElt, monoElt, ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_antisymm _ c, ad_mulVec_self, S.ad_intertwine.monoElt]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.arithmeticAction_inv_apply2 c, ← z, ad_zero, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, ratMatrixToComplex (ι j) * ratMatrixToComplex (π j) = 1 := by
    simp only [← ratCastMatrix_mul3]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg ratMatrixToComplex d.sum).trans ratCastMatrix_one2)
  simpa only [sum_inj_proj e, add_sub_cancel] using this .univ

theorem mainTheorem_of_extension (ext : rationalEmbeddingExtension) (sp : LinearGroup.BoundedSymplecticDiagonalization) : subgroupClosureAssembly := fun hc hFixAdvice hOfHasMono hHundredLeLam up _ mem_roots_map_of_eval_eq_zero wittVariables hIsScalarSub D invLambdaPow => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.exists_scaled_trace_projection hc D
  have hInjMulVec : ∀ {G α}, HasCompatibleGaloisLift D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, hUMem⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(hUMem _ invLambdaPow.1.1).2.2 _ invLambdaPow trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, HasCompatibleGaloisLift (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (FrameReduction G E) ∧ IsIrreducibleRational G.L ∧ orbitReflectsAlongEmbedding (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := hFixAdvice _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have hJNeZero : J ≠ 0 := fun z => (a j).2.1 (eq_zero_of_basepoint_eq_zero (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := exists_weight_coord_ne_zero P x' hJNeZero
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, hPhi, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, compatibleLift_of_injective hc (lieHom_of_embedding e1) (injective_of_rank_eq e1.1) x (intMatrix_cast_eq φ ▸ e2) (intMatrix_cast_eq φ ▸ mem_connectedComponentIn e2),
        injective_of_rank_eq e1.1, ⟨singleBlockFrame (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, hasFiniteDegreeSteps_of_frame Q e2,
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ orbit_reflects_comp
          (H := ⟨n, L, _, e2⟩) mem_roots_map_of_eval_eq_zero orbit_reflects_id (lieHom_of_embedding e1) (injective_of_rank_eq e1.1) ⟨sub_range_of_lieHom (lieHom_of_embedding e1), hPhi.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := hIsScalarSub ⟨_, _, J, x'⟩ E r A P cm hJNeZero ((hOfHasMono r A _ P.isActiveSlot.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (symm_and_size_of_equiv h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (symm_and_size_of_equiv h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(symm_and_size_of_equiv h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.lieCenter, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : IsAdjointIntertwiner (F j).L G.L (ratMatrixToComplex α) := IsAdjointIntertwiner.splitting_map ℂ l.lie
    obtain ⟨β, u⟩ := exists_int_lift_of_reduction i
    replace u := (ratCastMatrix_mul3 _ _).symm.trans ((congrArg ratMatrixToComplex u).trans ratCastMatrix_one2)
    obtain rfl := sub_eq_zero.1 (z (h' - ratMatrixToComplex α *ᵥ h) (by rw [ad_sub, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [monoElt, ad_sub, sub_mulVec, show _ *ᵥ b = 0 from w b o, ad_mul_vec_antisymm, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact wittVariables ⟨_, _, J, x'⟩ E r A P t v h (cube_of_left_inverse_intertwine u (l' _).symm g) (cube_of_left_inverse_intertwine u e (chainRelated_preserves_cube_and_trace c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨mem_of_chainRelated_of_invariant d (duplicationModel_symm c), mem_of_chainRelated_of_invariant d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := exists_product_datum G
  obtain ⟨γ, hGamma, g⟩ := d.exists_pow_eval_lower_bound (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := exists_product_datum F
  obtain ⟨γ', g1, g'⟩ := d'.exists_pow_eval_lower_bound (fun j => (a j).2.2.1) b fun j => compatibleLift_of_injective (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [realMatrix_one] using (F j).mem) (by
      rw [realMatrix_one, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := mem_roots_map_of_eval_eq_zero D F₀ γ' g'.lie (hInjMulVec g') ⟨sub_range_of_lieHom g'.lie, fun v _ => sum_inj_proj d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.scaleChain j).consequence_of_common_and_shared, ← Matrix.mul_assoc, ← (d'.scaleChain j).arithmeticAction_inv_apply2,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have hGammaProp : orbitReflectsAlongEmbedding D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ ratMatrixToComplex γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ chainRelated_map k' (chainRelated_of_components d' fun j => ?_)
    have S : Condition G₀.L (G j).L (ratMatrixToComplex (ι j)) (ratMatrixToComplex (ρ j)) := (d.scaleChain j).splitting_map ℂ
    have w : ratMatrixToComplex (ρ j) * ratMatrixToComplex γ = ratMatrixToComplex (α j) * ratMatrixToComplex (π j) := by rw [← ratCastMatrix_mul3, hGamma, ratCastMatrix_mul3]
    have w' : ratMatrixToComplex (α j) *ᵥ ratMatrixToComplex (π j) *ᵥ x = ratMatrixToComplex (ρ j) *ᵥ ratMatrixToComplex γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← ratCastMatrix_mul3, g1]
    refine r j _ _ (ratMatrixToComplex (ρ j) *ᵥ h') (w' ▸ cube_of_left_inverse_intertwine S.one (S.arithmeticAction_inv_apply2 _) q) (w' ▸ chainRelated_map S.consequence_of_common_and_shared c) ?_ fun b o => ?_
    · have := congrArg (ratMatrixToComplex (ρ j) * · * ratMatrixToComplex (τ j)) e
      simp only [← Matrix.mul_assoc, S.consequence_of_common_and_shared h', w] at this
      rwa [Matrix.mul_assoc _ _ (ratMatrixToComplex γ), w, Matrix.mul_assoc (ratMatrixToComplex (α j)), (show IsAdjointIntertwiner D.L (F j).L (ratMatrixToComplex (π j)) from IsAdjointIntertwiner.splitting_map ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← ratCastMatrix_mul3 (π j), t, ratCastMatrix_one2, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, monoElt, ← S.consequence_of_common_and_shared.monoElt, show _ *ᵥ ratMatrixToComplex (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ratMatrixToComplex (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := hHundredLeLam (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := exists_frame_of_quotients cm (fun j => (d.scaleChain j).hom (d.hyPos j)) (fun j x => ⟨_, (d.scaleChain j).stack x⟩) (fun x h y _ => by
    rw [vec_eq_of_projections_eq d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show countable_algebraicClosure_rat (0 : Vec2 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := compatibleLift_comp g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (realMatrix (β * γ) *ᵥ y) ▸ c.mem y u⟩, hInjMulVec c, ⟨y, E, o, w, q, r1, r2, fun ν n1 hNuAux f f1 f2 =>
    sp ν n1 hNuAux f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, orbit_reflects_comp mem_roots_map_of_eval_eq_zero hGammaProp x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      vec_eq_of_projections_eq d.sum fun j => (eq_zero_of_ad_eq_zero (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have hAdIntertwine : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.scaleChain j).arithmeticAction_inv_apply2, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.scaleChain j).ad_intertwine.mul x.lie).monoElt u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((hAdIntertwine v z).trans (by rw [h, ad_zero, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (KernelBound.injective_realCast_of_ker (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((eq_zero_of_basepoint_eq_zero hc (eq_zero_of_ad_eq_zero (G j).mem
    (ext_iff_mulVec.2 fun z => (ad_mulVec_mem_of_generators (W := ⊥) (fun u _ => ?_) z mem_realSpan_top).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.hyPos, ← (d.scaleChain j).stack u, ← realMatrix_mulVec_cast, ← (isLieHom_realCast (d.scaleChain j).consequence_of_common_and_shared).monoElt, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end PureShimura2.HasPairedFlagTransfer.K
