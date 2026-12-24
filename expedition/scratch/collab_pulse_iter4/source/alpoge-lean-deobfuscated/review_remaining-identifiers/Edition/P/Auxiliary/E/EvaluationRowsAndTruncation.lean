/- Reading edition
Studies integer evaluation rows of powers, shift and truncation matrices, proving
divisibility by powers of the evaluation point and converting this into p-adic
relative-rank estimates for Frobenius-lifted submodules.
-/

module
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.T.TwistedRelativeRankIdentities

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub Closed2 LocalModels ArithmeticModel

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := evalRow (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := multMatrix X n n

theorem ev_apply (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [evalRow]
theorem mult_matrix_X_apply {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    multMatrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [multMatrix, ← pow_succ', coeff_X_pow]
theorem cast_ev (u : ℤ) (e : ℕ) : intMatrixCast ℚ (ev u e) = evalRow ((u : ℚ), 1) e := by
  ext k i
  simp [intMatrixCast, evalRow]
theorem cast_shift (n : ℕ) : intMatrixCast ℚ (shift n) = multMatrix X n n := by
  ext r i
  simp [intMatrixCast, mult_matrix_X_apply, apply_ite]
theorem cast_trunc (n e : ℕ) : intMatrixCast ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [intMatrixCast, trunc, apply_ite]
private theorem pow_dvd_pow_sub_truncated_sum2 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem dvd_ev_sub_ev_zero (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [evalRow] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem pow_dvd_ev_sub_ev_mul_trunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert pow_dvd_pow_sub_truncated_sum2 u n i using 2
  · simp [evalRow]
  · simp [evalRow, Matrix.mul_apply, trunc]
theorem pow_dvd_ev_mul_scalar_sub_shift (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert pow_dvd_pow_sub_truncated_sum2 u n (i + 1) using 1
  simp [evalRow, Matrix.mul_apply, mult_matrix_X_apply, mul_sub, pow_succ, Matrix.intCast_apply]
theorem map_inf_comap_le_of_column_maps_le {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).comap2 (coordinateMatrix R fun _ : Unit => j)).map c ≤ Z := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  have hsum : act2 M.W c x = ∑ j, act2 M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [arithmeticAction_apply, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => SubmoduleModel.Sub.le_iff_pointwise.1 (h j) (SubmoduleModel.Sub.mem_map2.2
    ⟨_, SubmoduleModel.Sub.mem_comap_coordinateMatrix.1 (SubmoduleModel.Sub.mem_finset_inf.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem map_shift_sigma_tensor_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (productSub fun j : Fin n => U (j + (i + 1))).map (multMatrix X n n) ≤
      productSub fun j : Fin n => U (j + i) := by
  rw [SubmoduleModel.Sub.le_iff_mem]
  rintro _ ⟨x, hx, rfl⟩
  refine (LocalModels.mem_sigmaTensor_iff _ _).2 fun j => ?_
  simp only [arithmeticAction_apply, mult_matrix_X_apply, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (LocalModels.mem_sigmaTensor_iff _ x).1 hx ⟨r, by omega⟩

variable {A : ArithmeticModel} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_real (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem eval_rel_le_sectionMassDefect (Γ : A.M.Sub (Fin e))
    (hlg : FiniteRankModel.size2 (mapIntMatrix (ev u e) Γ) = FiniteRankModel.size2 (mapIntMatrix (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.placeImage ℓ (mapIntMatrix (ev u e) Γ)) ((A.placeImage ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) (A.placeImage ℓ (mapIntMatrix (ev u e) Γ))) ≤
      n * A.localMapDefect ℓ (ev 0 e) Γ := by
  have hΓ := (A.pure2 ℓ Γ).1
  have hI := A.pure2 ℓ (mapIntMatrix (ev u e) Γ)
  have h0 := A.pure2 ℓ (mapIntMatrix (ev 0 e) Γ)
  refine (rel_scaled_nat_mul_le hI.1.1 ((A.pl ℓ).T.mapMem _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [rel_eq_of_sup_scaled_eq hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.map_frobenius_lift2 ℓ _ _) (A.map_frobenius_lift2 ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) hu (dvd_ev_sub_ev_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_ev_sub_ev_zero u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact MeasuredSystem.rel_anti_right _ _ le_sup_left
theorem map_ev_le_of_trunc_le {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hIndexJ : mapIntMatrix (trunc ℤ n e) Γ ≤ H) :
    (A.placeImage ℓ Γ).map (ev u e) ≤ (A.placeImage ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) (pow_ne_zero n hu) (pow_dvd_ev_sub_ev_mul_trunc u n)
    (A.pure2 ℓ Γ).1.2.1
  rw [padic_val_int_pow_real, ← SubmoduleModel.Sub.map_map2] at h
  exact h.trans (sup_le_sup_right (SubmoduleModel.Sub.map_mono2 _
    ((A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone hIndexJ))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (hIdealNeZero : ∀ i : ℕ, (A.pl ℓ).T.scale2 (i * padicValInt ℓ u) (A.placeImage ℓ (U i)) ≤ 𝔫)
include mono top hIdealNeZero
theorem eval_rel_bound_of_shift_stable {H : A.M.Sub (Fin n)} (hN : mapIntMatrix (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.placeImage ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 (M := A.M) (H ⊓ productSub fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ productSub fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, LocalModels.sigmaTensor_top]
  have h₀ : A.placeImage ℓ (F 0) ≤ 𝔫.comap2 (ev u n) := by
    rw [← SubmoduleModel.Sub.map_le_iff_le_comap3]
    refine (SubmoduleModel.Sub.map_mono2 _ ((A.placeImage ℓ).monotone inf_le_right)).trans ?_
    rw [lift_sigmaTensor]
    refine map_inf_comap_le_of_column_maps_le _ _ fun j => ?_
    rw [ev_apply, A.shiftOverlap ℓ _ (A.pure2 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_real]
    exact hIdealNeZero j
  have hValuationTensorLe (i : ℕ) : (A.pl ℓ).T.scale2 (padicValInt ℓ u) (A.placeImage ℓ (F (i + 1))) ≤
      A.placeImage ℓ (F i) ⊔ 𝔫.comap2 (ev u n) := by
    rw [← A.shiftOverlap ℓ _ (A.pure2 ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (map_add_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone ?_)
      rw [cast_shift]
      refine (SubmoduleModel.Sub.map_inf_le2 _ _ _).trans (inf_le_inf ?_ (map_shift_sigma_tensor_le U n i))
      simpa only [mapIntMatrix, cast_shift] using hN
    ·
      rw [← SubmoduleModel.Sub.map_le_iff_le_comap3, SubmoduleModel.Sub.map_map2]
      refine (map_le_sup_of_entrywise_dvd_sub (A.place_tree_compatible ℓ) (pow_ne_zero n hu) (t' := 0)
        (pow_dvd_ev_mul_scalar_sub_shift u) (A.pure2 ℓ _).1.2.1).trans ?_
      rw [SubmoduleModel.Sub.map_zero2, bot_sup_eq, padic_val_int_pow_real]
      simpa only [top, ArithmeticModel.lift_top2] using hIdealNeZero n
  have key := rel_chain_le_growth_increment (H := fun i => A.placeImage ℓ (F i)) (fun i => (A.pure2 ℓ _).1)
    (fun i => (A.placeImage ℓ).monotone (inf_le_inf_left H (LocalModels.sigmaTensor_mono fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) hValuationTensorLe n
  simp only [hFn, (A.pure2 ℓ _).2] at key
  rwa [MeasuredSystem.rel_map_eq_rel_comap]
theorem lifted_eval_rel_bound_of_trunc_le {Γ : A.M.Sub (Fin e)}
    (hlg : FiniteRankModel.size2 (mapIntMatrix (ev u e) Γ) = FiniteRankModel.size2 (mapIntMatrix (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (hIndexJ : mapIntMatrix (trunc ℤ n e) Γ ≤ H) (hN : mapIntMatrix (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.placeImage ℓ (mapIntMatrix (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 (M := A.M) (H ⊓ productSub fun j : Fin n => U j)) ≤
      n * A.localMapDefect ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 H) := by
  have hI := A.pure2 ℓ (mapIntMatrix (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.placeImage ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale2 (n * padicValInt ℓ u) (A.placeImage ℓ (mapIntMatrix (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.placeImage ℓ H).map (ev u n)) 𝔫 := by
    refine (MeasuredSystem.rel_mono_left _ (sup_le ((map_ev_le_of_trunc_le ℓ hu hIndexJ).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((Closed2.shift_le_shift_iff _ hI.1.1 Closed2.base_pow_mem_closed).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, MeasuredSystem.rel_sup_eq_right_of_le _ (by simpa only [top, ArithmeticModel.lift_top2] using hIdealNeZero n)]
  refine le_trans ?_ (add_le_add (eval_rel_le_sectionMassDefect ℓ hu Γ hlg n) (eval_rel_bound_of_shift_stable ℓ hu mono top hIdealNeZero hN))
  rw [← add_assoc]
  gcongr
  exact (MeasuredSystem.rel_triangle _ _ _ _).trans (add_le_add le_rfl hrel)

end AuxiliaryTheory.EvaluationDefects
