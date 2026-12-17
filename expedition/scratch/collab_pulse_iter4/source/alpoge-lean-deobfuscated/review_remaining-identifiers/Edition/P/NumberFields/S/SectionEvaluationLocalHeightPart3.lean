/- Reading edition
Uses Frobenius lifts, shift stability and containment of truncated sections in jets to
bound evaluation height below by a corrected truncated pairing.
-/

import P.NumberFields.L.LocalSectionAndFiberPairingBoundsPart3

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace SectionEvalLocalHeightLowerBound
open SubmoduleModel SubmoduleModel.Sub Closed2 LocalModels EvaluationDefects

variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_frobenius_lift2 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.placeImage ℓ S).map t ≤ A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) := by
  have h := A.B.op_sub ℓ (intMatrixCast (𝓞 A.F) t) S
  rwa [A.B.op_intMatrix, show toFieldMatrix (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t by ext k i; simp [toFieldMatrix, intMatrixCast]] at h

theorem lift_top2 : A.B.placeImage ℓ (⊤ : A.M.Sub ι) = (A.bracket2 ℓ).T.o.pow ι :=
  SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq (A.B.pure2 ℓ ⊤).1 SubmoduleGrowthTheory.saturated_origin_pow_growth_rate (A.B.pure2 ℓ ⊤).1.2.1 (by
    rw [(A.B.pure2 ℓ ⊤).2, SubmoduleGrowthTheory.growth_rate_base_pow, FiniteRankModel.dim_top, A.mass2, mul_one])

theorem frobenius_lift_inf_comap {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.placeImage ℓ (s.inf fun j => (S j).comap2 (intMatrixCast A.F (t j))) =
      (A.bracket2 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.placeImage ℓ (S j)).comap2 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_top2 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.frobeniusLift_comap, ih, inf_assoc, inf_comm (s.inf _)]

open Classical in
theorem lift_sigmaTensor (U : ι → A.M.Sub Unit) : A.B.placeImage ℓ (LocalModels.productSub U) =
    Finset.univ.inf fun j => (A.B.placeImage ℓ (U j)).comap2 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := frobenius_lift_inf_comap A ℓ Finset.univ (fun j : ι => coordinateMatrix ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, intMatrixCast A.F (coordinateMatrix ℤ fun _ : Unit => j) = coordinateMatrix A.F fun _ : Unit => j from
    fun j => coordinateMatrix_map (Int.castRingHom A.F) _] at h
  rw [show LocalModels.productSub U = Finset.univ.inf fun j => (U j).comap2 (coordinateMatrix A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => mem_step_iff_fixed.2 fun j => ?_
  have := (A.B.pure2 ℓ (U j)).1.2.1 (mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit] at this

theorem extendedLocalDefect_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalMapDefect t S ≠ ∞) : A.B.localMapDefect ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem cast_ev (u : ℤ) (e : ℕ) : intMatrixCast A.F (ev u e) = evalRow ((u : A.F), 1) e := by
  ext k i
  simp [evalRow]

theorem cast_shift (n : ℕ) : intMatrixCast A.F (shift n) = multMatrix X n n := by
  ext r i
  simp [mult_matrix_X_apply]

theorem cast_trunc (n e : ℕ) : intMatrixCast A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem eval_rel_le_sectionMassDefect (Γ : A.M.Sub (Fin e))
    (hlg : FiniteRankModel.size2 (Γ.map (intMatrixCast A.F (ev u e))) = FiniteRankModel.size2 (Γ.map (intMatrixCast A.F (ev 0 e)))) (n : ℕ) :
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (Γ.map (intMatrixCast A.F (ev u e)))) ((A.B.placeImage ℓ Γ).map (ev u e) ⊔
      (A.bracket2 ℓ).T.scale2 (n * padicValInt ℓ u) (A.B.placeImage ℓ (Γ.map (intMatrixCast A.F (ev u e))))) ≤
      n * A.B.localMapDefect ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.pure2 ℓ Γ).1
  refine (rel_scaled_nat_mul_le (A.B.pure2 ℓ _).1.1 ((A.bracket2 ℓ).T.mapMem _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_eq_of_sup_scaled_eq (A.B.pure2 ℓ _).1 (A.B.pure2 ℓ (Γ.map (intMatrixCast A.F (ev 0 e)))).1
    (by rw [(A.B.pure2 ℓ _).2, (A.B.pure2 ℓ _).2, hlg]) (map_frobenius_lift2 A ℓ _ Γ) (map_frobenius_lift2 A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_sup_of_entrywise_dvd_sub (A.B.shiftOverlap ℓ) hu (dvd_ev_sub_ev_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_of_entrywise_dvd_sub (A.B.shiftOverlap ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_ev_sub_ev_zero u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.bracket2 ℓ).T.rel_anti_right _ le_sup_left

theorem map_ev_le_of_trunc_le {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hIndexJ : Γ.map (intMatrixCast A.F (trunc ℤ n e)) ≤ H) :
    (A.B.placeImage ℓ Γ).map (ev u e) ≤ (A.B.placeImage ℓ H).map (ev u n) ⊔
      (A.bracket2 ℓ).T.scale2 (n * padicValInt ℓ u) ((A.bracket2 ℓ).T.o.pow Unit) := by
  rw [← padic_val_int_pow_real]
  refine (map_le_sup_of_entrywise_dvd_sub (A.B.shiftOverlap ℓ) (pow_ne_zero n hu) (pow_dvd_ev_sub_ev_mul_trunc u n)
    (A.B.pure2 ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.map_map2]
  exact map_mono2 _ ((map_frobenius_lift2 A ℓ _ Γ).trans ((A.B.placeImage ℓ).mono hIndexJ))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.bracket2 ℓ).T.Sub Unit}
  (hIdealNeZero : ∀ i : ℕ, (A.bracket2 ℓ).T.scale2 (i * padicValInt ℓ u) (A.B.placeImage ℓ (U i)) ≤ 𝔫)
include mono top hIdealNeZero

theorem eval_rel_bound_of_shift_stable {H : A.M.Sub (Fin n)} (hN : H.map (intMatrixCast A.F (shift n)) ≤ H) :
    (A.bracket2 ℓ).T.rel ((A.B.placeImage ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 (M := A.M) (H ⊓ productSub fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ productSub fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, sigmaTensor_top, inf_top_eq]
  have low : (A.bracket2 ℓ).T.scale2 (padicValInt ℓ (u ^ n)) ((A.bracket2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_int_pow_real, ← lift_top2 A ℓ, ← top]
    exact hIdealNeZero n
  have h := rel_chain_le_growth_increment (H := fun i => A.B.placeImage ℓ (F i)) (Z := 𝔫.comap2 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.B.pure2 ℓ _).1)
    (fun i => (A.B.placeImage ℓ).mono (inf_le_inf_left H (sigmaTensor_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.pure2 ℓ _).2, (A.B.pure2 ℓ _).2, last, ← MeasuredSystem.rel_map_eq_rel_comap] at h
  · refine ((A.B.placeImage ℓ).mono inf_le_right).trans (map_le_iff_le_comap2.1 ?_)
    rw [lift_sigmaTensor]
    refine map_inf_comap_le_of_column_maps_le _ _ fun j => ?_
    rw [ev_apply, A.B.shiftOverlap ℓ _ (A.B.pure2 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_real]
    exact hIdealNeZero j
  · have pure := (A.B.pure2 ℓ (F (i + 1))).1
    rw [← A.B.shiftOverlap ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le_sup _ _ _).trans (sup_le_sup ((map_frobenius_lift2 A ℓ _ _).trans ((A.B.placeImage ℓ).mono ?_)) (map_le_iff_le_comap2.1 ?_))
    · refine (map_inf_le2 _ _ _).trans (inf_le_inf hN ?_)
      rw [cast_shift]
      exact map_shift_sigma_tensor_le U n i
    · rw [Sub.map_map2]
      refine (map_le_sup_of_entrywise_dvd_sub (A.B.shiftOverlap ℓ) (pow_ne_zero n hu) (pow_dvd_ev_mul_scalar_sub_shift u) pure.2.1).trans ?_
      rwa [map_zero2, bot_sup_eq]

theorem lifted_eval_rel_bound_of_trunc_le {Γ : A.M.Sub (Fin e)}
    (hlg : FiniteRankModel.size2 (Γ.map (intMatrixCast A.F (ev u e))) = FiniteRankModel.size2 (Γ.map (intMatrixCast A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (hIndexJ : Γ.map (intMatrixCast A.F (trunc ℤ n e)) ≤ H) (hN : H.map (intMatrixCast A.F (shift n)) ≤ H) :
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (Γ.map (intMatrixCast A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 (M := A.M) (H ⊓ productSub fun j : Fin n => U j)) ≤
      n * A.B.localMapDefect ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteRankModel.size2 H) := by
  have low : (A.bracket2 ℓ).T.scale2 (n * padicValInt ℓ u) ((A.bracket2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← lift_top2 A ℓ, ← top]
    exact hIdealNeZero n
  have pure := (A.B.pure2 ℓ (Γ.map (intMatrixCast A.F (ev u e)))).1
  have mid : (A.B.placeImage ℓ Γ).map (ev u e) ⊔
      (A.bracket2 ℓ).T.scale2 (n * padicValInt ℓ u) (A.B.placeImage ℓ (Γ.map (intMatrixCast A.F (ev u e)))) ≤
      (A.bracket2 ℓ).T.scale2 (n * padicValInt ℓ u) ((A.bracket2 ℓ).T.o.pow Unit) ⊔ (A.B.placeImage ℓ H).map (ev u n) :=
    sup_le ((map_ev_le_of_trunc_le hu hIndexJ).trans_eq (sup_comm _ _))
      (((shift_le_shift_iff _ pure.1 base_pow_mem_closed).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.bracket2 ℓ).T.rel_mono_left mid 𝔫
  rw [MeasuredSystem.rel_sup_eq_right_of_le _ low] at h₂
  refine (add_le_add (((A.bracket2 ℓ).T.rel_triangle _ _ 𝔫).trans
    (add_le_add (eval_rel_le_sectionMassDefect hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (eval_rel_bound_of_shift_stable hu mono top hIdealNeZero hN)

omit hu mono top hIdealNeZero

variable {k : ℕ} (E : A.B.IntegralSupportData k)

theorem generated_sections_of_finite_basic (e : ℕ) : A.B.toEquivariantModel.Generated (E.sectionSubmodule e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem trunc_sections_le_jets (e n : ℕ) : (E.sectionSubmodule e).map (intMatrixCast A.F (trunc ℤ n e)) ≤ (E.generatedFamily e).jets 1 n := by
  refine le_iSup_of_le e ?_
  rw [symPowMatrix_one, comap_one, cast_trunc]
  exact map_mono2 _ (E.sections_le_saturatedFamily le_rfl)

theorem dim_eval_eq_dimensionIncrement {u : ℤ} (h : E.IsAdapted ((u : A.F), 1)) (e : ℕ) :
    FiniteRankModel.size2 ((E.sectionSubmodule e).map (intMatrixCast A.F (ev u e))) = E.rho2 e := by
  rw [cast_ev]
  exact E.dim_eval_eq_dimensionIncrement h e

end SectionEvalLocalHeightLowerBound

open SectionEvalLocalHeightLowerBound EvaluationDefects LocalModels in
theorem section_eval_local_height_lower_bound : SectionEvalLocalHeightLowerBound := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := SectionEvalLocalHeightLowerBound.lifted_eval_rel_bound_of_trunc_le (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.bracket2 ℓ).T.scale2 (R * (padicValInt ℓ u : ℝ≥0)) ((A.bracket2 ℓ).lubMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.embeddingEq]; exact scaled_step_lift_le_scaled_point (A.bracket2 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sectionSubmodule e) (by rw [SectionEvalLocalHeightLowerBound.dim_eval_eq_dimensionIncrement E hoff, SectionEvalLocalHeightLowerBound.dim_eval_eq_dimensionIncrement E (by exact_mod_cast h₀)])
    (SectionEvalLocalHeightLowerBound.trunc_sections_le_jets E e _)
    (by rw [SectionEvalLocalHeightLowerBound.cast_shift]; exact (E.generatedFamily e).map_poly_jets_le det _ _)
  have hSummableAux := SectionEvalLocalHeightLowerBound.extendedLocalDefect_ne_top A ℓ (A.dg.summable (ev 0 e) _ (SectionEvalLocalHeightLowerBound.generated_sections_of_finite_basic E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FiniteRankModel.size2 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg S)
  have hSumNeTop := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hSummableAux,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteRankModel.size2 ((E.generatedFamily e).jets 1 (2 * R)))⟩
  have hToRealLe := ENNReal.toReal_mono hSumNeTop key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hSumNeTop (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 hSumNeTop).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, SaturatedFamily.val_jet _ det,
    E.growthRate_generatedFamily] at hToRealLe
  have low := first_moment_rel_le_height (A.bracket2 ℓ) (A.B.pure2 ℓ ((E.sectionSubmodule e).map (intMatrixCast A.F (ev u e)))).1 z (padicValInt ℓ u) R
  rw [(A.B.pure2 ℓ _).2, SectionEvalLocalHeightLowerBound.dim_eval_eq_dimensionIncrement E hoff] at low
  rw [SaturatedFamily.truncatedLocalPairing, jetStepSpace, E.growthRate_generatedFamily, ArithmeticModel2.localHeight]
  push_cast at hToRealLe low
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
