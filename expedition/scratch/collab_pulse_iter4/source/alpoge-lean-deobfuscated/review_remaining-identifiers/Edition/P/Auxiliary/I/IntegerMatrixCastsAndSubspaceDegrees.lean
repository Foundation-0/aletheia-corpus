/- Reading edition
Proves ring-homomorphism and block identities for casting integer matrices to rationals,
clearing denominators, kernel and image manipulations of subspaces, and additivity and
invariance properties of a degree function.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.R.RelativeSizeCalculusDimension
import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace MatrixAndDegreeTheory
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem intMatrixCast_one [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem intMatrixCast_zero : intMatrixCast ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem intMatrixCast_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem intMatrixCast_sub (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem intMatrixCast_smul (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by
  ext
  simp [intMatrixCast]

theorem intMatrixCast_fromCols (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    intMatrixCast ℚ (fromCols t t') = fromCols (intMatrixCast ℚ t) (intMatrixCast ℚ t') := by ext i (j | j) <;> rfl

theorem intMatrixCast_fromRows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    intMatrixCast ℚ (fromRows t t') = fromRows (intMatrixCast ℚ t) (intMatrixCast ℚ t') := by ext (i | i) j <;> rfl

theorem intMatrixCast_block_diag (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    intMatrixCast ℚ (fromBlocks t 0 0 t') = fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
  ext (i | i) (j | j) <;> simp [intMatrixCast]

theorem intMatrixCast_injective : Function.Injective (intMatrixCast ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem denominatorProduct_pos (t : Matrix κ ι ℚ) : 0 < denominatorProduct t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem intMatrixCast_clearDenominators (t : Matrix κ ι ℚ) : intMatrixCast ℚ (clearDenominators t) = (denominatorProduct t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ denominatorProduct t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (denominatorProduct t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [clearDenominators, intMatrixCast, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem exists_int_matrix_multiple (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t :=
    ⟨denominatorProduct t, clearDenominators t, by exact_mod_cast (denominatorProduct_pos t).ne', by rw [intMatrixCast_clearDenominators, Int.cast_natCast]⟩

theorem exists_common_int_matrix_multiple (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t ∧ intMatrixCast ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := exists_int_matrix_multiple t
  obtain ⟨q', u', hq', hu'⟩ := exists_int_matrix_multiple t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [intMatrixCast_smul, hu, hu', smul_smul, mul_comm]

private theorem mem_bot_iff_eq_zero2 {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem sum_elim_eq_zero_iff {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem map_eq_map_of_action_eq {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {t t' : Matrix κ ι R}
    (h : act2 M.W t = act2 M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [val_map, val_map, h])

section Ring
variable {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem action_eq_of_le_ker_sub (h : X ≤ comap2 (t - t') ⊥) {x} (hx : x ∈ X.1) : act2 M.W t x = act2 M.W t' x := by
  exact sub_eq_zero.1 <| (arithmeticAction_sub_apply t t' x).symm.trans <| mem_bot_iff_eq_zero2.1 ((show X.1 ≤ _ from h) hx)

theorem map_eq_of_le_ker_sub (h : X ≤ comap2 (t - t') ⊥) : X.map t = X.map t' := SubmoduleModel.Sub.ext fun y => by
  simp only [mem_map2]
  exact exists_congr fun x => and_congr_right fun hx => by rw [action_eq_of_le_ker_sub h hx]

theorem inf_ker_eq_of_le_ker_sub (h : X ≤ comap2 (t - t') ⊥) : X ⊓ comap2 t ⊥ = X ⊓ comap2 t' ⊥ := SubmoduleModel.Sub.ext fun x => by
  simp only [val_inf, Submodule.mem_inf, mem_comap2, mem_bot_iff_eq_zero2]
  exact and_congr_right fun hx => by rw [action_eq_of_le_ker_sub h hx]

theorem map_snd_inf_ker_fromCols [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.blockSum X' ⊓ comap2 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ comap2 t' (X.map t) := SubmoduleModel.Sub.ext fun y => by
  simp only [mem_map2, val_inf, Submodule.mem_inf, mem_comap2, mem_prod2, mem_bot_iff_eq_zero2, arithmeticAction_fromCols,
    arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show act2 M.W t (-x) + act2 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem inf_ker_fromCols_inf_ker_snd [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.blockSum X' ⊓ comap2 (fromCols t t') ⊥ ⊓ comap2 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap2 t ⊥).blockSum ⊥ := SubmoduleModel.Sub.ext fun z => by
  simp only [val_inf, Submodule.mem_inf, mem_comap2, mem_prod2, mem_bot_iff_eq_zero2, arithmeticAction_fromCols, arithmeticAction_zero_apply,
    arithmeticAction_one_apply, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem blockSum_inf_ker_block_diag (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.blockSum X' ⊓ comap2 (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap2 t ⊥).blockSum (X' ⊓ comap2 t' ⊥) := SubmoduleModel.Sub.ext fun z => by
  simp only [val_inf, Submodule.mem_inf, mem_comap2, mem_prod2, mem_bot_iff_eq_zero2, arithmeticAction_fromBlocks, arithmeticAction_zero_apply,
    add_zero, zero_add, sum_elim_eq_zero_iff]
  exact and_and_and_comm
end Ring

variable {A : ArithmeticModel} {S : A.M.Sub ι}

theorem int_image_eq_map_of_smul {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : mapIntMatrix u S = S.map t := by
  show S.map (intMatrixCast ℚ u) = _
  rw [h]
  refine le_antisymm (map_smul_matrix_le q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using map_smul_matrix_le q⁻¹ (q • t) S

theorem int_kernel_eq_inf_ker_of_smul {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : infKer u S = S ⊓ comap2 t ⊥ := by
  show S ⊓ comap2 (intMatrixCast ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact SubmoduleModel.Sub.ext fun x => by simp only [mem_comap2, mem_bot_iff_eq_zero2, arithmeticAction_smul_apply, smul_eq_zero, hq, false_or]

theorem int_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapIntMatrix (s * t) S = mapIntMatrix s (mapIntMatrix t S) := by
  show S.map (intMatrixCast ℚ (s * t)) = (S.map (intMatrixCast ℚ t)).map (intMatrixCast ℚ s)
  rw [SubmoduleModel.Sub.map_map2, intMatrixCast_mul]

theorem image_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    mapIntMatrix t (infKer (s * t) S) = infKer s (mapIntMatrix t S) := by
  show (S ⊓ comap2 (intMatrixCast ℚ (s * t)) ⊥).map (intMatrixCast ℚ t) = S.map (intMatrixCast ℚ t) ⊓ comap2 (intMatrixCast ℚ s) ⊥
  rw [intMatrixCast_mul, ← comap_comap2, map_inf_comap]

theorem kernel_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : infKer t (infKer (s * t) S) = infKer t S := by
  have h : comap2 (intMatrixCast ℚ t) (⊥ : A.M.Sub κ) ≤ comap2 (intMatrixCast ℚ (s * t)) ⊥ := by
    rw [intMatrixCast_mul, ← SubmoduleModel.Sub.comap_comap2]
    exact SubmoduleModel.Sub.comap_mono2 _ bot_le
  show S ⊓ comap2 (intMatrixCast ℚ (s * t)) ⊥ ⊓ comap2 (intMatrixCast ℚ t) ⊥ = S ⊓ comap2 (intMatrixCast ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem arithmeticAction_permMatrix (e : ι ≃ κ) (x : ι → A.M.W) : act2 A.M.W (equivMatrix ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show equivMatrix ℚ e = selectionMatrix ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, arithmeticAction_selection_apply]
  rfl

theorem mem_reindex {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (equivMatrix ℚ e)).1 ↔ _
  simp only [mem_map2, arithmeticAction_permMatrix]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arithmeticAction_apply, intMatrixCast, projLeft]

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (x : κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [arithmeticAction_apply, intMatrixCast, inclRight]
  | inr j =>
    rw [arithmeticAction_apply, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [intMatrixCast, inclRight, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [intMatrixCast, inclRight]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_restrict_eq {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem kernel_fst_eq_bot_sum_flat (X : A.M.Sub (ι ⊕ κ)) : infKer (projLeft ι κ) X = blockSum2 ⊥ (flat X) := SubmoduleModel.Sub.ext fun x => by
  show x ∈ (X ⊓ comap2 (intMatrixCast ℚ (projLeft ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).blockSum (comap2 (intMatrixCast ℚ (inclRight ι κ)) X)).1
  simp only [val_inf, Submodule.mem_inf, mem_comap2, mem_prod2, mem_bot_iff_eq_zero2, arithmeticAction_fstProjection, arithmeticAction_sndInclusion]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, sum_elim_restrict_eq]

theorem image_inr_eq_bot_sum (X : A.M.Sub κ) : mapIntMatrix (inclRight ι κ) X = blockSum2 ⊥ X := SubmoduleModel.Sub.ext fun y => by
  show y ∈ (X.map (intMatrixCast ℚ (inclRight ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).blockSum X).1
  simp only [mem_map2, arithmeticAction_sndInclusion, mem_prod2, mem_bot_iff_eq_zero2]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, sum_elim_restrict_eq]⟩⟩

theorem map_reindex_submatrix (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (perm_matrix e S).map (t.submatrix f.symm e.symm) = perm_matrix f (S.map t) := by
  show (S.map (equivMatrix ℚ e)).map _ = (S.map t).map (equivMatrix ℚ f)
  rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2]
  refine map_eq_map_of_action_eq (LinearMap.ext fun x => ?_) S
  rw [arithmeticAction_mul_apply, arithmeticAction_mul_apply, arithmeticAction_permMatrix, arithmeticAction_permMatrix, arithmeticAction_submatrix]
  funext k
  simp [Function.comp_def]

theorem inf_ker_reindex_submatrix (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    perm_matrix e S ⊓ comap2 (t.submatrix f.symm e.symm) ⊥ = perm_matrix e (S ⊓ comap2 t ⊥) := SubmoduleModel.Sub.ext fun z => by
  simp only [val_inf, Submodule.mem_inf, mem_reindex, mem_comap2, mem_bot_iff_eq_zero2, arithmeticAction_submatrix, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem dim_perm_matrix (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteRankModel.size2 (perm_matrix e S) = FiniteRankModel.size2 S := by
  have hk : S ⊓ comap2 (equivMatrix ℚ e) ⊥ = ⊥ := SubmoduleModel.Sub.ext fun x => by
    simp only [val_inf, Submodule.mem_inf, mem_comap2, mem_bot_iff_eq_zero2, arithmeticAction_permMatrix]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [FiniteRankModel.dim_eq_map_add_ker (equivMatrix ℚ e) S, hk, FiniteRankModel.dim_bot, add_zero]

variable (d : DegreeTheory A)

private theorem deg_eq_zero_of_bin_entropy_zero {U : A.M.Sub Unit} (h : U ∈ A.basicSubs)
    (h' : Real.binEntropy (FiniteRankModel.size2 U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (generated_of_mem h)) (by simpa [h'] using d.step U h)

theorem deg_eq_of_mem_reindex (e : ι ≃ κ) (hS : A.Generated S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = perm_matrix e S from SubmoduleModel.Sub.ext fun x => by rw [h, mem_reindex]]
  exact d.reindex e S hS

theorem deg_eq_zero_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := SubmoduleModel.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := deg_eq_of_mem_reindex d (Equiv.sumEmpty ι ι) (generated_direct_sum generated_bot generated_bot) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.blockSum _ _ generated_bot generated_bot, ← hS] at h
  linarith

theorem deg_stack (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.Generated (S j)) →
    d.deg (stack S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.Generated (S j)) →
      d.deg (stack S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [deg_eq_of_mem_reindex d ((Equiv.refl ι).prodCongr e) (generated_stack fun a => hS (e a)) fun x => by
        simp only [mem_pi2]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [deg_eq_zero_of_isEmpty]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [deg_eq_of_mem_reindex d e (generated_direct_sum (generated_stack fun a => hS (some a)) (hS none)) fun x => by
        simp only [mem_pi2, mem_prod2, Option.forall]
        exact and_comm,
      d.blockSum _ _ (generated_stack fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem deg_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) : d.deg (LocalModels.productSub U) = ∑ j, d.deg (U j) := by
  rw [deg_eq_of_mem_reindex d (Equiv.punitProd ι) (generated_stack h) fun x => by rw [LocalModels.mem_sigmaTensor_iff, mem_pi2]; rfl,
    deg_stack d ι U h]

theorem deg_bot : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← LocalModels.sigmaTensor_bot (J := ι), deg_sigmaTensor d fun _ => generated_bot]
  exact Finset.sum_eq_zero fun _ _ =>
    deg_eq_zero_of_bin_entropy_zero d (bot_mem_basicSubs A) (by rw [FiniteRankModel.dim_bot, Real.binEntropy_zero])

theorem deg_top : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← LocalModels.sigmaTensor_top (J := ι), deg_sigmaTensor d fun _ => generated_top]
  refine Finset.sum_eq_zero fun _ _ => deg_eq_zero_of_bin_entropy_zero d (top_mem_basicSubs A) ?_
  rw [FiniteRankModel.dim_top, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end MatrixAndDegreeTheory
end AuxiliaryTheory
