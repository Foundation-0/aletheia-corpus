module

public import AbcConjecture.Foundations.Places.Words
import AbcConjecture.Foundations.Places.Torsion.Determinant
import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
variable {A : Arith} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open PP PP.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem cast_one [DecidableEq ι] : intCastMatrix₂ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem cast_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ R (s * t) = intCastMatrix₂ R s * intCastMatrix₂ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem cast_pickMatrix (f : κ → ι) : intCastMatrix₂ R (selectionMatrix₂ ℤ f) = selectionMatrix₂ R f := selectionMatrix_map₂ (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem cast_pickMatrix_transpose (f : κ → ι) : intCastMatrix₂ R (selectionMatrix₂ ℤ f).transpose = (selectionMatrix₂ R f).transpose := by
  rw [← cast_pickMatrix R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem permMatrix_eq_pickMatrix (e : ι ≃ κ) : bijectionMatrix R e = selectionMatrix₂ R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [bijectionMatrix, selectionMatrix₂, h, e.eq_symm_apply]
end Cast
private theorem img_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : img (s * t) S = img s (img t S) := by
  rw [img, cast_mul, ← Sub.map_map]
private theorem tensorDirectSum_eq_inf {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (U : ι → M.Sub Unit) :
    HarderNarasimhan.directSumSub U = Finset.univ.inf fun j => (U j).comap (selectionMatrix₂ K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem pure (S : A.M.Sub ι) : (A.pl ℓ).T.Pure (A.bar ℓ S) := (A.bar_pure ℓ S).1
private theorem bar_mem (S : A.M.Sub ι) : A.bar ℓ S ∈ (A.pl ℓ).T.C ι := (pure ℓ S).1
private theorem bar_le (S : A.M.Sub ι) : A.bar ℓ S ≤ (A.pl ℓ).T.o.pow ι := (pure ℓ S).2.1
theorem bar_top : A.bar ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  PlaceTorsion.eq_of_pure (pure ℓ ⊤) PlaceTorsion.pure_o (bar_le ℓ ⊤) (by
    rw [(A.bar_pure ℓ ⊤).2, PlaceTorsion.rk_o, FiniteLengthSystem.length_top_eq, A.mass, mul_one])
theorem bar_bot : A.bar ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (PlaceTorsion.eq_of_pure PlaceTorsion.pure_bot (pure ℓ ⊥) bot_le (by rw [(A.bar_pure ℓ ⊥).2, PlaceTorsion.rk_bot, FiniteLengthSystem.length_bot₂])).symm
theorem bar_inf (S S' : A.M.Sub ι) : A.bar ℓ (S ⊓ S') = A.bar ℓ S ⊓ A.bar ℓ S' := by
  classical
  simpa only [cast_one, comap_one] using A.bar_comap ℓ 1 S S'
theorem bar_ker (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.bar ℓ (ker t S) = A.bar ℓ S ⊓ PP.Sub.comap t ⊥ := by
  rw [A.bar_comap, bar_bot]
private theorem bar_finset_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.bar ℓ (s.inf fun j => (S j).comap (intCastMatrix₂ ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.bar ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bar_top ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.bar_comap, ih, inf_assoc, inf_comm (s.inf _)]
theorem bar_pi {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.bar ℓ (PP.Sub.pi S : A.M.Sub (ι × J)) = PP.Sub.pi fun j => A.bar ℓ (S j) := by
  have h := bar_finset_inf ℓ Finset.univ (fun j => selectionMatrix₂ ℤ fun i : ι => (i, j)) S
  simp only [cast_pickMatrix, ← pi_eq_inf] at h
  rw [h, inf_eq_right]
  exact fun x hx => mem_pow.2 fun p => mem_pow.1 (bar_le ℓ (S p.2) (mem_pi.1 hx p.2)) p.1
open Classical in
theorem bar_tensorDirectSum (U : ι → A.M.Sub Unit) : A.bar ℓ (HarderNarasimhan.directSumSub U) =
    Finset.univ.inf fun j => (A.bar ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := bar_finset_inf ℓ Finset.univ (fun j : ι => selectionMatrix₂ ℤ fun _ : Unit => j) U
  simp only [cast_pickMatrix] at h
  rw [tensorDirectSum_eq_inf, h]
  refine inf_eq_right.2 fun x hx => mem_pow.2 fun j => ?_
  have := bar_le ℓ (U j) (mem_comap_selectionMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit] at this
theorem bar_img_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.bar ℓ (img t S) = (A.bar ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.bar_map ℓ t S)
  have h' : intCastMatrix₂ ℚ s * intCastMatrix₂ ℚ t = 1 := by rw [← cast_mul, h, cast_one]
  have e : (1 - intCastMatrix₂ ℚ t * intCastMatrix₂ ℚ s) = intCastMatrix₂ ℚ (1 - t * s) := by
    rw [← cast_mul, ← cast_one ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [img, map_split h', map_split h, A.bar_comap, e, ← top_inf_eq (Sub.comap _ ⊥), bar_ker]
  exact inf_le_inf_right _ inf_le_right
theorem rel_piPow_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.bar ℓ S).map t) ((A.pl ℓ).T.pw ϑ ((A.bar ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteLengthSystem.lg (img t S)) := by
  have e := PlaceTorsion.rel_piPow_map_add t (pure ℓ S) (bar_ker ℓ t S ▸ pure ℓ (ker t S)) h
  rw [← bar_ker, (A.bar_pure ℓ S).2, (A.bar_pure ℓ _).2, FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteLengthSystem.length_nonneg₃ _)) (mul_nonneg h (FiniteLengthSystem.length_nonneg₃ _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem rel_map_det [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : img t S = ⊤) :
    A.tauAtE ℓ (p * t) S = A.tauAtE ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (intCastMatrix₂ ℚ p).det := by
    rw [intCastMatrix₂, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : img (p * t) S = ⊤ := by
    rw [img_mul, hS]
    exact Sub.map_top (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.bar ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.bar_map ℓ t S).trans (bar_le ℓ _)
  unfold img at hS hS'
  rw [tauAtE, tauAtE, hS, hS', bar_top, ← Sub.map_map,
    PlaceTorsion.rel_o_map A ℓ hp ((A.pl ℓ).T.map_mem'' t _ (bar_mem ℓ S)) hle, PlaceTorsion.rel_o_det A ℓ hp, add_comm]

theorem tauAtE_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.tauAtE ℓ t S = 0 := 
  (A.pl ℓ).T.rel_of_le (bar_img_split ℓ h S).le
theorem tauAtE_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tauAtE ℓ (s * t) S + (A.pl ℓ).T.rel (A.bar ℓ (ker s (img t S))) ((A.bar ℓ (ker (s * t) S)).map t) =
      A.tauAtE ℓ s (img t S) + A.tauAtE ℓ t S := by
  have hXY : (A.bar ℓ S).map t ≤ A.bar ℓ (img t S) := A.bar_map ℓ t S
  have hK : A.bar ℓ (img t S) ⊓ Sub.comap s ⊥ ⊓ (A.bar ℓ S).map t = (A.bar ℓ S ⊓ Sub.comap (s * t) ⊥).map t := by
    rw [← Sub.comap_comap, map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.tauAtE ℓ (s * t) S = A.tauAtE ℓ s (img t S) +
      (A.pl ℓ).T.rel ((A.bar ℓ (img t S)).map s) (((A.bar ℓ S).map t).map s) := by
    rw [tauAtE, cast_mul, ← Sub.map_map, ← Sub.map_map]
    exact (A.pl ℓ).T.rel_add (Sub.map_mono s hXY) (A.bar_map ℓ s (img t S))
  have h₂ := (A.pl ℓ).T.rel_eq_map_add_ker s hXY
  rw [← (A.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  rw [h₁, bar_ker, bar_ker, add_assoc, ← h₂]
  rfl
theorem tauAtE_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tauAtE ℓ (s * t) S ≤ A.tauAtE ℓ s (img t S) + A.tauAtE ℓ t S := 
  le_self_add.trans (tauAtE_mul ℓ s t S).le
theorem tauAtE_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tauAtE ℓ (q • t) S = A.tauAtE ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteLengthSystem.lg (img t S)) := by
  classical
  have e : intCastMatrix₂ ℚ (q • t) = (q : ℚ) • intCastMatrix₂ ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.map_mem'' t _ (bar_mem ℓ S)
  have e' : (A.bar ℓ S).map (q • t) = (A.pl ℓ).T.pw (padicValInt ℓ q) ((A.bar ℓ S).map t) := by
    rw [← A.ell ℓ _ hC q hq, Sub.map_map, Matrix.smul_mul, Matrix.one_mul]
  rw [tauAtE, e, map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (map_smul_le q t _) (A.bar_map ℓ t S), e', rel_piPow_map ℓ t S (Nat.cast_nonneg _), tauAtE]
theorem tauAtE_fromBlocks_osum {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.tauAtE ℓ (Matrix.fromBlocks t 0 0 t') (subDirectSum S S') = A.tauAtE ℓ t S + A.tauAtE ℓ t' S' := by
  have e : intCastMatrix₂ ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intCastMatrix₂ ℚ t) 0 0 (intCastMatrix₂ ℚ t') := by
    simp [intCastMatrix₂, Matrix.fromBlocks_map]
  rw [tauAtE, e, map_fromBlocks, A.bar_oplus, A.bar_oplus, map_fromBlocks, PreLen.rel_oplus, tauAtE, tauAtE]
theorem tauAtE_perm {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.tauAtE ℓ (t.submatrix f.symm e.symm) (perm e S) = A.tauAtE ℓ t S := by
  classical
  have he : selectionMatrix₂ ℤ e * selectionMatrix₂ ℤ e.symm = 1 := by ext; simp [selectionMatrix_mul₂, selectionMatrix₂, Matrix.one_apply, eq_comm]
  have hf : selectionMatrix₂ ℤ f * selectionMatrix₂ ℤ f.symm = 1 := by ext; simp [selectionMatrix_mul₂, selectionMatrix₂, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * selectionMatrix₂ ℤ e.symm = selectionMatrix₂ ℤ f.symm * t := by
    rw [selectionMatrix_mul₂ f.symm]
    ext; simp [selectionMatrix₂, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : img (t.submatrix f.symm e.symm) (img (selectionMatrix₂ ℤ e.symm) S) = img (selectionMatrix₂ ℤ f.symm) (img t S) := by
    rw [← img_mul, hc, img_mul]
  have h₂ := bar_img_split ℓ he S
  have h₃ := bar_img_split ℓ hf (img t S)
  unfold img at h₁ h₂ h₃
  rw [tauAtE, perm, permMatrix_eq_pickMatrix, ← cast_pickMatrix, h₁, h₂, h₃, Sub.map_map, hc, ← Sub.map_map, PreLen.rel_map_split _ hf,
    tauAtE]
theorem tauAtE_act (g : GG Name) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tauAtE ℓ t ((A.act.hom g).app ι S) = A.tauAtE ℓ t S := by
  rw [tauAtE, ← (A.act.hom g).app_map, ← A.actT_bar, ← A.actT_bar, ← (A.actT ℓ).map g t _ (bar_mem ℓ S),
    (A.actT ℓ).rel g _ (bar_mem ℓ _) _ ((A.pl ℓ).T.map_mem'' t _ (bar_mem ℓ S)), tauAtE]
theorem supDef_eq [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.supDef ℓ S S' = A.tauAt ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (subDirectSum S S') := by
  have e : intCastMatrix₂ ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [intCastMatrix₂, Matrix.fromCols_map, ← intCastMatrix₂, cast_one]
  rw [tauAt, e, map_fromCols, A.bar_oplus, map_fromCols, supDef]
  simp only [Sub.map_one]
theorem tauAt_eq (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.tauAt ℓ t S = (A.tauAtE ℓ t S).toReal := rfl
theorem tauAtE_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.eTotalTorsion t S ≠ ∞) : A.tauAtE ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem toReal_term (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.tauAtE ℓ t S).toReal = Real.log ℓ * A.tauAt ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), tauAt_eq]
theorem tau_eq {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.eTotalTorsion t S ≠ ∞) : A.tau t S = (A.eTotalTorsion t S).toReal := by
  rw [eTotalTorsion, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), tau]
  simp only [toReal_term]
theorem summable_tau {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.eTotalTorsion t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.tauAt ℓ t S := by
  simpa only [toReal_term] using ENNReal.summable_toReal h
theorem torsionENNReal_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.eTotalTorsion (q • t) S = A.eTotalTorsion t S + ENNReal.ofReal (FiniteLengthSystem.lg (img t S) * Real.log |(q : ℝ)|) := by
  have hsum := (hasSum_log_padicValInt q).mul_left (FiniteLengthSystem.lg (img t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ FiniteLengthSystem.lg (img t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (FiniteLengthSystem.length_nonneg₃ _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, eTotalTorsion, eTotalTorsion, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [tauAtE_smul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem red_top : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  FiniteLengthSystem.eq_of_le_of_length_le₂ le_top (by rw [A.reduction_length, FiniteLengthSystem.length_top_eq, FiniteLengthSystem.length_top_eq, A.mass, (A.res P).mass])
theorem red_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (FiniteLengthSystem.eq_of_le_of_length_le₂ bot_le (by rw [A.reduction_length, FiniteLengthSystem.length_bot₂, FiniteLengthSystem.length_bot₂])).symm
private theorem red_map_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (intCastMatrix₂ ℚ t) ≤ S') :
    (A.red P S).map (intCastMatrix₂ _ t) ≤ A.red P S' := (A.red_map P t S).1.trans ((A.red P).monotone h)
theorem red_tensorDirectSum (U : ι → A.M.Sub Unit) : A.red P (HarderNarasimhan.directSumSub U) = HarderNarasimhan.directSumSub fun j => A.red P (U j) := by
  classical
  rw [tensorDirectSum_eq_inf, tensorDirectSum_eq_inf]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_comap_le _ _ (sum_selectionMatrix_unit _ ι) fun j => ?_)
  · rw [← cast_pickMatrix]
    exact map_le_iff_le_comap.1 (red_map_le P (map_le_iff_le_comap.2 (cast_pickMatrix ℚ _ ▸ Finset.inf_le hj)))
  · rw [← cast_pickMatrix_transpose]
    exact red_map_le P (cast_pickMatrix_transpose ℚ _ ▸ map_le_inf_comap U j)
theorem red_pi {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (PP.Sub.pi S : A.M.Sub (ι × J)) = PP.Sub.pi fun j => A.red P (S j) := by
  classical
  rw [pi_eq_inf fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_comap_le _ _ (sum_selectionMatrix_prod _ ι J) fun j => ?_)
  · rw [← cast_pickMatrix, pi_eq_inf]
    exact map_le_iff_le_comap.1 (red_map_le P (map_le_iff_le_comap.2 (cast_pickMatrix ℚ _ ▸ Finset.inf_le hj)))
  · rw [← cast_pickMatrix_transpose]
    exact red_map_le P (cast_pickMatrix_transpose ℚ _ ▸ map_le_pi S j)
theorem red_comap_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.comap (intCastMatrix₂ ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap (intCastMatrix₂ _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_iff_le_comap.1 (red_map_le P (map_le_iff_le_comap.2 inf_le_right)))
theorem red_step (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.tauAtE P t S ≠ ∞) :
    ValLat.d1 (A.red P (img t S)) (X.map (intCastMatrix₂ _ t) : (A.res P).M.Sub κ) +
      ValLat.d1 (A.red P (ker t S)) (X ⊓ PP.Sub.comap (intCastMatrix₂ _ t) ⊥) ≤
    ValLat.d1 (A.red P S) X + 2 * A.tauAt P t S := by
  obtain ⟨hle, hrel⟩ := A.red_map P t S
  have hker : A.red P (ker t S) ≤ A.red P S ⊓ Sub.comap (intCastMatrix₂ _ t) ⊥ := red_bot (ι := κ) P ▸ red_comap_le P t S ⊥
  have h₁ : ValLat.d1 (A.red P (img t S)) ((A.red P S).map (intCastMatrix₂ _ t) : (A.res P).M.Sub κ) ≤ A.tauAt P t S := by
    rw [FiniteLengthSystem.d1_of_le hle, ← FiniteLengthSystem.toReal_rel_of_le hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : ValLat.d1 (A.red P (ker t S)) (A.red P S ⊓ Sub.comap (intCastMatrix₂ _ t) ⊥) =
      ValLat.d1 (A.red P (img t S)) ((A.red P S).map (intCastMatrix₂ _ t) : (A.res P).M.Sub κ) := by
    have e := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) S
    have e' := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ _ t) (A.red P S)
    rw [ValLat.d1_comm, FiniteLengthSystem.d1_of_le hker, FiniteLengthSystem.d1_of_le hle, A.reduction_length, A.reduction_length]
    rw [A.reduction_length] at e'
    linarith
  have h₃ := FiniteLengthSystem.d1_map_add_d1_ker (intCastMatrix₂ _ t) (A.red P S) X
  have h₄ := ValLat.d1_triangle (A.red P (img t S)) ((A.red P S).map (intCastMatrix₂ _ t) : (A.res P).M.Sub κ)
    (X.map (intCastMatrix₂ _ t))
  have h₅ := ValLat.d1_triangle (A.red P (ker t S)) (A.red P S ⊓ Sub.comap (intCastMatrix₂ _ t) ⊥)
    (X ⊓ Sub.comap (intCastMatrix₂ _ t) ⊥)
  linarith

end Arith
end AbcFoundations
