module

public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Forms
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace PointEval
open Arith HarderNarasimhan PP.Sub Closed
variable {A : Arith} (ℓ : Nat.Primes)

theorem uniformizerPow_bar_le {z : A.M.F} (hz : A.Fin' z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.pw (j * q) (A.bar ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.pw (R * q) ((A.pl ℓ).joinMap ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Fil.zero_step]
    · rw [Fil.smul_step (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.bar ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.bar_pure ℓ S).1.1
  have lub := ((A.pl ℓ).nuTilde_isLUB _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, uniformizerPow_add _ _ (mem _),
    uniformizerPow_le_uniformizerPow_iff _ ((A.pl ℓ).T.power_mem_aux _ _ (mem _)) ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2)]
  refine le_trans ((uniformizerPow_le_uniformizerPow_iff _ (mem _) (mem _)).2 ((A.bar ℓ).mono step)) ?_
  rwa [A.bar_unit]

theorem map_bar_tensorDirectSum_le {z : A.M.F} (hz : A.Fin' z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.bar ℓ (directSumSub fun j : Fin e => z.step (R - j))).map (evRow (u, u') e) ≤
      (A.pl ℓ).T.pw (R * padicValInt ℓ u) ((A.pl ℓ).joinMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine act_mem (i := ()) fun j => mul_smul_mem (a := u ^ (j : ℕ)) (uniformizerPow_bar_le ℓ hz _ R j ?_) _
  rw [bar_tensorDirectSum] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.bar ℓ (z.step (R - j))).1 :=
    mem_comap_selectionMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.ell ℓ _ (A.bar_pure ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map coord _

variable {k : ℕ} (E : IntegerNodeData A k) {p : ℤ × ℤ}

theorem map_bar_Gam_le (hp : E.Off (qq p)) (v : Fin k) (e : ℕ) :
    (A.bar ℓ (E.Gam e)).map (evRow p e) ≤ (A.pl ℓ).T.pw (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).joinMap ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.Gam e ≤ img (formMat (E.gz v) e) (directSumSub fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [img, intCastMatrix_formMat, ← E.cast]
    exact iInf_le _ v
  refine (map_mono _ ((A.bar ℓ).mono le)).trans ?_
  rw [bar_img_split ℓ (formMat_split (E.one v) e), map_map, evRow_mul_formMat]
  exact map_bar_tensorDirectSum_le ℓ (E.fin v) (u_ne_zero E hp v) _ _ e

theorem le_tauAt (d : Degree A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.Word S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.bar ℓ S).map t ≤ (A.pl ℓ).T.pw ϑ n.pt.1) :
    ϑ * FiniteLengthSystem.lg (img t S) - A.bAt ℓ (img t S) n ≤ A.tauAt ℓ t S := by
  obtain ⟨pure, rk⟩ := A.bar_pure ℓ (img t S)
  have low := idx_le_bSub (φ := 0) pure (uniformizerPow_mem_L ϑ n.pt.2) (h.trans_eq (PP.Sub.pow_unit _).symm)
    (by rw [neg_zero, uniformizerPow_zero pure.1]; exact A.bar_map ℓ t S) (tauAtE_ne_top ℓ (d.summable t S hS))
  have shift := bSub_uniformizerPow pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, idx, (A.pl ℓ).T.rel_of_le (A.bar_map ℓ t S), ENNReal.toReal_zero] at low
  rw [bAt, tauAt]
  linarith

theorem le_tauAt_evRow (d : Degree A) (hp : E.Off (qq p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).mean) * padicValInt ℓ (E.u v p) * FiniteLengthSystem.lg (img (evRow p e) (E.Gam e)) -
      A.bAt ℓ (img (evRow p e) (E.Gam e)) ((A.pl ℓ).nu ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.tauAt ℓ (evRow p e) (E.Gam e) := by
  refine le_tauAt ℓ d (word_Gam _ E.fin e) ((map_bar_Gam_le ℓ E hp v e).trans_eq ?_)
  rw [Place.nu_pt, ← uniformizerPow_add _ _ ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2), Fil.mean_smul, NNReal.coe_natCast]
  congr 1
  ring

theorem abs_gainAt_le (u : ℤ) (y z : A.M.F) :
    |A.gainAt ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (nrm z.ctr * nrm y.ctr) := by
  have h := (A.pl ℓ).abs_b_le y ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z))
  rw [Place.dist_nu_o, Fil.centering_smul, nrm_smul, NNReal.coe_natCast] at h
  rw [gainAt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end PointEval
end AbcFoundations
