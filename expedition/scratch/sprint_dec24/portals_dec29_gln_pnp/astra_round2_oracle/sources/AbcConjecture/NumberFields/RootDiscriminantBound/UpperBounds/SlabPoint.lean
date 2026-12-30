import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem center_boxSum_center_eq {L : Type*} [RkLat L] (u v : Fil L) :
    u.ctr ⊞₂ v.ctr = (u ⊞₂ v).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

private theorem norm_center_boxSum_smul_indicator_le {A : Host} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    nrm (y ⊞₂ (k : ℝ≥0) • Fil.ind T).ctr ≤ nrm y.ctr + k := by
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have h₁ : nrm (Fil.ind T) ≤ 1 := by
    have h₂ := (Fil.val_le_mass T).trans_eq hm
    rw [← Fil.nrm_ind_sq] at h₂
    nlinarith [nrm_nonneg (Fil.ind T)]
  have h₃ := (Fil.norm_centered_le hm (Fil.ind T)).trans h₁
  rw [← center_boxSum_center_eq, Fil.centering_smul]
  have h₄ : nrm (y.ctr ⊞₂ (k : ℝ≥0) • (Fil.ind T).ctr) ≤
      nrm y.ctr + nrm ((k : ℝ≥0) • (Fil.ind T).ctr) := by
    simpa [HCone.nrm] using HCone.dist_box y.ctr ((k : ℝ≥0) • (Fil.ind T).ctr) 0 0
  rw [nrm_smul, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem slab_error_le {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) (k nx ny : ℝ)
    (hk₁ : K.er 4 ≤ k) (hk₂ : k ≤ 2 * K.er 4) (hnx : nx ≤ K.Q * K.lam) (hny : ny ≤ nx + k) :
    K.er 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.er 60 + k / (K.Q : ℝ) ^ 15 + K.S.tr) + K.er 40 +
      2 * K.er 9 * K.lam + k ^ 2 / 2 + K.er 10 * (2 * nx + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.er 3 := by
  have hlam := hK.lam_pos
  have hk0 : 0 ≤ k := (hK.geomScale_pos 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.er 60 = K.er 49 := hK.pow_mul_geomScale rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.er 19 = K.er 8 := hK.pow_mul_geomScale rfl
  have e3 : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.er 19 := by
    rw [div_le_iff₀ (hK.pow_pos' 15)]
    have : (K.Q : ℝ) ^ 15 * K.er 19 = K.er 4 := hK.pow_mul_geomScale rfl
    linarith
  have e4 : K.lam * K.S.tr ≤ K.er 60 :=
    calc K.lam * K.S.tr ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.er 60 := by rw [Ctx.Nums.geomScale_eq_div_pow]; ring
  have f1 := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.pow_pos' 11).le
  have f3 : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.er 19) = 2 * K.lam * K.er 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.er 60 + k / (K.Q : ℝ) ^ 15 + K.S.tr) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.er 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.tr) := by ring
  have e10 := (hK.geomScale_pos 10).le
  have a1 := mul_le_mul_of_nonneg_left hny e10
  have a2 := mul_le_mul_of_nonneg_left hnx e10
  have q10 : (K.Q : ℝ) * K.er 10 = K.er 9 := hK.Q_mul_geomScale_succ 9
  have a3 : K.er 10 * (K.Q * K.lam) = K.er 9 * K.lam := by rw [← q10]; ring
  have a4 := mul_le_mul_of_nonneg_left hk₂ hk0
  have b1 : 1 / (K.Q : ℝ) ^ 60 ≤ K.er 60 := by
    rw [Ctx.Nums.geomScale_eq_div_pow]; gcongr; exact hK.one_le_lam
  have c1 := mul_le_mul_of_nonneg_left (hK.hundred_mul_geomScale_le (show 3 < 4 by norm_num)) hk0
  have c2 := mul_le_mul_of_nonneg_left (hK.hundred_mul_geomScale_le (show 3 < 10 by norm_num)) hk0
  have c3 := mul_le_mul_of_nonneg_left (hK.hundred_mul_geomScale_le (show 8 < 9 by norm_num)) hlam.le
  have c4 := mul_le_mul_of_nonneg_left (hK.hundred_mul_geomScale_le (show 7 < 8 by norm_num)) hlam.le
  have c5 := mul_le_mul_of_nonneg_left (hK.hundred_mul_geomScale_le (show 7 < 49 by norm_num)) hlam.le
  have c6 := hK.hundred_mul_geomScale_le (show 7 < 40 by norm_num)
  have c7 := hK.hundred_mul_geomScale_le (show 7 < 49 by norm_num)
  have c8 := hK.hundred_mul_geomScale_le (show 7 < 60 by norm_num)
  have c9 : K.er 7 ≤ K.lam * K.er 7 := le_mul_of_one_le_left (hK.geomScale_pos 7).le hK.one_le_lam
  have p1 : K.er 4 * K.er 3 = K.er 7 * K.lam := Ctx.Nums.geomScale_mul_geomScale 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.geomScale_pos 3).le
  have c10 : 0 ≤ K.lam * K.er 7 := mul_nonneg hlam.le (hK.geomScale_pos 7).le
  rw [f4, e1]
  linarith

theorem slabUpperOf : SlabUpperBoundOf := by
  intro hSk hMk hRk hWS hUB A n ι _ _ K dep τ a hK hS V ω p x hω hp hslab hx hsz
  have hM := hMk K hK
  have hR := hRk K hK a.F (K.rows (BlockVariableName dep))
  have hSL := hSk K.S a.F
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.Blk.l β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.Blk.l β))
  generalize V.x 0 (fun β => ω (G.Blk.l β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hTw, hTdeg, hTsh⟩ := hWS a hK hS V x hx hsz
  generalize x.eval V.val = T at hTw hTdeg hTsh ⊢
  obtain ⟨hk₁, hk₂, hk₀, hkρ⟩ := hK.ceil_geomScale_four_bounds
  generalize ⌈K.er 4⌉₊ = k at hk₁ hk₂ hk₀ hkρ
  have hQ10 : 1 ≤ K.Q ^ 10 := hK.nat_one_le_pow 10
  have hmild : K.Mild 1 y := hrp.1
  have hlow : K.S.Low y := hM.mid_low _ (hM.mid 1 y hmild hQ10)
  have hind := hM.ind k T y hTw hTdeg hkρ hmild
  have hlowT : K.S.Low ((k : ℝ≥0) • Fil.ind T) := hM.mid_low _ hind.1
  have hrp' : K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (G.wt dep 0 fun β => ω (G.Blk.l β)) y (K.er 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.geomScale_antitone (by norm_num : 50 ≤ 60)) (by norm_num) hQ10
  obtain ⟨hdist, hb⟩ := hslab y hrp'
  have hπ : 0 ≤ K.π := hK.prob.1.le
  have hμ := hK.mu_nonneg
  have hshy := hSL.mono y _ _ _ (K.er 60) (10 * K.π) K.μ (hR.shaped _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hshT := hSL.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hTsh k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lost ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.mul_pow_le (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.one_le_pow 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.one_le_pow 20) hK.lost.1
    linarith [hK.lost.2.1]
  have hsh := hSL.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hSL.box y _ _ _ _ _ _ hshy hshT hlow hlowT) le_rfl le_rfl hm
  have he0 : 0 ≤ K.er 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.tr :=
    add_nonneg (add_nonneg (hK.geomScale_pos 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hkR : k ≤ K.S.Rm :=
    hkρ.trans ((Nat.le_mul_of_pos_left _ (hK.nat_one_le_pow 200)).trans hK.low.1)
  have hub := hUB K.S.c₀ K.J (K.er 10) _ _ a.q a.Λ p y T K.S.Rm k K.S.laws.twist K.S.one_le hkR hfin
    hlow.2.1 hTw a.vol hp hK.J_pos.le (hK.geomScale_pos 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.Rm : ℝ) * Real.log (2 * K.S.Rm) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.Rm := by exact_mod_cast K.S.one_le
    have hlog : Real.log (2 * K.S.Rm) ≤ 2 * K.S.Rm :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.Rm : ℝ) * Real.log (2 * K.S.Rm) ≤ K.S.c₀ * K.S.Rm * (2 * K.S.Rm) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg K.S.laws.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.Rm : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.mg
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (slab_error_le hK k _ _ hk₁ hk₂ hnx
    (norm_center_boxSum_smul_indicator_le y T k)) hK.J_pos.le
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkpos
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
