import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.DivisionPolyDescent

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def PtAdd : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : Pt W), fr.pt (P + Q) = fr.pt P + fr.pt Q

variable {K : Type} [Field K] [CharZero K]

local notation "Kb" => AlgebraicClosure K

theorem leg_map {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) :
    (Leg l).toAffine.map (σ : Kb →+* Kb) = Leg l := by
  ext <;> simp [Leg, a2, hl]

theorem legendre_nonsingular_map_iff {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) (x y : Kb) :
    (Leg l).toAffine.Nonsingular (σ x) (σ y) ↔ (Leg l).toAffine.Nonsingular x y := by
  have := map_nonsingular (Leg l).toAffine (f := (σ : Kb →+* Kb)) σ.injective x y
  rw [leg_map σ hl] at this
  exact this

def conj {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) :
    (Leg l).toAffine.Point → (Leg l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((legendre_nonsingular_map_iff σ hl x y).2 h)

theorem conj_zero {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem symm_fix {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem conj_symm {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) (Q : (Leg l).toAffine.Point) :
    conj σ hl (conj σ.symm (symm_fix σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem symm_conj {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) (Q : (Leg l).toAffine.Point) :
    conj σ.symm (symm_fix σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem xc_conj_eq_map {l : Kb} (σ : Kb ≃ₐ[K] Kb) (hl : σ l = l) (Q : (Leg l).toAffine.Point) :
    xc (conj σ hl Q) = σ (xc Q) := by
  cases Q with
  | zero => simp [conj, xc]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem fix_lam (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem frame_om_ne_zero (fr : Frame W) : fr.om ≠ 0 := by
  intro h
  have h10 : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj h10) (by decide)

theorem s_ne (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact frame_om_ne_zero fr (by rw [Frame.om, ← this]; ring)

theorem s_sign (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem X_conj (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) (x : Kb) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.om, map_div₀, he]

theorem Y_conj_pos (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : Kb) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.om, map_div₀, map_ofNat, he, hs]

theorem Y_conj_neg (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : Kb) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.om = fr.om := by simp [Frame.om, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem gal_some (σ : Kb ≃ₐ[K] Kb) (x y : Kb) (h : (W.toAffine⁄Kb).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄Kb).Nonsingular (σ x) (σ y), gal W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : Kb →ₐ[K] Kb) h⟩

theorem legendre_nonsingular_neg_iff (l : Kb) (a b : Kb) :
    (Leg l).toAffine.Nonsingular a (-b) ↔ (Leg l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, Leg]

theorem conj_pt (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) (R : Pt W) :
    conj σ (fix_lam fr σ he) (fr.pt R) = fr.pt (gal W σ R) ∨
      conj σ (fix_lam fr σ he) (fr.pt R) = -fr.pt (gal W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.pt 0) = fr.pt (gal W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := gal_some σ x y h
    rw [hg]
    rcases s_sign fr σ he with hs | hs
    · left
      simp only [Frame.pt]
      by_cases hN : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (Leg fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← X_conj fr σ he, ← Y_conj_pos fr σ he hs]
          exact (legendre_nonsingular_map_iff σ (fix_lam fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, X_conj fr σ he, Y_conj_pos fr σ he hs]
      · have hN' : ¬ (Leg fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← X_conj fr σ he, ← Y_conj_pos fr σ he hs, legendre_nonsingular_map_iff σ (fix_lam fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.pt]
      by_cases hN : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (Leg fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (legendre_nonsingular_map_iff σ (fix_lam fr σ he) _ _).2 hN
          rw [X_conj fr σ he, Y_conj_neg fr σ he hs] at this
          exact (legendre_nonsingular_neg_iff _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, X_conj fr σ he, Y_conj_neg fr σ he hs, negY, Leg]
      · have hN' : ¬ (Leg fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← legendre_nonsingular_map_iff σ (fix_lam fr σ he), X_conj fr σ he, Y_conj_neg fr σ he hs]
          exact (legendre_nonsingular_neg_iff _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem pt_zsmul (hadd : PtAdd) (fr : Frame W) (k : ℤ) (R : Pt W) : fr.pt (k • R) = k • fr.pt R :=
  map_zsmul (AddMonoidHom.mk' fr.pt (hadd K W fr)) k R

theorem conj_mapsTo_cstar (hadd : PtAdd) {N : ℕ} {T : Pt W} (hS : Setting W N T) (fr : Frame W) (n : ℕ)
    (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (fix_lam fr σ he)) (Cstar fr.lam (fr.CyclicSubgroupTorsion N T n))
      (Cstar fr.lam (fr.CyclicSubgroupTorsion N T n)) := by
  intro Q hQ
  obtain ⟨hQC, hQ0⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hQC
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : gal W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← pt_zsmul hadd fr k]
    rcases conj_pt fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, pt_zsmul hadd fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, pt_zsmul hadd fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply hQ0
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← symm_conj σ (fix_lam fr σ he) Q, h0]
    rfl

theorem conj_bijOn_cstar (hadd : PtAdd) {N : ℕ} {T : Pt W} (hS : Setting W N T) (fr : Frame W) (n : ℕ)
    (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (fix_lam fr σ he)) (Cstar fr.lam (fr.CyclicSubgroupTorsion N T n))
      (Cstar fr.lam (fr.CyclicSubgroupTorsion N T n)) := by
  have he' : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨conj_mapsTo_cstar hadd hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← symm_conj σ (fix_lam fr σ he) a, hab, symm_conj]
  · exact ⟨conj σ.symm (symm_fix σ (fix_lam fr σ he)) Q, conj_mapsTo_cstar hadd hS fr n σ.symm he' hQ,
      conj_symm σ (fix_lam fr σ he) Q⟩

theorem cstar_cn_finite (hadd : PtAdd) {N : ℕ} {T : Pt W} (hS : Setting W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (Cstar fr.lam (fr.CyclicSubgroupTorsion N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← pt_zsmul hadd fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem dn_fixed (hadd : PtAdd) {N : ℕ} {T : Pt W} (hS : Setting W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : Kb ≃ₐ[K] Kb) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((KernelXPolynomial fr.lam (fr.CyclicSubgroupTorsion N T n)).coeff i) = (KernelXPolynomial fr.lam (fr.CyclicSubgroupTorsion N T n)).coeff i := by
  have hmap : (KernelXPolynomial fr.lam (fr.CyclicSubgroupTorsion N T n)).map (σ : Kb →+* Kb) = KernelXPolynomial fr.lam (fr.CyclicSubgroupTorsion N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : Kb ≃+* Kb)).toMulEquiv
      (fun Q => X - C (xc Q)) (cstar_cn_finite hadd hS fr hn)
    show (Polynomial.mapEquiv (σ : Kb ≃+* Kb)).toMulEquiv
        (∏ᶠ Q ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T n), (X - C (xc Q))) =
      ∏ᶠ Q ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T n), (X - C (xc Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (fix_lam fr σ he)) (conj_bijOn_cstar hadd hS fr n σ he)
    intro Q _
    simp [xc_conj_eq_map]
  have := congrArg (fun p => p.coeff i) hmap
  simpa [Polynomial.coeff_map] using this

end Main

theorem kernelPolyCoeffInTwoTorsionField_of_ptAdd (hadd : PtAdd) : KernelPolyCoeffInTwoTorsionField := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (TwoTorsionField W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact dn_fixed hadd hS fr hn σ (fun j => hσ _ (fr.e_mem j)) i

end

end IsogenyEstimate.F.DivisionPolyDescent
