import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.ScaledLattice
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.V.VeluTranslates

noncomputable section

section Alg

variable {K : Type} [Field K] [NumberField K]

theorem isAlgebraic_rat_algebraicClosure₂ (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem isAlg_map (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := isAlgebraic_rat_algebraicClosure₂ w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem alg_range (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end Alg

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def mK : (Leg l).toAffine.Point →+ (Leg (ι l)).toAffine.Point :=
  (IsogenyEstimate.C.legendre_fieldMap_injective_addHom (AlgebraicClosure K) ℂ ι l).choose

theorem pointEmbedding_injective : Function.Injective (mK ι l) :=
  (IsogenyEstimate.C.legendre_fieldMap_injective_addHom (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem pointEmbedding_some (x y : AlgebraicClosure K) (h : (Leg l).toAffine.Nonsingular x y) :
    ∃ h' : (Leg (ι l)).toAffine.Nonsingular (ι x) (ι y), mK ι l (.some x y h) = .some _ _ h' :=
  (IsogenyEstimate.C.legendre_fieldMap_injective_addHom (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem legendre_nonsingular_map_iff₃ (x y : AlgebraicClosure K) :
    (Leg (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (Leg l).toAffine.Nonsingular x y := by
  have hW : (Leg l).toAffine.map ι = (Leg (ι l)).toAffine := by
    ext <;> simp [Leg, a2]
  rw [← hW]
  exact (Leg l).toAffine.map_nonsingular ι.injective x y

theorem range_of_alg (x y : ℂ) (h : (Leg (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (mK ι l).range := by
  obtain ⟨a, rfl⟩ := alg_range ι x hx
  obtain ⟨b, rfl⟩ := alg_range ι y hy
  have hab := (legendre_nonsingular_map_iff₃ ι l a b).mp h
  obtain ⟨h', e⟩ := pointEmbedding_some ι l a b hab
  exact ⟨_, e⟩

theorem coords_alg (R : (Leg (ι l)).toAffine.Point) (hR : R ∈ (mK ι l).range) :
    IsAlgebraic ℚ (xc R) ∧ IsAlgebraic ℚ (IsogenyEstimate.V.yc R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (xc (mK ι l 0)) ∧ IsAlgebraic ℚ (IsogenyEstimate.V.yc (mK ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := pointEmbedding_some ι l x y h
    rw [e]; exact ⟨isAlg_map ι x, isAlg_map ι y⟩

theorem torsion_mem (T : (Leg (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (mK ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := IsogenyEstimate.TranscendenceArgument.U4c_holds (ι l) (isAlg_map ι l) x y h hT
    exact range_of_alg ι l x y h hx hy

theorem mem_alg (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section CMK

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : shiftedWeierstrassCubic L (a2 (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem mem_C_range (hβ : β ≠ 0) (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (Leg (ι l)).toAffine.Point) (hT : T ∈ latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l))) :
    T ∈ (mK ι l).range := by
  obtain ⟨hadd, hker, -⟩ := u2_leg (ι l) L hf
  have := finite_latticeImage (ι l) L (scaleP L β hβ) hadd hker (le_scaleP L β hβ hβL)
  apply torsion_mem ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l))))
  have hk := h1.addOrderOf_pos
  have hk0 := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l)))) • T = 0 := by
    have := congrArg Subtype.val hk0; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem beta_alg (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← mem_alg]
  exact ((u4a L β hβL).tower_top (A := ℚ)).isAlgebraic

theorem phi_range (hβ : β ≠ 0) (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (Leg l).toAffine.Point) :
    phi (ι l) L hf β hβL (mK ι l Q) ∈ (mK ι l).range := by
  obtain ⟨hadd, hker, hsurj⟩ := u2_leg (ι l) L hf
  set L' := scaleP L β hβ with hL'
  have hLL := le_scaleP L β hβ hβL
  have := finite_latticeImage (ι l) L L' hadd hker hLL
  have hA : ∀ R ∈ (mK ι l).range, xc R ∈ algebraicClosure ℚ ℂ ∧
      IsogenyEstimate.V.yc R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := coords_alg ι l R hR
    exact ⟨(mem_alg _).mp a, (mem_alg _).mp b⟩
  have hCr := mem_C_range ι l L hf β hβ hβL
  have hβA := beta_alg L β hβL
  have hcA : a2 (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [a2]; exact neg_mem (add_mem (one_mem _) ((mem_alg _).mp (isAlg_map ι l)))
  have hP : mK ι l Q ∈ (mK ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (mK ι l Q)
  rw [← hz, phi_psi]
  by_cases hzL' : z ∈ L'.lattice
  · rw [(hker _).mpr ((mem_scaleP L β hβ z).mp hzL')]; exact ⟨0, map_zero _⟩
  have hzL : z ∉ L.lattice := fun h => hzL' (hLL h)
  have hβz : β * z ∉ L.lattice := fun h => hzL' ((mem_scaleP L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := psi_some (ι l) L hker (β * z) hβz
  rw [e2]
  rw [← hz] at hP
  have hPT : ∀ T ∈ latticeImageSubgroup L L' (a2 (ι l)) (Leg (ι l)),
      weierstrassParametrisation L (a2 (ι l)) (Leg (ι l)) z + T ∈ (mK ι l).range :=
    fun T hT => add_mem hP (hCr T hT)
  apply range_of_alg
  · rw [mem_alg]
    have e := wp_sum (ι l) L L' hadd hker hLL z hzL'
    have ex : xL L (a2 (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - a2 (ι l) / 3) +
        β⁻¹ ^ 2 * (a2 (ι l) / 3) - a2 (ι l) / 3 := by
      simp only [xL]; rw [wp_scale L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem hβA) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (hPT T ?_)).1 (hA _ (hCr T ?_)).1)))
      (mul_mem (pow_mem (inv_mem hβA) 2) (div_mem hcA h3))) (div_mem hcA h3)
    · rw [mem_cstar_fin] at hT; exact hT.1
    · rw [mem_cstar_fin] at hT; exact hT.1
  · rw [mem_alg]
    have e := derivWeierstrassP_sum (ι l) L L' hadd hker hLL z hzL'
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have ey : yL L (β * z) = β⁻¹ ^ 3 * yL L' z := by
      simp only [yL]; rw [derivWeierstrassP_scale L β hβ z, ← hL']; ring
    rw [ey, e]
    refine mul_mem (pow_mem (inv_mem hβA) 3) (sum_mem fun T hT => (hA _ (hPT T ?_)).2)
    simpa using hT

def descendedEndomorphism (hβ : β ≠ 0) (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (Leg l).toAffine.Point →+ (Leg l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (phi_range ι l L hf β hβ hβL Q).choose) (by
    intro P Q
    apply pointEmbedding_injective ι l
    have h1 := (phi_range ι l L hf β hβ hβL (P + Q)).choose_spec
    have h2 := (phi_range ι l L hf β hβ hβL P).choose_spec
    have h3 := (phi_range ι l L hf β hβ hβL Q).choose_spec
    calc _ = phi (ι l) L hf β hβL (mK ι l (P + Q)) := h1
      _ = phi (ι l) L hf β hβL (mK ι l P) + phi (ι l) L hf β hβL (mK ι l Q) := by
          rw [map_add, map_add]
      _ = mK ι l (phi_range ι l L hf β hβ hβL P).choose +
          mK ι l (phi_range ι l L hf β hβ hβL Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem descendedEndomorphism_spec (hβ : β ≠ 0) (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (Leg l).toAffine.Point) :
    mK ι l (descendedEndomorphism ι l L hf β hβ hβL Q) = phi (ι l) L hf β hβL (mK ι l Q) :=
  (phi_range ι l L hf β hβ hβL Q).choose_spec

end CMK

section RatK

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem xc_mK_eq_map (T : (Leg l).toAffine.Point) : xc (mK ι l T) = ι (xc T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show xc (mK ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := pointEmbedding_some ι l x y h
    rw [e]; rfl

theorem f_map (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [eval_f, eval_f]; simp

theorem df_map (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [eval_df, eval_df]; simp [map_ofNat]

end RatK

section RatK2

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : shiftedWeierstrassCubic L (a2 (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def MultiplierKernelPullback : AddSubgroup (Leg l).toAffine.Point :=
  (latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l))).comap (mK ι l)

include hf hβL in
theorem finite_CK : Finite (MultiplierKernelPullback ι l L β hβ) := by
  obtain ⟨hadd, hker, -⟩ := u2_leg (ι l) L hf
  have := finite_latticeImage (ι l) L (scaleP L β hβ) hadd hker (le_scaleP L β hβ hβL)
  exact Finite.of_injective (fun T : MultiplierKernelPullback ι l L β hβ =>
    (⟨mK ι l T, T.2⟩ : latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l))))
    (fun a b h => Subtype.ext (pointEmbedding_injective ι l (congrArg Subtype.val h)))

def multiplierInAlgebraicClosure : AlgebraicClosure K := (alg_range ι β ((mem_alg β).mpr (beta_alg L β hβL))).choose

theorem map_multiplierInAlgebraicClosure : ι (multiplierInAlgebraicClosure ι L β hβL) = β :=
  (alg_range ι β ((mem_alg β).mpr (beta_alg L β hβL))).choose_spec

def MultiplierXMap [Finite (MultiplierKernelPullback ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((multiplierInAlgebraicClosure ι L β hβL)⁻¹ ^ 2) *
    (IsogenyEstimate.V.VeluX₂ l (MultiplierKernelPullback ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (a2 l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (a2 l / 3)

def DK [Finite (MultiplierKernelPullback ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (cstar_finite l (MultiplierKernelPullback ι l L β hβ)).toFinset, (X - C (xc T))

theorem sum_reindex [Finite (MultiplierKernelPullback ι l L β hβ)]
    [Finite (latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l)))]
    (hCr : ∀ T ∈ latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l)), T ∈ (mK ι l).range)
    (g : (Leg (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (cstar_finite (ι l) (latticeImageSubgroup L (scaleP L β hβ) (a2 (ι l)) (Leg (ι l)))).toFinset, g T =
      ∑ T ∈ (cstar_finite l (MultiplierKernelPullback ι l L β hβ)).toFinset, g (mK ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => mK ι l T)
  · intro T hT
    rw [mem_cstar_fin] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (pointEmbedding_injective ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact pointEmbedding_injective ι l h
  · intro T hT
    rw [mem_cstar_fin] at hT
    obtain ⟨T', rfl⟩ := hCr T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [mem_cstar_fin]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem descendedEndomorphism_some [Finite (MultiplierKernelPullback ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (Leg l).toAffine.Nonsingular x y)
    (hb : ((MultiplierXMap ι l L β hβ hβL).denom * DK ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (Leg l).toAffine.Nonsingular
      (((MultiplierXMap ι l L β hβ hβL).num * DK ι l L β hβ).eval x /
        ((MultiplierXMap ι l L β hβ hβL).denom * DK ι l L β hβ).eval x) y'),
      descendedEndomorphism ι l L hf β hβ hβL (.some x y h) = .some _ _ h' := by
  obtain ⟨hadd, hker, hsurj⟩ := u2_leg (ι l) L hf
  set L' := scaleP L β hβ with hL'
  have hLL := le_scaleP L β hβ hβL
  have := finite_latticeImage (ι l) L L' hadd hker hLL
  set Cg := latticeImageSubgroup L L' (a2 (ι l)) (Leg (ι l)) with hCg
  have hCr := mem_C_range ι l L hf β hβ hβL
  rw [eval_mul] at hb
  obtain ⟨hdx, hDx⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := pointEmbedding_some ι l x y h
  obtain ⟨z, hz⟩ := hsurj (mK ι l (.some x y h))
  have hzL : z ∉ L.lattice := by
    intro hm
    rw [(hker z).mpr hm, e1] at hz
    cases hz
  obtain ⟨h1', e1'⟩ := psi_some (ι l) L hker z hzL
  have hxz : xL L (a2 (ι l)) z = ι x := by
    have := hz; rw [e1, e1'] at this; simp only [Point.some.injEq] at this; exact this.1
  have hzL' : z ∉ L'.lattice := by
    intro hm
    apply hDx
    rw [DK, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [mem_cstar_fin]
      refine ⟨?_, fun h0 => by cases h0⟩
      show mK ι l (.some x y h) ∈ Cg
      rw [← hz]; exact (mem_latticeImage_iff (ι l) L L' hadd _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have hβz : β * z ∉ L.lattice := fun hm => hzL' ((mem_scaleP L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := psi_some (ι l) L hker (β * z) hβz
  have hspec := descendedEndomorphism_spec ι l L hf β hβ hβL (.some x y h)
  rw [← hz, phi_psi, e2] at hspec
  have hkey : ∀ T ∈ (cstar_finite l (MultiplierKernelPullback ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (xc T) ≠ 0 := by
    rw [DK, eval_prod, Finset.prod_ne_zero_iff] at hDx
    intro T hT
    have := hDx T hT
    simpa using this
  have hrepK := repAt_veluX l (MultiplierKernelPullback ι l L β hβ) x hkey
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hrepK
  have hevK := hrepK.eval_eq.1
  obtain ⟨p, q, hq, hXv, hv, -⟩ := hrepK
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  set βK := multiplierInAlgebraicClosure ι L β hβL with hβK
  have hRq : MultiplierXMap ι l L β hβ hβL = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (βK⁻¹ ^ 2) * (p + C (a2 l / 3) * q) - C (a2 l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [MultiplierXMap, hXv]
    have := am_ne hq0
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have hevR := eval_div_of_ne (RingHom.id (AlgebraicClosure K)) x
    (C (βK⁻¹ ^ 2) * (p + C (a2 l / 3) * q) - C (a2 l / 3) * q) q hq
  rw [← hRq] at hevR
  have hab : ((MultiplierXMap ι l L β hβ hβL).num * DK ι l L β hβ).eval x /
      ((MultiplierXMap ι l L β hβ hβL).denom * DK ι l L β hβ).eval x = βK⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (IsogenyEstimate.V.VeluX₂ l (MultiplierKernelPullback ι l L β hβ)) + a2 l / 3) - a2 l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hDx]
    have e3 : RatFunc.eval (RingHom.id _) x (MultiplierXMap ι l L β hβ hβL) =
        (MultiplierXMap ι l L β hβ hβL).num.eval x / (MultiplierXMap ι l L β hβ hβL).denom.eval x := rfl
    rw [← e3, hevR, hevK, hv]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ Cg, weierstrassParametrisation L (a2 (ι l)) (Leg (ι l)) z ≠ IsogenyEstimate.V.bc (ι l) ℂ T := by
    intro T hT he
    rw [pointBaseChange_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_latticeImage_iff (ι l) L L' hadd T).mp hT
    have := (psi_eq_of_sub_mem (ι l) L hadd hker z w).mp he
    exact hzL' (by have h3 := L'.lattice.add_mem (hLL this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hkeyC⟩ := setting (ι l) Cg (weierstrassParametrisation L (a2 (ι l)) (Leg (ι l)) z) hSC
  have hrepC := repAt_veluX (ι l) Cg (xc (weierstrassParametrisation L (a2 (ι l)) (Leg (ι l)) z)) (fun T hT => (hkeyC T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hrepC
  have hevC := hrepC.eval_eq.1
  have ha := (U3a_holds (ι l) L L' hf hLL).2 z hzL'
  rw [← (xc_psiE_and_yc_psiE (ι l) L hker z hzL).1, hevC] at ha
  rw [(xc_psiE_and_yc_psiE (ι l) L hker z hzL).1, hxz] at ha
  rw [sum_reindex ι l L β hβ hCr] at ha
  simp only [xc_mK_eq_map, df_map, f_map] at ha
  have hxβ : xL L (a2 (ι l)) (β * z) = ι (βK⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (IsogenyEstimate.V.VeluX₂ l (MultiplierKernelPullback ι l L β hβ)) + a2 l / 3) - a2 l / 3) := by
    rw [hevK]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [hβK, map_multiplierInAlgebraicClosure ι L β hβL]
    have e4 : ι (a2 l) = a2 (ι l) := by simp [a2]
    rw [e4]
    simp only [xL]
    rw [wp_scale L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - a2 (ι l) / 3) + a2 (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : descendedEndomorphism ι l L hf β hβ hβL (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change mK ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := pointEmbedding_some ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((MultiplierXMap ι l L β hβ hβL).num * DK ι l L β hβ).eval x /
        ((MultiplierXMap ι l L β hβ hβL).denom * DK ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, hxβ, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem descendedEndomorphism_ne_zsmul (hβn : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, descendedEndomorphism ι l L hf β hβ hβL P ≠ n • P := by
  obtain ⟨hadd, hker, hsurj⟩ := u2_leg (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (hβL _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have hab0 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact hβn n (by linear_combination h)
    · exact period_one_ne_zero L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have hwL : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨ea, eb⟩ := indep_int L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply hab0
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have htor : p • weierstrassParametrisation L (a2 (ι l)) (Leg (ι l)) w = 0 := by
    have := map_nsmul (psiHom (ι l) L hadd) p w
    simp only [psiHom, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (hker _).mpr L.ω₁_mem_lattice
  have hord : addOrderOf (weierstrassParametrisation L (a2 (ι l)) (Leg (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, htor⟩).addOrderOf_pos.ne'
  obtain ⟨PK, hPK⟩ := torsion_mem ι l _ hord
  refine ⟨PK, fun heq => hwL ?_⟩
  have h2 := congrArg (mK ι l) heq
  rw [descendedEndomorphism_spec, hPK, map_zsmul, hPK, phi_psi] at h2
  have h3 := map_zsmul (psiHom (ι l) L hadd) n w
  simp only [psiHom, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, psi_eq_of_sub_mem (ι l) L hadd hker] at h2
  rw [sub_mul]; exact h2

end RatK2

section FrameCM

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem frame_of_isLeg (l : AlgebraicClosure K)
    (Cv : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (hCv : Cv • W.baseChange (AlgebraicClosure K) = Leg l) (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (Cv.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := Cv.u.ne_zero
  set r := Cv.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ hCv
  have E4 := congrArg WeierstrassCurve.b₄ hCv
  have E6 := congrArg WeierstrassCurve.b₆ hCv
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at E4
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have lb2 : (Leg l).b₂ = 4 * a2 l := by simp [WeierstrassCurve.b₂, Leg]
  have lb4 : (Leg l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, Leg]
  have lb6 : (Leg l).b₆ = 0 := by simp [WeierstrassCurve.b₆, Leg]
  rw [lb2] at E2
  rw [lb4] at E4
  rw [lb6] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 E4 E6
  rw [← hu, ← hr, ← hφ] at E2 E4 E6
  have hB2 : φ W.b₂ = 4 * a2 l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have hB4 : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at E4; linear_combination E4
  have hB6 : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [hB6, hB4, hB2]
    simp only [a2]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have hroot : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 hl0)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 hl0)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr hl1))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr hl1))
  refine ⟨⟨e, u, hroot, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem hasComplexMultiplication_of_frame (fr : F.Frame W)
    (ψ : (Leg fr.lam).toAffine.Point →+ (Leg fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (hb0 : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (Leg fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (Leg fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : WeierstrassHasComplexMultiplication W := by
  obtain ⟨hns, hadd, hbij⟩ := IsogenyEstimate.C.frameMapsToLegendre_holds K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.pt hadd) hbij with he
  have hpt : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.pt (.some x y h) = _
    classical
    show (if h' : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (Leg fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.om ≠ 0 := by
    rw [F.Frame.om]; exact IsogenyEstimate.C.LegendreFrameCoordinates.frame_e_one_sub_e_zero_ne_zero fr
  set σ : (AlgebraicClosure K)[X] := C fr.om⁻¹ * (X - C (fr.e 0)) with hσ
  have hσx : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.om * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact hb0 h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, hσx] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have heQ : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hpt, hψ, hQ]
      rw [hφ]
      rcases hQQ : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [hQQ] at heQ
        change e 0 = _ at heQ
        rw [map_zero] at heQ
        cases heQ
      · rw [hQQ, hpt] at heQ
        simp only [Point.some.injEq] at heQ
        have hx0 : x₀ = (C fr.om * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, hσx]
          have hX0 : x₀ = fr.om * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [hX0, heQ.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end FrameCM

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.TranscendenceArgument.UniformisationDescent

theorem U4_holds : IsogenyEstimate.TranscendenceArgument.U.U4 := by
  intro K _ _ W _ l hleg ι L hf β hβL hβn
  obtain ⟨Cv, hCv⟩ := hleg
  obtain ⟨hadd, hker, -⟩ := u2_leg (ι l) L hf
  obtain ⟨hl0, hl1⟩ := l_ne (ι l) L hadd hker
  have hl0' : l ≠ 0 := fun h => hl0 (by rw [h, map_zero])
  have hl1' : l ≠ 1 := fun h => hl1 (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := frame_of_isLeg W l Cv hCv hl0' hl1'
  subst hfr
  have hβ : β ≠ 0 := by have := hβn 0; simpa using this
  have := finite_CK ι fr.lam L hf β hβ hβL
  refine hasComplexMultiplication_of_frame W fr (descendedEndomorphism ι fr.lam L hf β hβ hβL)
    (descendedEndomorphism_ne_zsmul ι fr.lam L hf β hβ hβL hβn)
    ((MultiplierXMap ι fr.lam L β hβ hβL).num * DK ι fr.lam L β hβ)
    ((MultiplierXMap ι fr.lam L β hβ hβL).denom * DK ι fr.lam L β hβ) ?_
    (descendedEndomorphism_some ι fr.lam L hf β hβ hβL)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end IsogenyEstimate.TranscendenceArgument
