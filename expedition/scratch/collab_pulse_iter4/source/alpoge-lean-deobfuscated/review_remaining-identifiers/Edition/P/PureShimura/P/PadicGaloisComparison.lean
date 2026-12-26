/- Reading edition
Establishes torsion-freeness of level-three congruence subgroups, ℓ-adic matrix limits,
adjoint centralizer commutation, and entrywise norm estimates to construct the ℓ-adic
Galois comparison intertwiner.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix
open GeometricPointStabilizers (hHeightAux4 EntriesBounded2)

theorem congr_iff_mapMatrix_zmod {n : ℕ} (N : ℕ) (A B : SquareMatrix n ℤ) :
    sameValueAt N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem mem_principalCongruence_spec (D : Datum2) (M : ℕ) (γ : IntGL D.n) (h : γ ∈ D.level2 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ sameValueAt M γ.1 1 := by
  unfold Datum2.level2 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [congr_iff_mapMatrix_zmod] at hx hy ⊢
      rw [Units.val_mul, map_mul, hx.2, hy.2, map_one, mul_one]
  | inv x _ hx =>
    refine ⟨fun a => ?_, ?_⟩
    · have h1 := hx.1 ((x⁻¹).1 *ᵥ a)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h3 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (x⁻¹).1 * ad D.L ℤ a = (x⁻¹).1 * (ad D.L ℤ a * x.1) * (x⁻¹).1 := by
            rw [Matrix.mul_assoc (x⁻¹).1, Matrix.mul_assoc (ad D.L ℤ a), h3, Matrix.mul_one]
        _ = (x⁻¹).1 * (x.1 * ad D.L ℤ ((x⁻¹).1 *ᵥ a)) * (x⁻¹).1 := by rw [h1]
        _ = ad D.L ℤ ((x⁻¹).1 *ᵥ a) * (x⁻¹).1 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · rw [congr_iff_mapMatrix_zmod] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem det_ne_zero_of_mapMatrix_zmod_three {n : ℕ} (S : SquareMatrix n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
    (hS : (Int.castRingHom (ZMod 3)).mapMatrix S = (m : ZMod 3) • (1 : SquareMatrix n (ZMod 3))) : S.det ≠ 0 := by
  intro h0
  have h1 : ((S.det : ℤ) : ZMod 3) = ((m : ZMod 3)) ^ n := by
    have := RingHom.map_det (Int.castRingHom (ZMod 3)) S
    rw [hS, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    simpa using this
  rw [h0, Int.cast_zero] at h1
  have hm : (m : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  exact pow_ne_zero n hm h1.symm

theorem eq_zero_of_mul_eq_zero_of_det_ne_zero2 {n : ℕ} (A S : SquareMatrix n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem three_zsmul_eq_zero_zmod_three {n : ℕ} (Y : SquareMatrix n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem eq_one_of_congr_three_of_pow_three {n : ℕ} (δ : IntGL n) (h1 : sameValueAt 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : SquareMatrix n ℤ, δ.1 = 1 + (3 : ℤ) • B := by
    refine ⟨Matrix.of fun i j => (δ.1 - 1) i j / 3, ?_⟩
    ext i j
    have := Int.mul_ediv_cancel' (h1 i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat] at this ⊢
    rw [this, Matrix.sub_apply]; ring
  have hWitness : δ.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  rw [hB] at hWitness
  have hE : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
    have hCubeExpand : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = (1 + (3 : ℤ) • B) ^ 3 - 1 := by noncomm_ring
    rw [hWitness, sub_self] at hCubeExpand
    exact (smul_eq_zero.mp hCubeExpand).resolve_left (by norm_num)
  have hd : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2 : SquareMatrix n ℤ).det ≠ 0 := by
    apply det_ne_zero_of_mapMatrix_zmod_three _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, three_zsmul_eq_zero_zmod_three, three_zsmul_eq_zero_zmod_three, map_one]; simp
  have hB0 := eq_zero_of_mul_eq_zero_of_det_ne_zero2 _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem eq_one_of_congr_three_of_pow_eq_one {n : ℕ} (γ : IntGL n) (h1 : sameValueAt 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply eq_one_of_congr_three_of_pow_three
        · rw [congr_iff_mapMatrix_zmod] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := det_ne_zero_of_mapMatrix_zmod_three (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [congr_iff_mapMatrix_zmod, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_det_ne_zero2 _ _ hd hS))

theorem ad_add9 {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x z : Vec2 n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem ad_smul11 {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (t : R) (x : Vec2 n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem ad_comp_eq_mapMatrix {n : ℕ} (L : LieLattice2 n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Vec2 n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def adLinearMap {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] : Vec2 n R →ₗ[R] SquareMatrix n R where
  toFun := ad L R
  map_add' := ad_add9 L R
  map_smul' := ad_smul11 L R

theorem mapMatrix_mul_ad_eq_ad_mulVec_mul {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (γ : SquareMatrix n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : Vec2 n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (adLinearMap L R) =
      (LinearMap.mulRight R g).comp ((adLinearMap L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, adLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : Vec2 n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : Vec2 n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : Vec2 n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, ad_comp_eq_mapMatrix, ad_comp_eq_mapMatrix, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [adLinearMap] using this

theorem dotProduct_killingMatrix_mulVec {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x z : Vec2 n R) :
    x ⬝ᵥ (killingMatrix2 L R *ᵥ z) = (ad L R x * ad L R z).trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast).trace = ((L.c i * L.c j).trace : R) := by
    intro i j
    change ((Int.castRingHom R).mapMatrix (L.c i) * (Int.castRingHom R).mapMatrix (L.c j)).trace = _
    rw [← map_mul]; simp [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply]
  unfold killingMatrix2 ad
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ht]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem twistedKillingForm_invariant_of_fix (D : Datum2) (δ : IntGL D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : Vec2 D.n ℝ) (hy : act2 δ y = y) (x : Vec2 D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.twistedKillingForm y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.twistedKillingForm y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hDeltaAction := mapMatrix_mul_ad_eq_ad_mulVec_mul D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [hDeltaAction, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [hDeltaAction, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (killingMatrix2 D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (killingMatrix2 D.L ℝ *ᵥ v) := by
    intro u v
    rw [dotProduct_killingMatrix_mulVec, dotProduct_killingMatrix_mulVec, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have hComm9 : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold Datum2.twistedKillingForm
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hComm9], hB]

theorem exists_lower_bound_of_posDef {n : ℕ} (P : SquareMatrix n ℝ) (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec2 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have hQuadCont : Continuous fun x : Vec2 n ℝ => x ⬝ᵥ (P *ᵥ x) := by fun_prop
  have hpos : ∀ x : Vec2 n ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx => by
    simpa using hP.dotProduct_mulVec_pos hx
  have hhom : ∀ (t : ℝ) (x : Vec2 n ℝ), (t • x) ⬝ᵥ (P *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t x; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  by_cases hNonzero : (Metric.sphere (0 : Vec2 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hMinOn⟩ := (isCompact_sphere (0 : Vec2 n ℝ) 1).exists_isMinOn hNonzero hQuadCont.continuousOn
    have hxZeroNe : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨_, hpos x₀ hxZeroNe, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec2 n ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := hMinOn hu
      simp only [Set.mem_setOf_eq] at this
      rw [hhom] at this
      have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc x₀ ⬝ᵥ (P *ᵥ x₀) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
        _ = x ⬝ᵥ (P *ᵥ x) := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · exfalso; apply hNonzero; refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

theorem exists_pow_eq_one_of_bounded_powers2 {n : ℕ} (γ : IntGL n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : SquareMatrix n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem eq_one_of_mem_congruence_three_of_fix (D : Datum2) (γ : IntGL D.n) (hγ : γ ∈ D.level2 3) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (h : act2 γ y = y) :
    γ = 1 := by
  have h3 := (mem_principalCongruence_spec D 3 γ hγ).2
  have hyMem : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := exists_lower_bound_of_posDef (D.twistedKillingForm y) hyMem.2
  have hPowFix : ∀ k : ℕ, act2 (γ ^ k) y = y := by
    intro k; induction k with
    | zero => simp [act2]
    | succ k ih =>
      have h' : γ.1.map (Int.castRingHom ℝ) *ᵥ y = y := h
      have ih' : (γ ^ k).1.map (Int.castRingHom ℝ) *ᵥ y = y := ih
      rw [pow_succ]; unfold act2
      show ((γ ^ k).1 * γ.1).map (Int.castRingHom ℝ) *ᵥ y = y
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h', ih']
  set T : ℝ := ∑ j, (Pi.single j 1 : Vec2 D.n ℝ) ⬝ᵥ (D.twistedKillingForm y *ᵥ Pi.single j 1) / c
  have hb : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ ⌈T⌉₊ := by
    intro k i j
    have hl := (mem_principalCongruence_spec D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := twistedKillingForm_invariant_of_fix D (γ ^ k) hl y (hPowFix k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have hvEntry : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have hAbsLeNorm : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : Vec2 D.n ℝ) ⬝ᵥ (D.twistedKillingForm y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : Vec2 D.n ℝ) ⬝ᵥ (D.twistedKillingForm y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := exists_lower_bound_of_posDef (D.twistedKillingForm y) hyMem.2
          exact lt_of_lt_of_le (mul_pos hc (by simp)) this)) hc.le) (Finset.mem_univ j)
    have hsq : ((γ ^ k).1 i j : ℝ) ^ 2 ≤ T := by
      rw [← hvEntry]
      calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [le_div_iff₀ hc]; linarith
        _ ≤ T := hj
    have hz : |((γ ^ k).1 i j)| ≤ ((γ ^ k).1 i j) ^ 2 := by
      by_cases ha : (γ ^ k).1 i j = 0
      · simp [ha]
      · have := Int.one_le_abs ha; nlinarith [sq_abs ((γ ^ k).1 i j)]
    have hEntryLe : (|((γ ^ k).1 i j)| : ℝ) ≤ ⌈T⌉₊ := by
      calc (|((γ ^ k).1 i j)| : ℝ) ≤ (((γ ^ k).1 i j) ^ 2 : ℤ) := by exact_mod_cast hz
        _ ≤ T := by push_cast; exact hsq
        _ ≤ ⌈T⌉₊ := Nat.le_ceil T
    exact_mod_cast hEntryLe
  obtain ⟨m, hm, hMSpec⟩ := exists_pow_eq_one_of_bounded_powers2 γ _ hb
  exact eq_one_of_congr_three_of_pow_eq_one γ h3 m hm hMSpec

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev padicIntQuotMk (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem padicIntQuotMk_eq_iff_norm_sub_le (j : ℕ) (a b : ℤ_[l]) : padicIntQuotMk l j a = padicIntQuotMk l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem padicIntQuotMk_intCast_eq_of_dvd_sub (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : padicIntQuotMk l j (a : ℤ_[l]) = padicIntQuotMk l j b := by
  rw [padicIntQuotMk_eq_iff_norm_sub_le, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem one_lt_prime_real4 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem eq_zero_of_forall_padicIntQuotMk_eq (a : ℤ_[l]) (h : ∀ j, padicIntQuotMk l j a = padicIntQuotMk l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (padicIntQuotMk_eq_iff_norm_sub_le j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_real4)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem matrix_eq_of_forall_padicIntQuotMk_eq {n : ℕ} (A B : SquareMatrix n ℤ_[l]) (h : ∀ j, (padicIntQuotMk l j).mapMatrix A = (padicIntQuotMk l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply eq_zero_of_forall_padicIntQuotMk_eq; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem padicIntQuotMk_mapMatrix_eq_of_congr {n : ℕ} (j : ℕ) (A B : SquareMatrix n ℤ) (h : sameValueAt (l ^ j) A B) :
    (padicIntQuotMk l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (padicIntQuotMk l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply padicIntQuotMk_intCast_eq_of_dvd_sub; simpa [Matrix.sub_apply] using h a b

theorem exists_padicInt_limit_of_compatible (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, padicIntQuotMk l j z = padicIntQuotMk l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_prime_real4 (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (padicIntQuotMk_eq_iff_norm_sub_le j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem exists_padicInt_matrix_limit {n : ℕ} (v : ℕ → SquareMatrix n ℤ) (hWitness : ∀ j j', j ≤ j' → sameValueAt (l ^ j) (v j) (v j')) :
    ∃ Z : SquareMatrix n ℤ_[l], ∀ j, (padicIntQuotMk l j).mapMatrix Z = (padicIntQuotMk l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, padicIntQuotMk l j z = padicIntQuotMk l j (v j a b) := fun a b =>
    exists_padicInt_limit_of_compatible (fun j => v j a b) (fun j j' h => by
      have := hWitness j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z hDataZ using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using hDataZ a b j

theorem exists_padic_exponent_dvd_norm_le (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
    ∀ x : ℤ_[l], ‖x‖ ≤ (l : ℝ) ^ (-(e : ℤ)) → ‖(x : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨e, t, ht, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).ne_one
  refine ⟨e, dvd_rfl, ⟨t, hNe⟩, fun x hx => ?_⟩
  have hNormOne : ‖(t : ℤ_[l])‖ = 1 := by
    have h1 : ¬ ‖((t : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast ht
    have h2 := PadicInt.norm_le_one (t : ℤ_[l])
    rw [Int.cast_natCast] at h1; linarith [not_lt.mp h1]
  have : ‖(N : ℤ_[l])‖ = (l : ℝ) ^ (-(e : ℤ)) := by
    rw [hNe, Nat.cast_mul, norm_mul, hNormOne, mul_one, Nat.cast_pow, PadicInt.norm_p_pow]
  rw [← PadicInt.norm_def, ← PadicInt.coe_natCast, ← PadicInt.norm_def, this]; exact hx

end padic

section minimalBreakpoints
variable {n : ℕ} (L : LieLattice2 n)

def isAdAutomorphAtBasis (R : Type) [CommRing R] (g : SquareMatrix n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem ringHom_comp_single_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : Vec2 n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem ringHom_comp_mulVec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : SquareMatrix n R) (v : Vec2 n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem mapMatrix_isAdAutomorphAtBasis_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : SquareMatrix n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      isAdAutomorphAtBasis L S (f.mapMatrix g) i := by
  unfold isAdAutomorphAtBasis
  rw [map_mul, map_mul, ← ad_comp_eq_mapMatrix, ← ad_comp_eq_mapMatrix, ringHom_comp_mulVec, ringHom_comp_single_one]

theorem mul_ad_eq_of_isAdAutomorphAtBasis (R : Type) [CommRing R] (g : SquareMatrix n R) (hb : ∀ i, isAdAutomorphAtBasis L R g i) (x : Vec2 n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (adLinearMap L R) =
      (LinearMap.mulRight R g).comp ((adLinearMap L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, adLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [adLinearMap] using this
end minimalBreakpoints

section ub
variable {l : ℕ} [Fact l.Prime]

theorem norm_sum_le_of_forall_le_padic {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem entryNormLe_mul {n : ℕ} (X Y : SquareMatrix n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : EntriesBounded2 a X) (hY : EntriesBounded2 b Y) :
    EntriesBounded2 (a * b) (X * Y) := by
  intro i j; rw [Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_padic _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha

theorem entryNormLe_add {n : ℕ} (X Y : SquareMatrix n ℚ_[l]) (a b : ℝ) (hX : EntriesBounded2 a X) (hY : EntriesBounded2 b Y) : EntriesBounded2 (max a b) (X + Y) := by
  intro i j; rw [Matrix.add_apply]; exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (hY i j))

theorem entryNormLe_sub {n : ℕ} (X Y : SquareMatrix n ℚ_[l]) (a b : ℝ) (hX : EntriesBounded2 a X) (hY : EntriesBounded2 b Y) : EntriesBounded2 (max a b) (X - Y) := by
  intro i j; rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (by rw [norm_neg]; exact hY i j))

theorem entryNormLe_mono {n : ℕ} (X : SquareMatrix n ℚ_[l]) (a b : ℝ) (h : a ≤ b) (hX : EntriesBounded2 a X) : EntriesBounded2 b X :=
  fun i j => (hX i j).trans h

theorem entryNormLe_one {n : ℕ} : EntriesBounded2 1 (1 : SquareMatrix n ℚ_[l]) := by
  intro i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem entryNormLe_pow_one {n : ℕ} (X : SquareMatrix n ℚ_[l]) (hX : EntriesBounded2 1 X) : ∀ m : ℕ, EntriesBounded2 1 (X ^ m) := by
  intro m; induction m with
  | zero => simpa using entryNormLe_one
  | succ m ih => rw [pow_succ]; simpa using entryNormLe_mul _ _ 1 1 zero_le_one zero_le_one ih hX

theorem entryNormLe_pow_sub_pow {n : ℕ} (X Y : SquareMatrix n ℚ_[l]) (ε : ℝ) (hε : 0 ≤ ε) (hX : EntriesBounded2 1 X) (hY : EntriesBounded2 1 Y) (h : EntriesBounded2 ε (X - Y)) :
    ∀ m : ℕ, EntriesBounded2 ε (X ^ m - Y ^ m) := by
  intro m; induction m with
  | zero => intro i j; simp [hε]
  | succ m ih =>
    have e : X ^ (m + 1) - Y ^ (m + 1) = X ^ m * (X - Y) + (X ^ m - Y ^ m) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    have h1 := entryNormLe_mul _ _ 1 ε zero_le_one hε (entryNormLe_pow_one X hX m) h
    have h2 := entryNormLe_mul _ _ ε 1 hε zero_le_one ih hY
    rw [one_mul] at h1; rw [mul_one] at h2
    simpa using entryNormLe_add _ _ _ _ h1 h2

theorem eq_zero_of_forall_entryNormLe_pow {n : ℕ} (T : SquareMatrix n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, EntriesBounded2 (C * (l : ℝ) ^ (-(j : ℤ))) T) : T = 0 := by
  ext a b
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_real4)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖T a b‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j a b; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem norm_mulVec_le_of_entryNormLe {n : ℕ} (X : SquareMatrix n ℚ_[l]) (u : Vec2 n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : EntriesBounded2 a X)
    (hu : ∀ i, ‖u i‖ ≤ b) : ∀ i, ‖(X *ᵥ u) i‖ ≤ a * b := by
  intro i; simp only [Matrix.mulVec, dotProduct]
  apply norm_sum_le_of_forall_le_padic _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hu k) (norm_nonneg _) ha

theorem padic_norm_three_mul_pow_le (j : ℕ) : ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Nat.cast_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
  have : ‖((3 : ℕ) : ℚ_[l])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := l) 3; simpa using this
  calc ‖((3 : ℕ) : ℚ_[l])‖ * (l : ℝ) ^ (-(j : ℤ)) ≤ 1 * (l : ℝ) ^ (-(j : ℤ)) := by gcongr
    _ = _ := one_mul _
end ub

theorem exists_common_denom_rat_vec {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = d * f i := by
  classical
  have hd : ∀ i, ∃ q : ℕ, (∏ j, (f j).den) = (f i).den * q := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q hq using hd
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => (q i : ℤ) * (f i).num, fun i => ?_⟩
  have e1 : ((f i).num : ℚ) = f i * (f i).den := (Rat.mul_den_eq_num (f i)).symm
  have e2 : ((∏ j, (f j).den : ℕ) : ℚ) = (f i).den * q i := by exact_mod_cast hq i
  rw [e2]; push_cast [e1]; ring

theorem eq_zero_of_eq_three_smul_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → ℤ) (G : Matrix ι ι ℤ) (h : τ = (3 : ℤ) • (G *ᵥ τ)) : τ = 0 := by
  have hk : ∀ k : ℕ, τ = ((3 : ℤ) ^ k) • (G ^ k *ᵥ τ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [h, ih]
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ']
  funext i
  have hDvd20 : ((3 : ℤ) ^ (τ i).natAbs) ∣ τ i := by
    have := congrFun (hk (τ i).natAbs) i
    rw [Pi.smul_apply, smul_eq_mul] at this
    exact ⟨_, this⟩
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hDvd20
  rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num)

theorem eq_add_three_smul_of_mapMatrix_zmod {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ)
    (h : (Int.castRingHom (ZMod 3)).mapMatrix A = (Int.castRingHom (ZMod 3)).mapMatrix B) :
    A = B + (3 : ℤ) • Matrix.of fun a b => (A - B) a b / 3 := by
  ext a b
  have e := congrFun (congrFun h a) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply]
  rw [Int.mul_ediv_cancel' (by rw [dvd_sub_comm]; exact_mod_cast e)]; ring

theorem mulVec_eq_of_pow_three_mod_three {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : Matrix ι ι ℤ)
    (hψ : (Int.castRingHom (ZMod 3)).mapMatrix ψ = 1) (v : ι → ℤ) (h3 : ψ ^ 3 *ᵥ v = v) : ψ *ᵥ v = v := by
  have hB := eq_add_three_smul_of_mapMatrix_zmod ψ 1 (by rw [hψ, map_one])
  set B := Matrix.of fun a b => (ψ - 1) a b / 3
  have hE : ψ ^ 3 - 1 = (9 : ℤ) • ((1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) * B) := by rw [hB]; noncomm_ring
  have h0 : (ψ ^ 3 - 1) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, h3, Matrix.one_mulVec, sub_self]
  rw [hE, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h0
  have h1 : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) *ᵥ (B *ᵥ v) = 0 := by
    have := (smul_eq_zero.mp h0).resolve_left (by norm_num); exact this
  have hw : B *ᵥ v = (3 : ℤ) • ((-(B + B ^ 2)) *ᵥ (B *ᵥ v)) := by
    funext i
    have hComponentEq := congrFun h1 i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hComponentEq
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    linear_combination hComponentEq
  have hw0 := eq_zero_of_eq_three_smul_mulVec _ _ hw
  rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hw0, smul_zero, add_zero]

theorem mulVec_eq_of_pow_eq_mod_three {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℤ)
    (hg : (Int.castRingHom (ZMod 3)).mapMatrix g = 1) (v : ι → ℤ) : ∀ m : ℕ, 0 < m → g ^ m *ᵥ v = v → g *ᵥ v = v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hWitness
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hψ : (Int.castRingHom (ZMod 3)).mapMatrix (g ^ m') = 1 := by rw [map_pow, hg, one_pow]
      have h1 := mulVec_eq_of_pow_three_mod_three (g ^ m') hψ v (by rw [← pow_mul, mul_comm]; exact hWitness)
      exact ih m' (by omega) (by omega) h1
    · have hS := eq_add_three_smul_of_mapMatrix_zmod (∑ i ∈ Finset.range m, g ^ i) ((m : ℤ) • 1) (by
        rw [map_sum, map_zsmul, map_one]; simp only [map_pow, hg, one_pow, Finset.sum_const, Finset.card_range]
        rw [natCast_zsmul])
      set T := Matrix.of fun a b => (∑ i ∈ Finset.range m, g ^ i - (m : ℤ) • 1) a b / 3
      set τ := (g - 1) *ᵥ v
      have h0 : (∑ i ∈ Finset.range m, g ^ i) *ᵥ τ = 0 := by
        rw [Matrix.mulVec_mulVec, geom_sum_mul, Matrix.sub_mulVec, hWitness, Matrix.one_mulVec, sub_self]
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (m : ℤ) * m = 1 + 3 * t := by
        have : ((m : ℤ) * m - 1) % 3 = 0 := by
          have hModThreeCases : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
          rcases hModThreeCases with h | h <;> simp [Int.sub_emod, Int.mul_emod, h]
        exact ⟨((m : ℤ) * m - 1) / 3, by omega⟩
      have hτ : τ = (3 : ℤ) • ((-((m : ℤ) • T) - t • 1) *ᵥ τ) := by
        funext i
        have hComponentZero := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hComponentZero
        simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination (m : ℤ) * hComponentZero - τ i * ht
      have hSubOneMulVecZero := eq_zero_of_eq_three_smul_mulVec _ _ hτ
      have : (g - 1) *ᵥ v = 0 := hSubOneMulVecZero
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this

section lieCenter

theorem ad_mulVec_antisymm4 {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x z : Vec2 n R) :
    ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  funext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [L.alt]; push_cast; ring

theorem matrix_eq_of_mulVec_eq6 {n : ℕ} {R : Type} [CommRing R] (A B : SquareMatrix n R) (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := by
  ext i j; have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem matrix_eq_of_dotProduct_mulVec_eq {n : ℕ} (A B : SquareMatrix n ℝ) (h : ∀ x z, x ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ (B *ᵥ z)) : A = B := by
  ext i j; have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem centralizer_commute_ad_cast (D : Datum2) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) (R : Type) [Field R] [CharZero R] (x : Vec2 D.n R) :
    (Rat.castHom R).mapMatrix ω * ad D.L R x = ad D.L R x * (Rat.castHom R).mapMatrix ω := by
  set g := (Rat.castHom R).mapMatrix ω with hg
  have key : (LinearMap.mulLeft R g).comp (adLinearMap D.L R) = (LinearMap.mulRight R g).comp (adLinearMap D.L R) := by
    apply (Pi.basisFun R (Fin D.n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      adLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← ringHom_comp_single_one (Rat.castHom R) i, ad_comp_eq_mapMatrix, hg, ← map_mul, ← map_mul, hω]
  have := congrArg (fun φ => φ x) key
  simpa [adLinearMap] using this

theorem ad_centralizer_mulVec_eq_mul_ad (D : Datum2) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) (R : Type) [Field R] [CharZero R] (x : Vec2 D.n R) :
    ad D.L R ((Rat.castHom R).mapMatrix ω *ᵥ x) = (Rat.castHom R).mapMatrix ω * ad D.L R x := by
  apply matrix_eq_of_mulVec_eq6; intro z
  rw [ad_mulVec_antisymm4, Matrix.mulVec_mulVec, ← centralizer_commute_ad_cast D ω hω R z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ad_mulVec_antisymm4 D.L R z x, Matrix.mulVec_neg, neg_neg]

theorem centralizer_symm_twistedKilling (D : Datum2) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) :
    ((Rat.castHom ℝ).mapMatrix ω)ᵀ * D.twistedKillingForm D.y₀ = D.twistedKillingForm D.y₀ * (Rat.castHom ℝ).mapMatrix ω := by
  set g := (Rat.castHom ℝ).mapMatrix ω with hg
  have hk : gᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * g := by
    apply matrix_eq_of_dotProduct_mulVec_eq; intro x z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_killingMatrix_mulVec, dotProduct_killingMatrix_mulVec, ad_centralizer_mulVec_eq_mul_ad D ω hω ℝ, ad_centralizer_mulVec_eq_mul_ad D ω hω ℝ, ← Matrix.mul_assoc, ← centralizer_commute_ad_cast D ω hω ℝ x,
      Matrix.mul_assoc]
  have hc := centralizer_commute_ad_cast D ω hω ℝ D.y₀
  rw [← hg] at hc
  have hComm9 : g * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  unfold Datum2.twistedKillingForm
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, hComm9, Matrix.mul_assoc]

theorem exists_invertible_gram_factor_posDef {n : ℕ} (P : SquareMatrix n ℝ) (hP : P.PosDef) : ∃ B invB : SquareMatrix n ℝ, Bᵀ * B = P ∧ B * invB = 1 ∧ invB * B = 1 := by
  classical
  set U := (hP.1.eigenvectorUnitary : SquareMatrix n ℝ) with hUDef2
  have hUMulStar : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hP.1.eigenvectorUnitary.2
  have hStarMulU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.1.eigenvectorUnitary.2
  have hst : (star U)ᵀ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hSpectralDecomp := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hSpectralDecomp
  set s : Fin n → ℝ := fun i => Real.sqrt (hP.1.eigenvalues i) with hs
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hP.eigenvalues_pos i)
  have hss : diagonal s * diagonal s = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp [hs, Real.mul_self_sqrt (le_of_lt (hP.eigenvalues_pos i))]
  have hsi : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have his : diagonal (fun i => (s i)⁻¹) * diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hs0 i).ne'
  refine ⟨diagonal s * star U, U * diagonal (fun i => (s i)⁻¹), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hst, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      hss, ← Matrix.mul_assoc]
    exact hSpectralDecomp.symm
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star U), hStarMulU, Matrix.one_mul, hsi]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), his, Matrix.one_mul, hUMulStar]

theorem entry_abs_le_of_selfAdjoint_posDef {n : ℕ} (P : SquareMatrix n ℝ) (hP : P.PosDef) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : SquareMatrix n ℝ, Aᵀ * P = P * A →
    ∀ i j, |A i j| ≤ K * (1 + (A * A).trace) := by
  obtain ⟨B, invB, h1, h2, h3⟩ := exists_invertible_gram_factor_posDef P hP
  set entryBound : Fin n → Fin n → ℝ := fun i j => ∑ a, ∑ b, |invB i a| * |B b j|
  have hKf : ∀ i j, 0 ≤ entryBound i j := fun i j => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ i, ∑ j, entryBound i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKf i j, fun A hA i j => ?_⟩
  set A' := B * A * invB with hA'
  have hTransposeMul : invBᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have e1 : Aᵀ * Bᵀ = Bᵀ * A' := by
    have this : Aᵀ * P * invB = P * A * invB := by rw [hA]
    rw [← h1] at this
    calc Aᵀ * Bᵀ = Aᵀ * (Bᵀ * B) * invB := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = Bᵀ * B * A * invB := this
      _ = Bᵀ * A' := by rw [hA']; simp only [Matrix.mul_assoc]
  have hsym : A'ᵀ = A' := by
    rw [hA', Matrix.transpose_mul, Matrix.transpose_mul, ← hA', e1, ← Matrix.mul_assoc, hTransposeMul, Matrix.one_mul]
  have hTraceEq10 : (A * A).trace = (A' * A').trace := by
    have e2 : A' * A' = B * (A * A) * invB := by
      rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc invB B, h3, Matrix.one_mul]
    rw [e2, Matrix.trace_mul_comm (B * (A * A)) invB, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  have hsq : ∀ a b, A' a b ^ 2 ≤ (A' * A').trace := by
    have e : (A' * A').trace = ∑ a, ∑ b, A' a b ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      have := congrFun (congrFun hsym a) b
      rw [Matrix.transpose_apply] at this; rw [this]; ring
    intro a b; rw [e]
    calc A' a b ^ 2 ≤ ∑ b', A' a b' ^ 2 :=
          Finset.single_le_sum (f := fun b' => A' a b' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', A' a' b' ^ 2 := Finset.single_le_sum (f := fun a' => ∑ b', A' a' b' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have habs : ∀ a b, |A' a b| ≤ 1 + (A * A).trace := fun a b => by
    rw [hTraceEq10]; nlinarith [hsq a b, abs_nonneg (A' a b), sq_abs (A' a b), sq_nonneg (|A' a b| - 1)]
  have hAReconstruction : A = invB * A' * B := by
    rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc invB B, h3, Matrix.one_mul, Matrix.mul_one]
  have hEntry9 : A i j = ∑ a, ∑ b, invB i a * A' a b * B b j := by
    conv_lhs => rw [hAReconstruction]
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hpos : 0 ≤ 1 + (A * A).trace := by linarith [habs i i, abs_nonneg (A' i i)]
  calc |A i j| ≤ ∑ a, ∑ b, |invB i a| * |A' a b| * |B b j| := by
        rw [hEntry9]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_mul])))
    _ ≤ ∑ a, ∑ b, |invB i a| * (1 + (A * A).trace) * |B b j| := by gcongr with a _ b _; exact habs a b
    _ = entryBound i j * (1 + (A * A).trace) := by
        simp only [entryBound, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    _ ≤ (∑ i, ∑ j, entryBound i j) * (1 + (A * A).trace) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact (Finset.single_le_sum (f := fun j => entryBound i j) (fun j _ => hKf i j) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, entryBound i j) (fun i _ => Finset.sum_nonneg fun j _ => hKf i j)
            (Finset.mem_univ i))
end lieCenter

section TraceBounds

def conjActionMatrix {n : ℕ} (g gi : SquareMatrix n ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  Matrix.of fun p q => g p.1 q.1 * gi q.2 p.2

def flattenMatrix4 {n : ℕ} (Ω : SquareMatrix n ℤ) : Fin n × Fin n → ℤ := fun p => Ω p.1 p.2

theorem conjActionMatrix_mulVec {n : ℕ} (g gi Ω : SquareMatrix n ℤ) : conjActionMatrix g gi *ᵥ flattenMatrix4 Ω = flattenMatrix4 (g * Ω * gi) := by
  funext p
  simp only [conjActionMatrix, flattenMatrix4, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring

theorem conjActionMatrix_pow_mulVec {n : ℕ} (g gi : SquareMatrix n ℤ) (k : ℕ) : ∀ Ω : SquareMatrix n ℤ,
    conjActionMatrix g gi ^ k *ᵥ flattenMatrix4 Ω = flattenMatrix4 (g ^ k * Ω * gi ^ k) := by
  induction k with
  | zero => intro Ω; simp
  | succ k ih =>
    intro Ω
    rw [pow_succ, ← Matrix.mulVec_mulVec, conjActionMatrix_mulVec, ih, pow_succ g, pow_succ' gi]
    simp only [Matrix.mul_assoc]

theorem mapMatrix_conjActionMatrix_zmod_three {n : ℕ} (g gi : SquareMatrix n ℤ) (hg : sameValueAt 3 g 1) (hgi : sameValueAt 3 gi 1) :
    (Int.castRingHom (ZMod 3)).mapMatrix (conjActionMatrix g gi) = 1 := by
  rw [congr_iff_mapMatrix_zmod, map_one] at hg hgi
  ext ⟨a, b⟩ ⟨c, d⟩
  have e1 := congrFun (congrFun hg a) c
  have e2 := congrFun (congrFun hgi d) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at e1 e2 ⊢
  simp only [conjActionMatrix, Matrix.of_apply, map_mul, e1, e2, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : d = b <;> simp [h1, h2, eq_comm] <;> exact fun h => h2 h.symm

theorem smul_mem_adCentralizer (D : Datum2) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) (t : ℚ) : t • ω ∈ W.boundedIntegralGeneratorData D := by
  have h : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  show ∀ z, t • ω * ad D.L ℚ z = ad D.L ℚ z * (t • ω)
  intro z; rw [Matrix.smul_mul, h z, Matrix.mul_smul]

theorem conj_mem_adCentralizer_of_congr_three (D : Datum2) (γ : IntGL D.n) (hγ : γ ∈ D.level2 3) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω * (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1 ∈ W.boundedIntegralGeneratorData D := by
  have h1 := mapMatrix_mul_ad_eq_ad_mulVec_mul D.L ℚ γ.1 (mem_principalCongruence_spec D 3 γ hγ).1
  have h2 := mapMatrix_mul_ad_eq_ad_mulVec_mul D.L ℚ (γ⁻¹).1 (mem_principalCongruence_spec D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).1
  have hOmegaCommutesAd : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set g := (Int.castRingHom ℚ).mapMatrix γ.1
  set gi := (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1
  have hInv5 : g * gi = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  show ∀ z, g * ω * gi * ad D.L ℚ z = ad D.L ℚ z * (g * ω * gi)
  intro z
  calc g * ω * gi * ad D.L ℚ z = g * ω * (gi * ad D.L ℚ z) := by rw [Matrix.mul_assoc]
    _ = g * ω * (ad D.L ℚ (gi *ᵥ z) * gi) := by rw [h2]
    _ = g * (ω * ad D.L ℚ (gi *ᵥ z)) * gi := by simp only [Matrix.mul_assoc]
    _ = g * (ad D.L ℚ (gi *ᵥ z) * ω) * gi := by rw [hOmegaCommutesAd]
    _ = (g * ad D.L ℚ (gi *ᵥ z)) * ω * gi := by simp only [Matrix.mul_assoc]
    _ = ad D.L ℚ (g *ᵥ (gi *ᵥ z)) * g * ω * gi := by rw [h1]
    _ = ad D.L ℚ z * (g * ω * gi) := by rw [Matrix.mulVec_mulVec, hInv5, Matrix.one_mulVec]; simp only [Matrix.mul_assoc]

theorem commute_adCentralizer_of_congr_three (D : Datum2) (γ : IntGL D.n) (hγ : γ ∈ D.level2 3) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ W.boundedIntegralGeneratorData D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω = ω * (Int.castRingHom ℚ).mapMatrix γ.1 := by
  obtain ⟨d, hd, f, hf⟩ := exists_common_denom_rat_vec (fun p : Fin D.n × Fin D.n => ω p.1 p.2)
  set Ω : SquareMatrix D.n ℤ := Matrix.of fun i j => f (i, j) with hOmegaDef
  have hCast6 : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by
    ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
  set X : ℕ → SquareMatrix D.n ℤ := fun k => (γ ^ k).1 * Ω * ((γ ^ k)⁻¹).1 with hX
  have hRatMatrixMem : ∀ k, (Int.castRingHom ℚ).mapMatrix (X k) ∈ W.boundedIntegralGeneratorData D := by
    intro k
    have := conj_mem_adCentralizer_of_congr_three D (γ ^ k) (Subgroup.pow_mem _ hγ k) _ (smul_mem_adCentralizer D ω hω d)
    rw [← hCast6, ← map_mul, ← map_mul] at this
    exact this
  have hTraceEq10 : ∀ k, (X k * X k).trace = (Ω * Ω).trace := by
    intro k
    have hu : ((γ ^ k)⁻¹).1 * (γ ^ k).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e : X k * X k = (γ ^ k).1 * (Ω * Ω) * ((γ ^ k)⁻¹).1 := by
      simp only [X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((γ ^ k)⁻¹).1 (γ ^ k).1, hu, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm ((γ ^ k).1 * (Ω * Ω)), ← Matrix.mul_assoc, hu, Matrix.one_mul]
  obtain ⟨K, hK0, hK⟩ := entry_abs_le_of_selfAdjoint_posDef _ D.mem.2
  have hCastMatrixEq : ∀ k, (Int.castRingHom ℝ).mapMatrix (X k) =
      (Rat.castHom ℝ).mapMatrix ((Int.castRingHom ℚ).mapMatrix (X k)) := by
    intro k; ext i j; simp [RingHom.mapMatrix_apply]
  set traceBound : ℕ := ⌈K * (1 + |((Ω * Ω).trace : ℝ)|)⌉₊
  have hXEntryBound : ∀ k i j, |X k i j| ≤ traceBound := by
    intro k i j
    have hsa := centralizer_symm_twistedKilling D _ (hRatMatrixMem k)
    rw [← hCastMatrixEq] at hsa
    have h1 := hK _ hsa i j
    have hTR2 : ((Int.castRingHom ℝ).mapMatrix (X k) * (Int.castRingHom ℝ).mapMatrix (X k)).trace =
        ((Ω * Ω).trace : ℝ) := by
      rw [← map_mul, ← hTraceEq10 k]; simp [Matrix.trace, RingHom.mapMatrix_apply]
    rw [hTR2] at h1
    have h2 : |(X k i j : ℝ)| ≤ K * (1 + |((Ω * Ω).trace : ℝ)|) := by
      have e : ((Int.castRingHom ℝ).mapMatrix (X k)) i j = (X k i j : ℝ) := by simp [RingHom.mapMatrix_apply]
      rw [e] at h1
      exact h1.trans (by gcongr; exact le_abs_self _)
    have h3 : ((|X k i j| : ℤ) : ℝ) ≤ (traceBound : ℝ) := by rw [Int.cast_abs]; exact h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hS : (Set.range (fun g : Fin D.n → Fin D.n → Finset.Icc (-(traceBound : ℤ)) traceBound =>
      (Matrix.of fun i j => (g i j : ℤ) : SquareMatrix D.n ℤ))).Finite := Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := X)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨X k i j, Finset.mem_Icc.mpr (abs_le.mp (hXEntryBound k i j))⟩, by ext; simp⟩)
  have hu1 : ((γ ^ a)⁻¹).1 * (γ ^ a).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu2 : (γ ^ a).1 * ((γ ^ a)⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXm : X (b - a) = Ω := by
    have hb : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have e : X b = (γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1 := by
      simp only [X, hb, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    have hXConj : X a = (γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1 := rfl
    rw [← he, hXConj] at e
    calc X (b - a) = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by
          simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
      _ = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by rw [← e]
      _ = Ω := by simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have hper : conjActionMatrix γ.1 (γ⁻¹).1 ^ (b - a) *ᵥ flattenMatrix4 Ω = flattenMatrix4 Ω := by
    rw [conjActionMatrix_pow_mulVec, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow]
    have : (γ ^ (b - a)).1 * Ω * ((γ ^ (b - a))⁻¹).1 = X (b - a) := rfl
    rw [this, hXm]
  have hfix := mulVec_eq_of_pow_eq_mod_three _ (mapMatrix_conjActionMatrix_zmod_three _ _ (mem_principalCongruence_spec D 3 γ hγ).2 (mem_principalCongruence_spec D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).2)
    _ (b - a) (by omega) hper
  rw [conjActionMatrix_mulVec] at hfix
  have hc : γ.1 * Ω * (γ⁻¹).1 = Ω := by ext i j; exact congrFun hfix (i, j)
  have hComm9 : γ.1 * Ω = Ω * γ.1 := by
    calc γ.1 * Ω = γ.1 * Ω * ((γ⁻¹).1 * γ.1) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = Ω * γ.1 := by rw [← Matrix.mul_assoc, hc]
  have := congrArg (Int.castRingHom ℚ).mapMatrix hComm9
  rw [map_mul, map_mul, hCast6, Matrix.mul_smul, Matrix.smul_mul] at this
  exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) this
end TraceBounds

section main
variable {l : ℕ} [Fact l.Prime]

theorem congr_of_dvd3 {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : SquareMatrix n ℤ) (hA : sameValueAt M A B) : sameValueAt N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem padicIntQuotMk_mapMatrix_intCast {n : ℕ} (j : ℕ) (A : SquareMatrix n ℤ) :
    (padicIntQuotMk l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((padicIntQuotMk l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem congr_inv {n : ℕ} (N : ℕ) (A B : IntGL n) (h : sameValueAt N A.1 B.1) : sameValueAt N (A⁻¹).1 (B⁻¹).1 := by
  rw [congr_iff_mapMatrix_zmod] at *
  have hA : (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 * (Int.castRingHom (ZMod N)).mapMatrix A.1 = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hB : (Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1 = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  calc (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 = (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 *
        ((Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1) := by rw [hB, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, hA, one_mul]

theorem padicCast_intCast_apply {n : ℕ} (A : SquareMatrix n ℤ) (a b : Fin n) : (E.toPadicSquareMatrix (l := l) (Transfer4.queryKey A)) a b = ((A a b : ℤ) : ℚ_[l]) := by
  simp [E.toPadicSquareMatrix, Transfer4.queryKey]

theorem padicCast_intCast_eq_mapMatrix {n : ℕ} (A : SquareMatrix n ℤ) : E.toPadicSquareMatrix (l := l) (Transfer4.queryKey A) = (Int.castRingHom ℚ_[l]).mapMatrix A := by
  ext a b; rw [padicCast_intCast_apply]; simp [RingHom.mapMatrix_apply]

theorem entryNormLe_one_padicCast_intCast {n : ℕ} (A : SquareMatrix n ℤ) : EntriesBounded2 1 (E.toPadicSquareMatrix (l := l) (Transfer4.queryKey A)) := fun a b => by
  rw [padicCast_intCast_apply]; exact Padic.norm_int_le_one _

theorem padic_norm_prime_eq_one_of_ne (p : ℕ) (hp : p.Prime) (hl : l ≠ p) : ‖(p : ℚ_[l])‖ = 1 := by
  have e : ‖(p : ℚ_[l])‖ = ‖((p : ℤ) : ℤ_[l])‖ := by rw [PadicInt.norm_def]; push_cast; rfl
  have h1 : ‖((p : ℤ) : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ¬ ‖((p : ℤ) : ℤ_[l])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    intro h
    have : l ∣ p := by exact_mod_cast h
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp this)
  rw [e]; linarith [not_lt.mp h2]

theorem vec_eq_zero_of_forall_norm_le_pow {n : ℕ} (V : Vec2 n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, ∀ i, ‖V i‖ ≤ C * (l : ℝ) ^ (-(j : ℤ))) : V = 0 := by
  funext i
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_real4)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖V i‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j i; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem entryNormLe_sub_comm {n : ℕ} (X Y : SquareMatrix n ℚ_[l]) (ε : ℝ) (h : EntriesBounded2 ε (X - Y)) : EntriesBounded2 ε (Y - X) := fun a b => by
  rw [show (Y - X) a b = -((X - Y) a b) by simp, norm_neg]; exact h a b

theorem entryNormLe_padicCast_of_eqv {n : ℕ} (p N : ℕ) (hNormOne8 : ‖(p : ℚ_[l])‖ = 1) (X Y : SquareMatrix n ℚ) (h : Transfer4.Eqv p N X Y) :
    EntriesBounded2 ‖(N : ℚ_[l])‖ (E.toPadicSquareMatrix (l := l) X - E.toPadicSquareMatrix (l := l) Y) := by
  obtain ⟨j', A, hA⟩ := h
  intro a b
  have h1 := congrFun (congrFun hA a) b
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (Rat.cast : ℚ → ℚ_[l]) h1
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast] at h2
  have hz : ((Transfer4.queryKey A a b : ℚ) : ℚ_[l]) = ((A a b : ℤ) : ℚ_[l]) := by simp [Transfer4.queryKey]
  rw [hz] at h2
  have hn := congrArg norm h2
  rw [norm_mul, norm_mul, norm_pow, hNormOne8, one_pow, one_mul] at hn
  show ‖((X a b : ℚ) : ℚ_[l]) - ((Y a b : ℚ) : ℚ_[l])‖ ≤ _
  rw [hn]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

theorem padic_galois_comparison_intertwiner : LocalAlignmentMatrices := by
  intro D C k y R σ p v r₀ γ c delta e x w 𝔱 δ₀ δ hp hγ hL l _ hl
  have hpp : p.Prime := v.hp.1
  have hLPos : 0 < l := (Fact.out : l.Prime).pos
  have hLogTPowers : ∀ j : ℕ, Transfer4.logT p (3 * l ^ j) := fun j =>
    ⟨Nat.mul_pos (by norm_num) (pow_pos hLPos j), dvd_mul_right 3 _,
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_three hpp).mpr (by omega),
        Nat.Coprime.pow_left j ((Nat.coprime_primes (Fact.out) hpp).mpr hl)⟩⟩
  have hDvd20 : ∀ j j', j ≤ j' → 3 * l ^ j ∣ 3 * l ^ j' := fun j j' h => mul_dvd_mul_left 3 (pow_dvd_pow l h)
  have hLevelProperties := hL.action_entry_compatible
  have hWMemCongruence : ∀ M, Transfer4.logT p M → w M ∈ D.level2 3 := fun M hM => (hLevelProperties M hM).1
  have hcmp : ∀ j j', j ≤ j' → sameValueAt (l ^ j) (w (3 * l ^ j)).1 (w (3 * l ^ j')).1 := fun j j' h =>
    congr_of_dvd3 (l ^ j) (3 * l ^ j) (dvd_mul_left _ _) _ _ ((hLevelProperties _ (hLogTPowers j)).2 _ (hLogTPowers j') (hDvd20 j j' h))
  obtain ⟨Z, hDataZ⟩ := exists_padicInt_matrix_limit (l := l) (fun j => (w (3 * l ^ j)).1) hcmp
  obtain ⟨inverseLimit, hInverseLimit⟩ := exists_padicInt_matrix_limit (l := l) (fun j => ((w (3 * l ^ j))⁻¹).1) (fun j j' h => congr_inv _ _ _ (hcmp j j' h))
  have hZMulInv2 : Z * inverseLimit = 1 := by
    apply matrix_eq_of_forall_padicIntQuotMk_eq; intro j
    rw [map_mul, hDataZ j, hInverseLimit j, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  have hInvMulZ : inverseLimit * Z = 1 := mul_eq_one_comm.mp hZMulInv2
  set zCast : SquareMatrix D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix Z with hInvDef4
  set zInvCast : SquareMatrix D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix inverseLimit with hZInvCast
  have hCastMulInv : zCast * zInvCast = 1 := by rw [hInvDef4, hZInvCast, ← map_mul, hZMulInv2, map_one]
  have hCastInvMul : zInvCast * zCast = 1 := by rw [hInvDef4, hZInvCast, ← map_mul, hInvMulZ, map_one]
  have hEntry4 : ∀ a b, zCast a b = ((Z a b : ℤ_[l]) : ℚ_[l]) := fun a b => rfl
  have hZCastCoeffLeOne : EntriesBounded2 1 zCast := fun a b => by rw [hEntry4, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  have hZCastApprox : ∀ M, Transfer4.logT p M → EntriesBounded2 ‖(M : ℚ_[l])‖ (zCast - E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (w M).1)) := by
    intro M hM
    obtain ⟨e', -, hle, hnorm⟩ := exists_padic_exponent_dvd_norm_le (l := l) M hM.1
    have hM' : Transfer4.logT p (M * (3 * l ^ e')) := ⟨Nat.mul_pos hM.1 (hLogTPowers e').1, dvd_mul_of_dvd_left hM.2.1 _,
      Nat.coprime_mul_iff_left.mpr ⟨hM.2.2, (hLogTPowers e').2.2⟩⟩
    intro a b
    have hEntry9 : (zCast - E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (w M).1) : SquareMatrix D.n ℚ_[l]) a b =
        ((Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
      rw [Matrix.sub_apply, hEntry4, padicCast_intCast_apply]; push_cast; rfl
    rw [hEntry9]; apply hnorm
    have h1 : ‖Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      have := congrFun (congrFun (hDataZ e') a) b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
      exact (padicIntQuotMk_eq_iff_norm_sub_le e' _ _).mp this
    have h2 : ‖((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      have c1 := (hLevelProperties _ (hLogTPowers e')).2 _ hM' (dvd_mul_left _ _) a b
      have c2 := (hLevelProperties _ hM).2 _ hM' (dvd_mul_right _ _) a b
      rw [Matrix.sub_apply] at c1 c2
      have d1 : (l : ℤ) ^ e' ∣ (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by push_cast; exact Dvd.intro_left _ rfl) c1
      have d2 : (l : ℤ) ^ e' ∣ (w M).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by exact_mod_cast hle) c2
      have := dvd_sub d1 d2
      rw [show (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b - ((w M).1 a b - (w (M * (3 * l ^ e'))).1 a b)
        = (w (3 * l ^ e')).1 a b - (w M).1 a b by ring] at this
      exact_mod_cast this
    have : Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) = (Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])) +
        ((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l]) := by push_cast; ring
    rw [this]; exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)
  have hZPreservesLattice : ∀ i, isAdAutomorphAtBasis D.L ℤ_[l] Z i := by
    intro i; unfold isAdAutomorphAtBasis
    apply matrix_eq_of_forall_padicIntQuotMk_eq; intro j
    rw [mapMatrix_isAdAutomorphAtBasis_iff, hDataZ j, padicIntQuotMk_mapMatrix_intCast, ← mapMatrix_isAdAutomorphAtBasis_iff, ← padicIntQuotMk_mapMatrix_intCast, ← padicIntQuotMk_mapMatrix_intCast,
      (mem_principalCongruence_spec D 3 _ (hWMemCongruence _ (hLogTPowers j))).1]
  have hZCastAdmissible : hHeightAux4 D.L zCast := by
    refine ⟨⟨⟨⟨zCast, zInvCast, hCastMulInv, hCastInvMul⟩, rfl⟩, fun index => ?_⟩, hZCastCoeffLeOne, ?_⟩
    · apply mul_ad_eq_of_isAdAutomorphAtBasis; intro i
      exact (mapMatrix_isAdAutomorphAtBasis_iff D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (hZPreservesLattice i))
    · rw [Matrix.inv_eq_right_inv hCastMulInv]; intro a b
      show ‖((inverseLimit a b : ℤ_[l]) : ℚ_[l])‖ ≤ 1
      rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _

  have hZCastCommutes : ∀ ω ∈ W.boundedIntegralGeneratorData D, zCast * E.toPadicSquareMatrix (l := l) ω = E.toPadicSquareMatrix (l := l) ω * zCast := by
    intro ω hω
    obtain ⟨d, hd, f, hf⟩ := exists_common_denom_rat_vec (fun entry : Fin D.n × Fin D.n => ω entry.1 entry.2)
    set Ω : SquareMatrix D.n ℤ := Matrix.of fun i j => f (i, j) with hOmegaDef
    have hCast6 : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
    have hcomm : ∀ j, (w (3 * l ^ j)).1 * Ω = Ω * (w (3 * l ^ j)).1 := by
      intro j
      have h := commute_adCentralizer_of_congr_three D _ (hWMemCongruence _ (hLogTPowers j)) ω hω
      apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
      show (Int.castRingHom ℚ).mapMatrix ((w (3 * l ^ j)).1 * Ω) = (Int.castRingHom ℚ).mapMatrix (Ω * (w (3 * l ^ j)).1)
      rw [map_mul, map_mul, hCast6, Matrix.mul_smul, Matrix.smul_mul, h]
    have hZMap : Z * (Int.castRingHom ℤ_[l]).mapMatrix Ω = (Int.castRingHom ℤ_[l]).mapMatrix Ω * Z := by
      apply matrix_eq_of_forall_padicIntQuotMk_eq; intro j
      set q := (padicIntQuotMk l j).mapMatrix (m := Fin D.n)
      set ci := (Int.castRingHom ℤ_[l]).mapMatrix (m := Fin D.n)
      calc q (Z * ci Ω) = q Z * q (ci Ω) := map_mul _ _ _
        _ = q (ci (w (3 * l ^ j)).1) * q (ci Ω) := by rw [hDataZ j]
        _ = q (ci ((w (3 * l ^ j)).1 * Ω)) := by rw [map_mul ci, map_mul q]
        _ = q (ci (Ω * (w (3 * l ^ j)).1)) := by rw [hcomm j]
        _ = q (ci Ω) * q (ci (w (3 * l ^ j)).1) := by rw [map_mul ci, map_mul q]
        _ = q (ci Ω * Z) := by rw [map_mul q, hDataZ j]
    have hOmegaCast : (PadicInt.Coe.ringHom).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix Ω) = (d : ℚ_[l]) • E.toPadicSquareMatrix (l := l) ω := by
      ext i j
      have h := congrArg (Rat.cast : ℚ → ℚ_[l]) (hf (i, j))
      push_cast at h
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, E.toPadicSquareMatrix, smul_eq_mul, Ω, Matrix.of_apply]
      rw [← h]; rfl
    have := congrArg (PadicInt.Coe.ringHom).mapMatrix hZMap
    rw [map_mul, map_mul, hOmegaCast, ← hInvDef4, Matrix.mul_smul, Matrix.smul_mul] at this
    exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ_[l]) ≠ 0) this
  have hlim := R.lim σ γ hγ l
  have hRhoCoeffLeOne : EntriesBounded2 1 (R.ϱ l σ) := hlim.1.2.1
  have hZCastIntertwines : zCast * E.toPadicSquareMatrix (l := l) δ ^ e = R.ϱ l σ ^ (c * e) * zCast := by
    set Δ := E.toPadicSquareMatrix (l := l) δ ^ e with hDeltaDef2
    set ϱ := R.ϱ l σ with hRhoDef3
    set K₀ : ℝ := 1 + ∑ a, ∑ b, ‖Δ a b‖ with hKZeroDef
    have hDeltaNormSumNonneg : 0 ≤ ∑ a, ∑ b, ‖Δ a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hK₀ : 1 ≤ K₀ := by linarith
    have hΔ : EntriesBounded2 K₀ Δ := fun a b => by
      have h1 : ‖Δ a b‖ ≤ ∑ b', ‖Δ a b'‖ :=
        Finset.single_le_sum (f := fun b' => ‖Δ a b'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b', ‖Δ a b'‖ ≤ ∑ a', ∑ b', ‖Δ a' b'‖ := Finset.single_le_sum (f := fun a' => ∑ b', ‖Δ a' b'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      linarith
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_entryNormLe_pow _ K₀; intro j
    have hN : 0 < 3 * l ^ j := (hLogTPowers j).1
    have hε := padic_norm_three_mul_pow_le (l := l) j
    have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
    have hlj : 0 ≤ (l : ℝ) ^ (-(j : ℤ)) := by positivity
    set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with hEpsDef
    set w' := E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (w (3 * l ^ j)).1) with hwPrimeDef
    set g' := E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (γ (3 * l ^ j))) with hGPrimeDef
    have hW' : EntriesBounded2 ε (zCast - w') := hZCastApprox _ (hLogTPowers j)
    have hg' : EntriesBounded2 ε (ϱ - g') := hlim.2 _ hN
    have hw1 : EntriesBounded2 1 w' := entryNormLe_one_padicCast_intCast _
    have hg1 : EntriesBounded2 1 g' := entryNormLe_one_padicCast_intCast _
    have hX : w' * Δ = E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (w (3 * l ^ j)).1 * δ ^ e) := by
      show (Rat.castHom ℚ_[l]).mapMatrix _ * (Rat.castHom ℚ_[l]).mapMatrix δ ^ e = (Rat.castHom ℚ_[l]).mapMatrix _
      rw [map_mul, map_pow]
    have hY : g' ^ (c * e) * w' = E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (γ (3 * l ^ j) ^ (c * e) * (w (3 * l ^ j)).1)) := by
      show ((Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)) ^ (c * e) *
          (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _) =
        (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)
      rw [map_mul, map_mul, map_pow, map_pow]
    have hApproxErrorBound : EntriesBounded2 ε (w' * Δ - g' ^ (c * e) * w') := by
      rw [hX, hY]; exact entryNormLe_padicCast_of_eqv p _ (padic_norm_prime_eq_one_of_ne p hpp hl) _ _ (hL.frob.2.2.2.2.2.2.2 _ (hLogTPowers j))
    have hErrorDecomposition : zCast * Δ - ϱ ^ (c * e) * zCast = (zCast - w') * Δ + (w' * Δ - g' ^ (c * e) * w') +
        (g' ^ (c * e) - ϱ ^ (c * e)) * w' + ϱ ^ (c * e) * (w' - zCast) := by noncomm_ring
    rw [hErrorDecomposition]
    have hDiffMulDeltaBound := entryNormLe_mul _ _ _ _ hε0 (by linarith) hW' hΔ
    have hPowerDiffMulWBound := entryNormLe_mul _ _ _ _ hε0 zero_le_one
      (entryNormLe_pow_sub_pow g' ϱ ε hε0 hg1 hRhoCoeffLeOne (entryNormLe_sub_comm _ _ _ hg') (c * e)) hw1
    have hRhoPowMulDiffBound := entryNormLe_mul _ _ _ _ zero_le_one hε0 (entryNormLe_pow_one ϱ hRhoCoeffLeOne (c * e)) (entryNormLe_sub_comm _ _ _ hW')
    have hTotalErrorBound := entryNormLe_add _ _ _ _ (entryNormLe_add _ _ _ _ (entryNormLe_add _ _ _ _ hDiffMulDeltaBound hApproxErrorBound) hPowerDiffMulWBound) hRhoPowMulDiffBound
    apply entryNormLe_mono _ _ _ _ hTotalErrorBound
    simp only [mul_one, one_mul]
    have t1 : ε * K₀ ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    have t2 : ε ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    exact max_le (max_le (max_le t1 t2) t2) t2
  have hRhoFixesImages : ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ zCast *ᵥ GeometricPointStabilizers.indexMap2 (l := l) a = zCast *ᵥ GeometricPointStabilizers.indexMap2 (l := l) a := by
    intro a ha
    obtain ⟨d, hd, f, hf⟩ := exists_common_denom_rat_vec a
    have hcf : matrixCentralizer f = (d : ℚ) • a := by funext i; simp [matrixCentralizer, hf]
    have hca : matrixCentralizer f ∈ 𝔱 := by rw [hcf]; exact Submodule.smul_mem _ _ ha
    set u : Vec2 D.n ℚ_[l] := GeometricPointStabilizers.indexMap2 (l := l) (matrixCentralizer f) with huEq
    have hu : u = (d : ℚ_[l]) • GeometricPointStabilizers.indexMap2 (l := l) a := by
      funext i; simp [u, GeometricPointStabilizers.indexMap2, matrixCentralizer, hf]
    have hui : u = (Int.castRingHom ℚ_[l]) ∘ f := by funext i; simp [u, GeometricPointStabilizers.indexMap2, matrixCentralizer]
    have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by rw [hui]; exact Padic.norm_int_le_one _
    have hV : R.ϱ l σ *ᵥ (zCast *ᵥ u) - zCast *ᵥ u = 0 := by
      apply vec_eq_zero_of_forall_norm_le_pow _ 1; intro j
      have hN : 0 < 3 * l ^ j := (hLogTPowers j).1
      have hε := padic_norm_three_mul_pow_le (l := l) j
      have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
      set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with hEpsDef
      set w' := E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (w (3 * l ^ j)).1) with hwPrimeDef
      set g' := E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (γ (3 * l ^ j))) with hGPrimeDef
      have hW' : EntriesBounded2 ε (zCast - w') := hZCastApprox _ (hLogTPowers j)
      have hg' : EntriesBounded2 ε (R.ϱ l σ - g') := hlim.2 _ hN
      have hw1 : EntriesBounded2 1 w' := entryNormLe_one_padicCast_intCast _
      have hFixedErrorDecomposition : R.ϱ l σ *ᵥ (zCast *ᵥ u) - zCast *ᵥ u = R.ϱ l σ *ᵥ ((zCast - w') *ᵥ u) + (R.ϱ l σ - g') *ᵥ (w' *ᵥ u) +
          (g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) + (w' - zCast) *ᵥ u := by
        simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
      have hint : g' *ᵥ (w' *ᵥ u) - w' *ᵥ u = (Int.castRingHom ℚ_[l]) ∘
          (γ (3 * l ^ j) *ᵥ (w (3 * l ^ j)).1 *ᵥ f - (w (3 * l ^ j)).1 *ᵥ f) := by
        rw [hGPrimeDef, hwPrimeDef, padicCast_intCast_eq_mapMatrix, padicCast_intCast_eq_mapMatrix, hui, ← ringHom_comp_mulVec, ← ringHom_comp_mulVec]
        funext i; simp
      intro i
      rw [hFixedErrorDecomposition]
      have t1 := norm_mulVec_le_of_entryNormLe _ _ _ _ zero_le_one (mul_nonneg hε0 zero_le_one) hRhoCoeffLeOne
        (norm_mulVec_le_of_entryNormLe _ _ _ _ hε0 zero_le_one hW' hu1) i
      have t2 := norm_mulVec_le_of_entryNormLe _ _ _ _ hε0 (mul_nonneg zero_le_one zero_le_one) hg'
        (norm_mulVec_le_of_entryNormLe _ _ _ _ zero_le_one zero_le_one hw1 hu1) i
      have hFixedErrorCoord : ‖(g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) i‖ ≤ ε := by
        rw [hint]
        obtain ⟨t, ht⟩ := hL.fix _ (hLogTPowers j) f hca i
        simp only [Function.comp_apply, Pi.sub_apply] at ht ⊢
        rw [ht, map_mul, norm_mul]
        exact mul_le_of_le_one_right hε0 (by simpa using Padic.norm_int_le_one (p := l) t)
      have hDiffMulVecBound := norm_mulVec_le_of_entryNormLe _ _ _ _ hε0 zero_le_one (entryNormLe_sub_comm _ _ _ hW') hu1 i
      simp only [Pi.add_apply]
      refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le
        ((Padic.nonarchimedean _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · linarith
      · linarith
      · linarith
      · linarith
    rw [hu, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub] at hV
    exact sub_eq_zero.mp ((smul_eq_zero.mp hV).resolve_left (by exact_mod_cast hd.ne'))
  exact ⟨zCast, hZCastApprox, hZCastAdmissible, hZCastCommutes, hZCastIntertwines, hRhoFixesImages⟩
end main

end PureShimura2.EffectiveLieBound
