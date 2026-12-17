/- Reading edition
Builds ℓ-adic representations of a fixing subgroup of complex automorphisms by taking
p-adic limits of compatible integral congruence families, using level-three rigidity of
torsion-free integral matrices that preserve the adjoint action.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix
open GeometricPointStabilizers (hHeightAux4 EntriesBounded2)

theorem congr_mod_iff_zmod_map_eq {n : ℕ} (N : ℕ) (A B : SquareMatrix n ℤ) :
    sameValueAt N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem intertwines_and_congr_one_of_mem_level (D : Datum2) (M : ℕ) (γ : IntGL D.n) (h : γ ∈ D.level2 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ sameValueAt M γ.1 1 := by
  unfold Datum2.level2 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [congr_mod_iff_zmod_map_eq] at hx hy ⊢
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
    · rw [congr_mod_iff_zmod_map_eq] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem det_ne_zero_of_scalar_mod_three {n : ℕ} (S : SquareMatrix n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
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

theorem eq_zero_of_mul_eq_zero_of_det_ne_zero {n : ℕ} (A S : SquareMatrix n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem three_smul_zmod_three_eq_zero {n : ℕ} (Y : SquareMatrix n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem eq_one_of_congr_three_of_cube_eq_one {n : ℕ} (δ : IntGL n) (h1 : sameValueAt 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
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
    apply det_ne_zero_of_scalar_mod_three _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, three_smul_zmod_three_eq_zero, three_smul_zmod_three_eq_zero, map_one]; simp
  have hB0 := eq_zero_of_mul_eq_zero_of_det_ne_zero _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem eq_one_of_congr_three_of_finite_order {n : ℕ} (γ : IntGL n) (h1 : sameValueAt 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply eq_one_of_congr_three_of_cube_eq_one
        · rw [congr_mod_iff_zmod_map_eq] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := det_ne_zero_of_scalar_mod_three (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [congr_mod_iff_zmod_map_eq, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_det_ne_zero _ _ hd hS))

theorem ad_add8 {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x z : Vec2 n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem ad_smul10 {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (t : R) (x : Vec2 n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem ad_map_ring_hom {n : ℕ} (L : LieLattice2 n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Vec2 n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def adLinearMap2 {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] : Vec2 n R →ₗ[R] SquareMatrix n R where
  toFun := ad L R
  map_add' := ad_add8 L R
  map_smul' := ad_smul10 L R

theorem intertwines_ad_cast {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (γ : SquareMatrix n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : Vec2 n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (adLinearMap2 L R) =
      (LinearMap.mulRight R g).comp ((adLinearMap2 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, adLinearMap2, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : Vec2 n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : Vec2 n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : Vec2 n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, ad_map_ring_hom, ad_map_ring_hom, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [adLinearMap2] using this

theorem dot_killing_eq_trace_ad_mul {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x z : Vec2 n R) :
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

theorem twisted_form_invariant_of_fixed (D : Datum2) (δ : IntGL D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : Vec2 D.n ℝ) (hy : act2 δ y = y) (x : Vec2 D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.twistedKillingForm y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.twistedKillingForm y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hAdjoint := intertwines_ad_cast D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [hAdjoint, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [hAdjoint, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (killingMatrix2 D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (killingMatrix2 D.L ℝ *ᵥ v) := by
    intro u v
    rw [dot_killing_eq_trace_ad_mul, dot_killing_eq_trace_ad_mul, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have hCommuteG : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold Datum2.twistedKillingForm
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCommuteG], hB]

theorem exists_coercive_const_of_pos_def {n : ℕ} (P : SquareMatrix n ℝ) (hP : P.PosDef) :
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

theorem exists_pow_eq_one_of_bounded_powers {n : ℕ} (γ : IntGL n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : SquareMatrix n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem eq_one_of_level_three_fixes_point (D : Datum2) (γ : IntGL D.n) (hγ : γ ∈ D.level2 3) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (h : act2 γ y = y) :
    γ = 1 := by
  have h3 := (intertwines_and_congr_one_of_mem_level D 3 γ hγ).2
  have hyMem : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := exists_coercive_const_of_pos_def (D.twistedKillingForm y) hyMem.2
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
    have hl := (intertwines_and_congr_one_of_mem_level D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := twisted_form_invariant_of_fixed D (γ ^ k) hl y (hPowFix k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have hvEntry : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have hAbsLeNorm : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : Vec2 D.n ℝ) ⬝ᵥ (D.twistedKillingForm y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : Vec2 D.n ℝ) ⬝ᵥ (D.twistedKillingForm y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := exists_coercive_const_of_pos_def (D.twistedKillingForm y) hyMem.2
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
  obtain ⟨m, hm, hmSpec⟩ := exists_pow_eq_one_of_bounded_powers γ _ hb
  exact eq_one_of_congr_three_of_finite_order γ h3 m hm hmSpec

section canon
variable {D : Datum2} (C : D.ThetaFamilyData)

theorem congr_one_mul {n : ℕ} (N : ℕ) (A B : SquareMatrix n ℤ) (hA : sameValueAt N A 1) (hB : sameValueAt N B 1) : sameValueAt N (A * B) 1 := by
  rw [congr_mod_iff_zmod_map_eq] at *; rw [map_mul, hA, hB, map_one, mul_one]

theorem congr_mod_of_dvd {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : SquareMatrix n ℤ) (hA : sameValueAt M A B) : sameValueAt N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem congr_mod_trans {n : ℕ} (N : ℕ) (A B E : SquareMatrix n ℤ) (h1 : sameValueAt N A B) (h2 : sameValueAt N B E) : sameValueAt N A E := by
  rw [congr_mod_iff_zmod_map_eq] at *; rw [h1, h2]

theorem congr_mod_symm {n : ℕ} (N : ℕ) (A B : SquareMatrix n ℤ) (h1 : sameValueAt N A B) : sameValueAt N B A := by
  rw [congr_mod_iff_zmod_map_eq] at *; rw [h1]

theorem level_subgroup_le_three_of_dvd (M : ℕ) (h : 3 ∣ M) : D.level2 M ≤ D.level2 3 := by
  unfold Datum2.level2; apply Subgroup.closure_mono
  intro γ hγ; exact ⟨hγ.1, congr_mod_of_dvd 3 M h _ _ hγ.2⟩

theorem action_inv_action8 (γ : IntGL D.n) (y : Vec2 D.n ℝ) : act2 γ⁻¹ (act2 γ y) = y := by
  unfold act2
  show (γ⁻¹).1.map (Int.castRingHom ℝ) *ᵥ (γ.1.map (Int.castRingHom ℝ) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one] <;> simp

theorem related_conj_of_ratios_fixed {κ : Type} (x : κ → ℂ) (hx : x ≠ 0) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ i j, σ (x i / x j) = x i / x j) : Siegel2.NonzeroScalarProportional x (fun i => σ (x i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hSigmaNe : σ (x j) ≠ 0 := by simpa using hj
  refine ⟨σ (x j) / x j, div_ne_zero hSigmaNe hj, ?_⟩
  funext i
  have h := hσ i j
  rw [map_div₀] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination h

theorem related_trans3 {κ : Type} (x y z : κ → ℂ) (h1 : Siegel2.NonzeroScalarProportional x y) (h2 : Siegel2.NonzeroScalarProportional y z) : Siegel2.NonzeroScalarProportional x z := by
  obtain ⟨s, hs, rfl⟩ := h1; obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem congr_of_two_power_families (σ : ℂ ≃+* ℂ) (y : Vec2 D.n ℝ) (u u' : ℕ → SquareMatrix D.n ℤ) (hu : C.GaloisCompatibleData σ y y u)
    (hu' : C.GaloisCompatibleData σ y y u') (N : ℕ) (hN : 0 < N) : sameValueAt N (u N) (u' N) := by
  obtain ⟨u'', h'', hinv⟩ := C.inv σ y y u' hu'
  have hm := C.mul σ σ.symm y y y u u'' hu h''
  rw [RingEquiv.self_trans_symm] at hm
  have hy := (C.wf _ _ _ _ hu).1
  obtain ⟨γ, hγ, hAct4, hcg⟩ := (C.one y hy y _).mp hm
  have h1 : γ = 1 := eq_one_of_level_three_fixes_point D γ hγ y hy hAct4.symm
  subst h1
  have e1 := hcg N hN; have e2 := hinv N hN
  rw [congr_mod_iff_zmod_map_eq] at e1 e2 ⊢
  rw [map_mul, Units.val_one] at e1; rw [map_mul, map_one] at e2
  have hMulOne := mul_eq_one_comm.mp e2
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N) = (Int.castRingHom (ZMod N)).mapMatrix (u' N) *
        ((Int.castRingHom (ZMod N)).mapMatrix (u'' N) * (Int.castRingHom (ZMod N)).mapMatrix (u N)) := by
          rw [← mul_assoc, hMulOne, one_mul]
    _ = _ := by rw [e1, map_one, mul_one]

theorem exists_family_congr_one_of_fixed_values (σ : ℂ ≃+* ℂ) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (M : ℕ) (hM : 0 < M) (h3 : 3 ∣ M)
    (hζ : σ (C.ζ M) = C.ζ M) (hr : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) :
    ∃ u, C.GaloisCompatibleData σ y y u ∧ sameValueAt M (u M) 1 := by
  obtain ⟨hex, hconj⟩ := C.ex M σ hM h3 hζ
  obtain ⟨y', u, hu, hcg⟩ := hex y hy
  have hc := hconj y y' u hu hcg
  have hb := (C.base M hM h3).1
  have hθ : C.θ M y ≠ 0 := hb.model.ne y hy
  have hp : Siegel2.NonzeroScalarProportional (C.θ M y) (C.θ M y') := related_trans3 _ _ _ (related_conj_of_ratios_fixed _ hθ σ hr) hc.2.2
  obtain ⟨γ, hγ, hy'⟩ := (hb.sep y hy y' hc.2.1).mp hp
  have hInvMem : γ⁻¹ ∈ D.level2 3 := level_subgroup_le_three_of_dvd M h3 (Subgroup.inv_mem _ hγ)
  have hr' : C.GaloisCompatibleData (RingEquiv.refl ℂ) y' y (fun _ => (γ⁻¹).1) :=
    (C.one y' hc.2.1 y _).mpr ⟨γ⁻¹, hInvMem, by rw [hy', action_inv_action8], fun N _ => fun i j => by simp⟩
  have hm := C.mul σ (RingEquiv.refl ℂ) y y' y u _ hu hr'
  have e : σ.trans (RingEquiv.refl ℂ) = σ := RingEquiv.ext fun _ => rfl
  rw [e] at hm
  exact ⟨_, hm, congr_one_mul M _ _ (intertwines_and_congr_one_of_mem_level D M _ (Subgroup.inv_mem _ hγ)).2 hcg⟩

theorem fixing_subgroup_fixes_mem (k : E.ComplexSubfield) (σ : hgLe2 k) (a : ℂ) (ha : a ∈ k) : σ.1 a = a := by
  have := (mem_fixingSubgroup_iff IsIntegralAutomorph).mp σ.2 a ha
  exact this

theorem exists_family_congr_three_of_fixing (k : E.ComplexSubfield) (y : Vec2 D.n ℝ) (hk : C.Support2 k y) (σ : hgLe2 k) : ∃ u, C.GaloisCompatibleData σ.1 y y u ∧ sameValueAt 3 (u 3) 1 :=
  exists_family_congr_one_of_fixed_values C σ.1 y hk.1 3 (by norm_num) dvd_rfl (fixing_subgroup_fixes_mem k σ _ hk.2.2.1)
    (fun i j => fixing_subgroup_fixes_mem k σ _ (hk.2.2.2 i j))

end canon

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev reduceModPow (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem reduce_eq_iff_norm_sub_le (j : ℕ) (a b : ℤ_[l]) : reduceModPow l j a = reduceModPow l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem reduce_int_eq_of_dvd_sub (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : reduceModPow l j (a : ℤ_[l]) = reduceModPow l j b := by
  rw [reduce_eq_iff_norm_sub_le, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem one_lt_prime_cast4 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem eq_zero_of_reductions_zero (a : ℤ_[l]) (h : ∀ j, reduceModPow l j a = reduceModPow l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (reduce_eq_iff_norm_sub_le j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_cast4)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem matrix_eq_of_reductions_eq {n : ℕ} (A B : SquareMatrix n ℤ_[l]) (h : ∀ j, (reduceModPow l j).mapMatrix A = (reduceModPow l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply eq_zero_of_reductions_zero; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem reduce_cast_eq_of_congr_pow {n : ℕ} (j : ℕ) (A B : SquareMatrix n ℤ) (h : sameValueAt (l ^ j) A B) :
    (reduceModPow l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (reduceModPow l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply reduce_int_eq_of_dvd_sub; simpa [Matrix.sub_apply] using h a b

theorem exists_padic_limit_of_compatible (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, reduceModPow l j z = reduceModPow l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_prime_cast4 (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (reduce_eq_iff_norm_sub_le j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem exists_padic_matrix_limit2 {n : ℕ} (v : ℕ → SquareMatrix n ℤ) (hWitness : ∀ j j', j ≤ j' → sameValueAt (l ^ j) (v j) (v j')) :
    ∃ Z : SquareMatrix n ℤ_[l], ∀ j, (reduceModPow l j).mapMatrix Z = (reduceModPow l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, reduceModPow l j z = reduceModPow l j (v j a b) := fun a b =>
    exists_padic_limit_of_compatible (fun j => v j a b) (fun j j' h => by
      have := hWitness j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z hDataZ using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using hDataZ a b j

theorem exists_prime_pow_exponent_norm_le (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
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

def intertwinesAdAt (R : Type) [CommRing R] (g : SquareMatrix n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem ring_hom_comp_single {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : Vec2 n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem ring_hom_comp_mulVec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : SquareMatrix n R) (v : Vec2 n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem map_intertwine_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : SquareMatrix n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      intertwinesAdAt L S (f.mapMatrix g) i := by
  unfold intertwinesAdAt
  rw [map_mul, map_mul, ← ad_map_ring_hom, ← ad_map_ring_hom, ring_hom_comp_mulVec, ring_hom_comp_single]

theorem intertwines_ad_of_basis (R : Type) [CommRing R] (g : SquareMatrix n R) (hb : ∀ i, intertwinesAdAt L R g i) (x : Vec2 n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (adLinearMap2 L R) =
      (LinearMap.mulRight R g).comp ((adLinearMap2 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, adLinearMap2, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [adLinearMap2] using this
end minimalBreakpoints

section build
variable {D : Datum2} (C : D.ThetaFamilyData) (k : E.ComplexSubfield) (y : Vec2 D.n ℝ) (hk : C.Support2 k y)

def chosenFamily2 (σ : hgLe2 k) : ℕ → SquareMatrix D.n ℤ := Classical.choose (exists_family_congr_three_of_fixing C k y hk σ)

theorem chosen_family_spec (σ : hgLe2 k) : C.GaloisCompatibleData σ.1 y y (chosenFamily2 C k y hk σ) :=
  (Classical.choose_spec (exists_family_congr_three_of_fixing C k y hk σ)).1

theorem chosen_family_compatible (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) :
    ∀ j j', j ≤ j' → sameValueAt (l ^ j) (chosenFamily2 C k y hk σ (l ^ j)) (chosenFamily2 C k y hk σ (l ^ j')) := fun j j' h =>
  (C.wf _ _ _ _ (chosen_family_spec C k y hk σ)).2.2.2.1 (l ^ j) (l ^ j')
    (pow_pos (Fact.out : l.Prime).pos _) (pow_dvd_pow l h)

def padicIntLimit (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) : SquareMatrix D.n ℤ_[l] :=
  Classical.choose (exists_padic_matrix_limit2 (fun j => chosenFamily2 C k y hk σ (l ^ j)) (chosen_family_compatible C k y hk l σ))

theorem reduce_cast_comp {n : ℕ} (l j : ℕ) [Fact l.Prime] (A : SquareMatrix n ℤ) :
    (reduceModPow l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((reduceModPow l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem padic_limit_reduce_eq_family (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) (u : ℕ → SquareMatrix D.n ℤ) (hu : C.GaloisCompatibleData σ.1 y y u) (j : ℕ) :
    (reduceModPow l j).mapMatrix (padicIntLimit C k y hk l σ) = (reduceModPow l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (u (l ^ j))) := by
  have hs := (Classical.choose_spec (exists_padic_matrix_limit2 (fun j => chosenFamily2 C k y hk σ (l ^ j)) (chosen_family_compatible C k y hk l σ))) j
  exact hs.trans (reduce_cast_eq_of_congr_pow j _ _ (congr_of_two_power_families C σ.1 y _ _ (chosen_family_spec C k y hk σ) hu (l ^ j) (pow_pos (Fact.out : l.Prime).pos _)))

theorem padic_limit_mul (l : ℕ) [Fact l.Prime] (σ τ : hgLe2 k) :
    padicIntLimit C k y hk l (σ * τ) = padicIntLimit C k y hk l σ * padicIntLimit C k y hk l τ := by
  have hm : C.GaloisCompatibleData (σ * τ).1 y y (fun N => chosenFamily2 C k y hk σ N * chosenFamily2 C k y hk τ N) :=
    C.mul τ.1 σ.1 y y y _ _ (chosen_family_spec C k y hk τ) (chosen_family_spec C k y hk σ)
  apply matrix_eq_of_reductions_eq; intro j
  rw [padic_limit_reduce_eq_family C k y hk l _ _ hm j]; simp only [map_mul]
  rw [padic_limit_reduce_eq_family C k y hk l σ _ (chosen_family_spec C k y hk σ) j, padic_limit_reduce_eq_family C k y hk l τ _ (chosen_family_spec C k y hk τ) j]

theorem padic_limit_one (l : ℕ) [Fact l.Prime] : padicIntLimit C k y hk l 1 = 1 := by
  have hm : C.GaloisCompatibleData (1 : hgLe2 k).1 y y (fun _ => 1) :=
    (C.one y hk.1 y _).mpr ⟨1, Subgroup.one_mem _, by simp [act2], fun N _ => fun i j => by simp⟩
  apply matrix_eq_of_reductions_eq; intro j
  rw [padic_limit_reduce_eq_family C k y hk l _ _ hm j]; simp

theorem padic_limit_intertwines_basis (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) (i : Fin D.n) : intertwinesAdAt D.L ℤ_[l] (padicIntLimit C k y hk l σ) i := by
  unfold intertwinesAdAt
  apply matrix_eq_of_reductions_eq; intro j
  rw [map_intertwine_iff, padic_limit_reduce_eq_family C k y hk l σ _ (chosen_family_spec C k y hk σ) j, reduce_cast_comp, ← map_intertwine_iff, ← reduce_cast_comp,
    ← reduce_cast_comp]
  exact reduce_cast_eq_of_congr_pow j _ _ ((C.wf _ _ _ _ (chosen_family_spec C k y hk σ)).2.2.2.2 (l ^ j)
    (pow_pos (Fact.out : l.Prime).pos _) (Pi.single i 1)).1

def padicRepresentation (l : ℕ) [Fact l.Prime] : hgLe2 k →* SquareMatrix D.n ℚ_[l] where
  toFun σ := (PadicInt.Coe.ringHom).mapMatrix (padicIntLimit C k y hk l σ)
  map_one' := by simp only [padic_limit_one, map_one]
  map_mul' σ τ := by simp only [padic_limit_mul, map_mul]

theorem padic_rep_apply (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) (a b : Fin D.n) :
    padicRepresentation C k y hk l σ a b = ((padicIntLimit C k y hk l σ a b : ℤ_[l]) : ℚ_[l]) := rfl

theorem padic_rep_satisfies_lie_condition (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) : hHeightAux4 D.L (padicRepresentation C k y hk l σ) := by
  have h1 : padicRepresentation C k y hk l σ * padicRepresentation C k y hk l σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : padicRepresentation C k y hk l σ⁻¹ * padicRepresentation C k y hk l σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨⟨⟨⟨_, _, h1, h2⟩, rfl⟩, fun x => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · apply intertwines_ad_of_basis
    intro i
    exact (map_intertwine_iff D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (padic_limit_intertwines_basis C k y hk l σ i))
  · rw [padic_rep_apply, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  · rw [Matrix.inv_eq_right_inv h1, padic_rep_apply, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

theorem padic_rep_close_to_family (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) (u : ℕ → SquareMatrix D.n ℤ) (hu : C.GaloisCompatibleData σ.1 y y u) (N : ℕ) (hN : 0 < N) :
    EntriesBounded2 ‖(N : ℚ_[l])‖ (padicRepresentation C k y hk l σ - E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (u N))) := by
  obtain ⟨e, -, hle, hnorm⟩ := exists_prime_pow_exponent_norm_le (l := l) N hN
  intro a b
  have hEntryEq : (padicRepresentation C k y hk l σ - E.toPadicSquareMatrix (l := l) (Transfer4.queryKey (u N)) : SquareMatrix D.n ℚ_[l]) a b =
      ((padicIntLimit C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    rw [Matrix.sub_apply, padic_rep_apply]
    simp [E.toPadicSquareMatrix, Transfer4.queryKey, Matrix.map_apply]
  rw [hEntryEq]
  apply hnorm
  have h1 : ‖padicIntLimit C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    have := congrFun (congrFun (padic_limit_reduce_eq_family C k y hk l σ u hu e) a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    exact (reduce_eq_iff_norm_sub_le e _ _).mp this
  have h2 : ‖((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd]
    have := (C.wf _ _ _ _ hu).2.2.2.1 (l ^ e) N hN hle a b
    rw [Matrix.sub_apply] at this; exact_mod_cast this
  have : padicIntLimit C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) =
      (padicIntLimit C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])) + ((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l]) := by
    push_cast; ring
  rw [this]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

end build

section exists_finite_valuation_conditions

theorem countable_int_gl {D : Datum2} : Countable (IntGL D.n) := by
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  exact Function.Injective.countable (f := Units.val) fun a b h => Units.ext h

theorem mem_fixing_of_fixes (k : E.ComplexSubfield) (σ : IsIntegralAutomorph) (h : ∀ a ∈ k, σ a = a) : σ ∈ hgLe2 k :=
  (mem_fixingSubgroup_iff IsIntegralAutomorph).mpr fun a ha => h a ha

theorem exists_number_field_congr_one {D : Datum2} (C : D.ThetaFamilyData) (k : E.ComplexSubfield) (y : Vec2 D.n ℝ) (hk : C.Support2 k y) (N : ℕ) (hN : 0 < N) :
    ∃ k' : E.ComplexSubfield, FiniteDimensional ℚ k' ∧ ∀ σ ∈ hgLe2 k', ∃ u, C.GaloisCompatibleData σ y y u ∧ sameValueAt N (u N) 1 := by
  have hM : 0 < 3 * N := by omega
  have h3 : 3 ∣ 3 * N := dvd_mul_right 3 N
  have hy := hk.1
  have hb := C.base (3 * N) hM h3
  have hx : C.θ (3 * N) y ≠ 0 := hb.1.model.ne y hy
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  replace hc₀ : C.θ (3 * N) y c₀ ≠ 0 := hc₀
  haveI : FiniteDimensional ℚ k := hk.2.1
  have hZetaInt : IsIntegral ℚ (C.ζ (3 * N)) := hb.2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hZetaInt)
  set E' : E.ComplexSubfield := k ⊔ IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) with hEPrime
  haveI hSupFiniteDimensional : FiniteDimensional ℚ E' := IntermediateField.finiteDimensional_sup _ _
  have hkSub : ∀ a ∈ k, a ∈ E' := fun a ha => (le_sup_left : k ≤ E') ha
  have hZetaMem : C.ζ (3 * N) ∈ E' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) ≤ E') (IntermediateField.subset_adjoin _ _ rfl)
  haveI countable5 : Countable E' := (Module.finBasis ℚ E').equivFun.injective.countable
  have hCountable : Countable E'.toSubfield := countable5
  haveI := countable_int_gl (D := D)
  have hFProp := Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence
  set ρ : Fin (C.r (3 * N)) → ℂ := fun c => C.θ (3 * N) y c / C.θ (3 * N) y c₀ with hρ
  have hOrbitCountable : ∀ c, {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E'.toSubfield, σ e = e) ∧ z = σ (ρ c)}.Countable := by
    intro c
    apply (Set.countable_range (fun γ : IntGL D.n => C.θ (3 * N) (act2 γ y) c / C.θ (3 * N) (act2 γ y) c₀)).mono
    rintro z ⟨σ, hσ, rfl⟩
    have hSigmaMem : (σ : IsIntegralAutomorph) ∈ hgLe2 k := mem_fixing_of_fixes k σ fun a ha => hσ a (hkSub a ha)
    obtain ⟨u₀, hu0, -⟩ := exists_family_congr_three_of_fixing C k y hk ⟨σ, hSigmaMem⟩
    have hζ : σ (C.ζ (3 * N)) = C.ζ (3 * N) := hσ _ hZetaMem
    obtain ⟨hex, hconj⟩ := C.ex (3 * N) σ hM h3 hζ
    obtain ⟨y', u, hu, hcg⟩ := hex y hy
    have hc := hconj y y' u hu hcg
    obtain ⟨v, hWitness, -⟩ := C.inv σ y y u₀ hu0
    have hm := C.mul σ.symm σ y y y' v u hWitness hu
    rw [RingEquiv.symm_trans_self] at hm
    obtain ⟨γ, -, hAct4, -⟩ := (C.one y hy y' _).mp hm
    refine ⟨γ, ?_⟩
    obtain ⟨s, hs, hθ⟩ := hc.2.2
    show C.θ (3 * N) (act2 γ y) c / C.θ (3 * N) (act2 γ y) c₀ = σ (ρ c)
    rw [← hAct4, hθ]
    simp only [Pi.smul_apply, smul_eq_mul, hρ, map_div₀]
    exact mul_div_mul_left _ _ hs
  have hint : ∀ c, IsIntegral ℚ (ρ c) := by
    intro c
    have h1 : IsAlgebraic E'.toSubfield (ρ c) := (hFProp E'.toSubfield hCountable).2.1 _ (hOrbitCountable c)
    have h2 : IsAlgebraic E' (ρ c) := h1
    haveI : Algebra.IsIntegral ℚ E' := Algebra.IsIntegral.of_finite ℚ E'
    exact isIntegral_trans (R := ℚ) (A := E') _ h2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ρ)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro z ⟨c, rfl⟩; exact hint c)
  refine ⟨E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), IntermediateField.finiteDimensional_sup _ _, fun σ hσ => ?_⟩
  have hfix : ∀ a ∈ E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), σ a = a := fun a ha =>
    (mem_fixingSubgroup_iff IsIntegralAutomorph).mp hσ a ha
  have hfE : ∀ a ∈ E', σ a = a := fun a ha => hfix a ((le_sup_left : E' ≤ _) ha)
  have hFixRho : ∀ c, σ (ρ c) = ρ c := fun c =>
    hfix _ ((le_sup_right : IntermediateField.adjoin ℚ (Set.range ρ) ≤ _) (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
  have hr : ∀ i j, σ (C.θ (3 * N) y i / C.θ (3 * N) y j) = C.θ (3 * N) y i / C.θ (3 * N) y j := by
    intro i j
    have e : C.θ (3 * N) y i / C.θ (3 * N) y j = ρ i / ρ j := by
      simp only [hρ]; rw [div_div_div_cancel_right₀ hc₀]
    rw [e, map_div₀, hFixRho, hFixRho]
  obtain ⟨u, hu, hcg⟩ := exists_family_congr_one_of_fixed_values C σ y hy (3 * N) hM h3 (hfE _ hZetaMem) hr
  refine ⟨u, hu, ?_⟩
  have hw := (C.wf _ _ _ _ hu).2.2.2.1 N (3 * N) hM (dvd_mul_left N 3)
  exact congr_mod_trans N _ _ _ hw (congr_mod_of_dvd N (3 * N) (dvd_mul_left N 3) _ _ hcg)

end exists_finite_valuation_conditions

def galoisRepresentationData {D : Datum2} (C : D.ThetaFamilyData) (k : E.ComplexSubfield) (y : Vec2 D.n ℝ) (hk : C.Support2 k y) : CompatibleLAdicSystem C k y where
  ϱ l _ := padicRepresentation C k y hk l
  ex σ := ⟨_, chosen_family_spec C k y hk σ⟩
  lim σ u hu l _ := ⟨padic_rep_satisfies_lie_condition C k y hk l σ, fun N hN => padic_rep_close_to_family C k y hk l σ u hu N hN⟩
  exists_finite_valuation_conditions N hN := exists_number_field_congr_one C k y hk N hN

theorem galois_rep_exists : CompatibleSystemsExist := fun _ C k y hk => ⟨galoisRepresentationData C k y hk⟩

end PureShimura2.EffectiveLieBound
