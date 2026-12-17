/- Reading edition
Builds diagonal polynomial matrices from products of linear factors and shows that their
conjugates and polynomial evaluations stay inside the relevant integral subrings and
matrix groups.
-/

import P.PureShimura.T.TwistedRootsInRamifiedExtensions
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing Polynomial
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : AdmissibleSubspaceSequence p ε K F)
variable (H) in
def ramificationPoly (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (traceOrthogonalCenter E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem eval_mem5 (P : E.W[X]) : P.eval₂ (hIndep12 E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (isUniformizer_of_dvr E.basics2.2.1).mem i)
variable {k ϱ rhoInv : SquareMatrix n F} {w : IntLatticeAut l} {m : ℕ → Fin l → ℤ} (e : ϱ * rhoInv = 1) (hw : WittMultiIndex H w (rhoInv * ϱ.map E.τ))
  (γ : degreeFactor3 H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (hRhoEq8 : ϱ = H.scale2 ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (rho_inv_mul_rho : m ε = m 0) (base_ad_cube_mul_vec : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (hPullData : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk hRhoEq8 m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hp
theorem mem_polyMatrix : ϱ.map C * diagonal (ramificationPoly H E m) * rhoInv.map C ∈ integralMatrices (mapRingHom (hIndep12 E)).range := by
  have hDotTrichotomy : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (base_ad_cube_mul_vec i a)
    omega
  have cs : ∀ c ∈ (hIndep12 E).range, ∀ y, powAct e y ∈ integralMatrices (hIndep12 E).range → powAct e (c • y) ∈ integralMatrices (hIndep12 E).range := fun c a y b => by
    convert smul_mem5 a b using 1
    show ϱ * _ * rhoInv = c • (ϱ * _ * rhoInv)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := exists_frobenius_compatible_eval ((integralMatrices (hIndep12 E).range).comap (powAct e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (traceOrthogonalCenter E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (mem_range_of_fixed_val_bound E (a := ∑ i ∈ Finset.range ε, (traceOrthogonalCenter E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, frobenius_twisted_root_succ]
        exact sum_range_shift_of_end_eq_start (fun i => (traceOrthogonalCenter E i).1 ^ (j + 1)) (by rw [twisted_root_period])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (zeta_mem_units E) i).1 (isUniformizer_of_dvr E.basics2.2.1).mem) _) (ramification_pos E)) 1
        (map_one (powAct e) ▸ one_mem _)) (power_sum_diag_mem_range E e hw γ hν hk hRhoEq8 m1 rho_inv_mul_rho j) : _ + _ ∈ (integralMatrices (hIndep12 E).range).comap (powAct e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases hDotTrichotomy i a with h | h | h <;> simp [h]) fun N hNArg hNExtra y h => by
    obtain ⟨c, hc⟩ := (wittAdditionPullback E (N := N) (Nat.coprime_of_lt_prime hNArg.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at hNExtra; omega) E.basics2.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (hIndep12 E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (traceOrthogonalCenter E s.1).1 else 0)).coeff (j + δ a) a =
        (ramificationPoly H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (base_ad_cube_mul_vec i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [ramificationPoly, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases hDotTrichotomy i a with h | h | h <;> simp [h, sq, mul_comm]
  refine mem_entrywise_iff.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert mem_entrywise_iff.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * rhoInv) a b ∈ Set.range (hIndep12 E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (mem_kernel_lattice_iff.1 (by_contra fun f => z (mem_weightSpace_of_mem (hRhoEq8 ▸ mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _))
      (mem_G_of_le le_top (G_mono_lattice hk fun i a => mem_kernel_lattice_iff.2 ⟨a, hPullData i a⟩))) a c f))).2)]
theorem exists_torus_lift_decomposition : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * torusElement2 H (unitPowProd E m) * rhoInv ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.scale2 (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, ApproximableFamily E.O.toSubring E.v y (k₀.map E.ι) ∧
      rhoInv * y ∈ TaggedSlotIndex H F (natSmulCancels (m 0)) := by
  have hTower := (degreeFactor_extension E γ).d.toTaggedIndex
  have gammaW : degreeFactor3 H E.W := γ
  have two := (gammaW.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := hRhoEq8 ▸ mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _)) (mem_G_of_le le_top hk)
  have r2 : rhoInv ∈ G H Λ ⊤ := (G_le_units hTower r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := down2 E (twisted_diag_map_fixed E e hw (f := fun v => (selectCoordinateBlock (unitPowProd E m) v).1) fun v => by
    rw [unit_pow_twisted_product, unit_pow_twisted_product, ← shift (fun i => (-traceOrthogonalCenter E i) ^ (w v ⬝ᵥ m i)) (by rw [rho_inv_mul_rho, twisted_root_period])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, frobenius_twisted_root_succ, m1])
  replace ht : t.map E.ι = ϱ * torusElement2 H (unitPowProd E m) * rhoInv := ht
  have t1 := mem_of_map_mem (degreeFactor_restrict E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (SecondAuxIndex.T_le_G (torusElement_mem_torus _))) r2)
  obtain ⟨y, theta_mem_projective_cone, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, rhoInv * y ∈ TaggedSlotIndex H F (natSmulCancels (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.standard_statement.refine (m 0)
    obtain ⟨u, u1, s, s1, k, k1_2, rfl⟩ := (mem_ring E γ).d.exists_decomp4 (fun i c _ => a i c) r2
    obtain ⟨k', hkAddTwo, hLower⟩ := G_le_units hTower k1_2
    obtain ⟨y, theta_mem_projective_cone, s', s2, rfl⟩ := mem_G_unipotent_mul_torus hkAddTwo
    obtain ⟨s'', hSMem, hFrame⟩ := SecondAuxIndex.T_le_units s2
    refine ⟨y, theta_mem_projective_cone, ?_⟩
    rw [← mul_one y, ← hFrame, ← mul_assoc y, mul_assoc, ← mul_assoc k, hLower, one_mul]
    exact (mul_mem (mul_mem (hTower.U_le_heightSubmodule (fun i _ c => b i c.2) u1) (T_le_heightSubmodule _ s1)) (T_le_heightSubmodule _ hSMem)).2
  obtain ⟨κ, k1_2, rfl⟩ := unipotentSubmonoid_le (M := (U H ⊤ Λ).map ((eval₂RingHom (hIndep12 E) E.v.1).mapMatrix : SquareMatrix n E.W[X] →+* SquareMatrix n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, SecondAuxIndex.rootElt_mem_U a b trivial, mapMatrix_root _ two i P⟩) theta_mem_projective_cone
  have hEvalMem := G_map (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (U_le_G k1_2)
  refine ⟨t, t1, ht, _, hEvalMem, γ.d.int (mul_mem (mul_mem t1 (mem_G_of_le le_top hEvalMem)) (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _))) fun a b => ?_, _, U_le_G theta_mem_projective_cone,
    mem_entrywise_iff.2 fun a b => ?_, y2⟩
  swap
  · convert eval_mem5 E (κ a b).divX using 1
    have := congrArg (eval₂ (hIndep12 E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : SquareMatrix n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have hMapMem := w0 ((degreeFactor_extension E γ).map C).d.toTaggedIndex (mul_mem (G_map C hTower.two (fun _ _ => trivial) r2)
    (U_le_G (unipotent_map_top (mapRingHom (hIndep12 E)) two k1_2))) (base_ad_cube_mul_vec 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (partitionEntropy (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (partitionEntropy (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := mem_entrywise_iff.1 (mul_mem (mem_polyMatrix E e hw γ hν hk hRhoEq8 m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hp)
    (mem_entrywise_iff (M := κ.map (mapRingHom (hIndep12 E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := pow_dvd_eval_zero_of_root_mult E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.basics2.2.2.2.2.2)) (hMapMem c b))) _
    rw [twisted_root_zero, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(traceOrthogonalCenter E i).1 = -p := by
    simpa [eval_prod, E.basics2.2.2.2.2.2.ne'] using congrArg (eval 0) (cusp_factor_counting_bound_holds E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (hIndep12 E) P).symm.trans ((congrArg (eval 0) hP).trans (partitionEntropy (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), torusElement2,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * rhoInv * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, unit_pow_twisted_product, ramificationPoly, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (base_ad_cube_mul_vec j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (traceOrthogonalCenter E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.basics2.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (base_ad_cube_mul_vec 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [WeightedLieData.scale2, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
