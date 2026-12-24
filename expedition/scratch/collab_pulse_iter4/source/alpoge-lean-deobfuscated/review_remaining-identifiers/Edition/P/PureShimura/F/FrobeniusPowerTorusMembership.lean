/- Reading edition
Proves that normalizer conjugation preserves integral torus elements and that factorial
powers of a twist send normalizer quotients into the torus. Combines these facts to show a
high Frobenius power twist is integral.
-/

import P.PureShimura.L.LangSolvabilityAndTwistedConjugation
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ rhoInv t : SquareMatrix n F}
theorem torus_conj_of_normalizer {O : ValuationSubring F} (γ : degreeFactor3 H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * rhoInv = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * rhoInv ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := exists_weyl_of_mem_normalizer γ h
  have k := mul_mem (mul_mem h.1 (SecondAuxIndex.T_le_G a)) (inv_eq_right_inv e ▸ (inv_mem_and_mul_inv_eq_one δ.toTaggedIndex h.1).1)
  exact δ.tor (isHomogeneous_of_mem δ.toTaggedIndex k) (inv_mem_and_mul_inv_eq_one δ.toTaggedIndex k).2.1 ((m.inv2 e).mul_mem_zeroBlock_of_symm (m.mul (torus_weight_preserving a))) fun i => SecondAuxIndex.G_entries_mem γ.d.two k i i
theorem factorial_twist_mem_torus (γ : degreeFactor3 H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := inv_mem_and_mul_inv_eq_one γ.d.toTaggedIndex h
  obtain ⟨a1, w, m, -⟩ := γ.d.mem_goodSet_of_mem_N a
  have k := mul_mem h1 (G_map ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (isHomogeneous_of_mem γ.d.toTaggedIndex k) (inv_mem_and_mul_inv_eq_one γ.d.toTaggedIndex k).2.1 (fun i j f => apply_eq_zero_of_wt_ne τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (remaining_condition H.wt w.injective (fun a => (m.ex γ.d.toTaggedIndex a1 a).imp fun _ => And.left) j) d
variable (E : AdmissibleSubspaceSequence p ε K F)
theorem frobenius_pow_compat (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.is_galois_of_algebraic_alg_closed.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.is_galois_of_algebraic_alg_closed.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem mem_of_frobenius_fixed_unit {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, residue_eq_zero_iff10 E.basics2.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, residue_eq_zero_iff10 E.basics2.2.1] at b
  refine (mul_unit_mem_iff (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.basics2.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(frobenius_pow_compat E j).2.2.2, ← a]
theorem sigma_pow_twist_mem_integral (γ : degreeFactor3 H E.W.toSubring) {g y b : SquareMatrix n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (hGMem17 : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (theta_mem_projective_cone : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (hDimSplit : ϱ⁻¹ * y.map E.ι * ϱ * torusElement2 H (unitPowProd E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), ApproximableFamily E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have hTagged2 := (degreeFactor_restrict E γ).d.toTaggedIndex
  have hRightData := (degreeFactor_extension E γ).d.toTaggedIndex
  obtain ⟨r1, r2, hPowLe45⟩ := inv_mem_and_mul_inv_eq_one hRightData h
  obtain ⟨g1, g2, hComp10⟩ := inv_mem_and_mul_inv_eq_one hTagged2 hGMem17
  have cs : ∀ M : SquareMatrix n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (frobenius_pow_compat E c).1 _
  have fx : ∀ M : SquareMatrix n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (torus_commute (factorial_twist_mem_torus (degreeFactor_extension E γ) E.s h ⟨mem_G_of_le le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (torus_map_mem ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one (E.s ^ c : F ≃+* F) r2), hPowLe45, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.basics2.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((exists_scalar_mul_integral_poly E).eq_pow_of_pow_eq_one (exists_scalar_mul_integral_poly E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(frobenius_pow_compat E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (remaining_condition (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((exists_scalar_mul_integral_poly E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (exists_scalar_mul_integral_poly E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have hFixedMap : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) hDimSplit
    beta_reduce at this
    rw [Matrix.map_mul, fx y (torus_mem_top y2), fx b (hDimSplit ▸ mul_mem (torus_mem_top y2) (torusElement_mem_torus _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (frobenius_pow_compat E c).2.2.1 _ (partitionEntropy bs i j), ← hDimSplit,
      show (torusElement2 H (unitPowProd E m)).map (E.s ^ c : F ≃+* F) = torusElement2 H (unitPowProd E m) by
        rw [torusElement2, diagonal_map (map_zero _)]
        simp only [unit_pow_twisted_product, traceOrthogonalCenter, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (frobenius_pow_compat E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ hPowLe45).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (torusElement_mul_inv _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact G_map (E.σ : K →+* K) hTagged2.two (sigma_mem E) ih
  have k : ∀ j : ℕ, ∃ u : SquareMatrix n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact hComp10.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, hPowLe45]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, hLeMul3, hWeightOne2⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem theta_mem_projective_cone (G_map (E.σ : K →+* K) hTagged2.two (sigma_mem E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.σ g2), pow_succ']
        rfl
      · convert torus_conj_of_normalizer (mem_ring E γ) a (mul_inv_pair hPowLe45 (map_mul_eq_one_of_mul_eq_one E.s r2)) (torus_map_mem (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 hLeMul3)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.s r2), smallCols]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), hFixedMap, hWeightOne2]
  obtain ⟨u, u1, hLeMul3, hWeightOne2⟩ := k c
  have k2 : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact hComp10.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, hPowLe45, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, mul_mul_cancel_left r2],
        by rw [pow_succ', Matrix.map_mul, hWeightOne2, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨cartanForm_map_one, -, complement_mul_add⟩ := inv_mem_and_mul_inv_eq_one hTagged2 (pl (u ^ (p ^ c - 1)) (pow_mem (mem_of_map_mem (degreeFactor_restrict E γ) E.ι (by
    have := mul_mem (mul_mem h (SecondAuxIndex.T_le_G (torus_mem_top hLeMul3))) r1
    rwa [mul_assoc ϱ⁻¹, mul_mul_cancel_left r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (torus_mem_top hLeMul3)
      obtain ⟨d, d1, d2⟩ := mem_torus_iff.1 hLeMul3
      rw [hWeightOne2, d2] at f
      rw [(k2 _).2.1, d2, torusElement2, diagonal_pow, ApproximableFamily, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine mem_entrywise_iff.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact mem_of_frobenius_fixed_unit E (selectCoordinateBlock_mem d1 _) (by simpa [torusElement2] using partitionEntropy f i i)
      · exact zero_mem _))
  have := mul_mem cartanForm_map_one (k2 (p ^ c - 1)).1
  rwa [← mul_mul_cancel_left g2 (g.map _), ← mul_assoc _ g, mul_mul_cancel_left complement_mul_add] at this
theorem exists_lattice_representative_of_frobenius_and_kummer : LatticeModel.levelBoundFromInputs := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.std_properties
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.basics2.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => wittAdditionPullback E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : degreeFactor3 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have hTagged2 := (degreeFactor_restrict E γ).d.toTaggedIndex
  have hRightData := (degreeFactor_extension E γ).d.toTaggedIndex
  have hRightData2 := mem_ring E γ
  obtain ⟨r1, r2, hPowLe45⟩ := inv_mem_and_mul_inv_eq_one hRightData h
  obtain ⟨w, m, hw, m1, hRhoInvMul, hSecondBound, ⟨s, s1, w', s2, hThreeIterates⟩, g, hGMem17, ν, hν, ⟨k, hAdjointPairs, r⟩, y, theta_mem_projective_cone, y2, hDimSplit⟩ := exists_fixed_lift E γ
    (langSurjectivity_of_complete E γ (u c2 (by omega)) (wittAdditionPullback E (Nat.coprime_of_lt_prime E.basics2.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (langSolvable_of_complete_local E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, hComp10⟩ := inv_mem_and_mul_inv_eq_one hTagged2 hGMem17
  obtain ⟨k2, hLower, hWeightedLe⟩ := inv_mem_and_mul_inv_eq_one hRightData hAdjointPairs
  have hMap := mul_inv_pair (tensorPow_mul_neg (H := H) ν E.v) hLower
  have r' : ϱ⁻¹ = k⁻¹ * H.scale2 (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ mul_inv_pair (map_mul_eq_one_of_mul_eq_one E.ι g2) hMap)
  obtain ⟨t, t1, t2, k₀, hAdSumZero, hNextBound, z, hTraceBound, topGram, hRatioBound⟩ := exists_torus_lift_decomposition E hMap (w := w) (by
    rwa [r', r, Matrix.map_mul, map_tau_map_iota, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hComp10)] at hw) γ hν hAdjointPairs rfl m1 hRhoInvMul hSecondBound (fun i f => f.2) (by omega)
  replace hAdSumZero := G_mono inf_le_left hAdSumZero
  obtain ⟨cartanForm_map_one, complement_mul_add, hEvalAdNeg⟩ := inv_mem_and_mul_inv_eq_one hTagged2 (mul_mem hAdSumZero s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := G_map (E.σ : K →+* K) hTagged2.two (sigma_mem E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), ApproximableFamily E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem cartanForm_map_one (mem_of_approx_one E γ hν (mul_mem (mul_mem g1 a) hGMem17) (by
      have := b.powAct (G_mem_entrywise hRightData2 hAdjointPairs) (G_mem_entrywise hRightData2 k2)
      rw [mul_one, hLower, r', r] at this
      simpa only [slotDegree_eq_head_add, Matrix.map_mul, mul_assoc, mul_mul_cancel_left hLower, hLower, mul_one] using this))) (mul_mem hAdSumZero s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem hGMem17 (mem_G_of_le le_top (mul_mem hAdSumZero s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ hPowLe45).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ hMap).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← hDimSplit, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 hMap, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨hFrame, hScale, hDominates⟩ := inv_mem_and_mul_inv_eq_one hRightData (map_mem_G_integral E γ s1)
  have hMapZero : WittMultiIndex H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem cartanForm_map_one theta_mem_projective_cone) (sg (mul_mem (G_mono inf_le_left hNextBound) s1)), ?_⟩, mem_entrywise_iff (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (decay_iff_approx_one.1 b), sigma_pow_twist_mem_integral E γ h h1 (a _ (.inl rfl)) bs ?_ y2 hDimSplit pl rfl, s.map E.ι,
    ⟨mem_G_of_le le_top (map_mem_G_integral E γ s1), fun j f => (hMapZero.ex hRightData (map_mem_G_integral E γ s1) j).imp fun i e => hMapZero.mapVector f e.1⟩, _,
    mul_mem (mul_mem (map_mem_G_integral E γ cartanForm_map_one) (G_mono inf_le_left hTraceBound)) (map_mem_G_integral E γ s1), decay_iff_approx_one.2 ?_, ?_⟩
  · rw [← map_sigma_tensorPow E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.scale2 hThreeIterates, mul_mul_cancel_left (tensorPow_neg_mul _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hComp10), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (G_mem_entrywise hRightData2 k2) (mem_entrywise_iff.2 fun i j => ?_)) (G_mem_entrywise hRightData2 (map_mem_G_integral E γ (mul_mem hAdSumZero s1)))
    rw [WeightedLieData.scale2, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.basics2.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((isUniformizer_of_dvr E.basics2.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem cartanForm_map_one theta_mem_projective_cone) (sg (mul_mem hAdSumZero s1))
  · have := topGram.powAct (G_mem_entrywise hRightData2 (map_mem_G_integral E γ cartanForm_map_one)) (G_mem_entrywise hRightData2 (map_mem_G_integral E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, map_mul_eq_one_of_mul_eq_one E.ι hEvalAdNeg] at this
  · convert isWeightTriangular_conj hMapZero hScale hRatioBound hThreeIterates using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at complement_mul_add
    simp only [mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hComp10), mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι complement_mul_add)]
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
