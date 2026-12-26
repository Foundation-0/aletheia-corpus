/- Reading edition
Combines estimates at exceptional finite places with inertia, reciprocal sum and weighted
congruence bounds to establish the quadratic logarithmic root discriminant bound.
-/

module
public import P.AdditionalResults.I.InertiaTransportOfFrameCoordinates
public import P.AdditionalResults.W.WeightedDegreeSumOverEmbeddings
public import P.AdditionalResults.Q.QuadraticLogDiscriminantBound
public import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

open ArithmeticResults StatementData UpperHalfPlane Matrix Module NumberField IsDedekindDomain Real
open scoped MatrixGroups Classical

namespace LargeGaloisImages.H

theorem average_nonneg {L : Type} [Field L] [NumberField L] {b : HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ w, 0 ≤ b w) : 0 ≤ finiteHeightSum b :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h w) (log_natCast_nonneg _)) (by positivity)

theorem exists_local_weight_sum_le_log_sq_height (W : FinitePlaceFacts2) {L : Type} [Field L] [NumberField L] {p d : ℕ} (hp : p.Prime) (h : 37 ≤ p) (hd : d ≤ p) (j : L) :
    ∃ b : HeightOneSpectrum (𝓞 L) → ℝ, b.support.Finite ∧ (∀ w, 0 ≤ b w) ∧ finiteHeightSum b ≤ 10 * log p ^ 2 * (1 + badReductionHeight p j) ∧
      ∀ w, ¬(w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧ w.valuation L j ≤ 1) →
        hEvalSingle w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d) ≤ b w := by
  obtain ⟨e, a, -⟩ := W L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ hEvalSingle w := fun w => Int.cast_nonneg (by linarith [(e w).1])
  let u (l : ℕ) (w : HeightOneSpectrum (𝓞 L)) : ℝ := if projectiveVanishingOrder w (l : L) = 0 then 0 else hEvalSingle w
  let v (w : HeightOneSpectrum (𝓞 L)) : ℝ := if projectiveVanishingOrder w j < 0 ∧ projectiveVanishingOrder w (6 * p : L) = 0 then hEvalSingle w else 0
  have u0 : ∀ l w, 0 ≤ u l w := fun l w => ite_nonneg le_rfl (e0 w)
  have v0 : ∀ w, 0 ≤ v w := fun w => ite_nonneg (e0 w) le_rfl
  have hSuppFinite : ∀ l, (u l).support.Finite := fun l => (vanishingOrder_product_formula L l).1.subset fun w k z => k (if_pos z)
  have hvSuppFinite : v.support.Finite := (vanishingOrder_product_formula L j).1.subset fun w k z => k (if_neg fun t => t.1.ne z)
  have f1 := ((hSuppFinite 2).union (hSuppFinite 3)).subset (Function.support_add _ _)
  have f2 := ((hSuppFinite p).union hvSuppFinite).subset (Function.support_add _ _)
  have l1 : 1 ≤ log p := (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_three.le.trans (by norm_cast; omega))
  refine ⟨fun w => 3 * log p * (u 2 w + u 3 w + (u p w + v w)), (f1.union f2).subset
    ((Function.support_mul_subset_right _ _).trans (Function.support_add _ _)), fun w => mul_nonneg (by positivity)
      (by linarith [u0 2 w, u0 3 w, u0 p w, v0 w]), ?_, fun w n => ?_⟩
  · rw [average_const_mul, average_add f1 f2, average_add (hSuppFinite 2) (hSuppFinite 3), average_add (hSuppFinite p) hvSuppFinite, a 2 Nat.prime_two, a 3 Nat.prime_three, a p hp]
    have : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : 0 ≤ badReductionHeight p j := average_nonneg v0
    change _ * (_ + (_ + badReductionHeight p j)) ≤ _
    nlinarith [mul_nonneg this (by linarith : 0 ≤ log p), mul_nonneg (mul_nonneg this (by linarith : 0 ≤ log p))
      (by linarith : 0 ≤ log p - 1)]
  rw [mul_comm]
  refine mul_le_mul ?_ ?_ (e0 w) (by positivity)
  · have : (2 : ℝ) ^ Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d ≤ p := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos ((Nat.log_anti_left one_lt_two (F.residueChar_prime w).two_le).trans
        (Nat.log_mono_right hd))).trans (Nat.pow_log_le_self 2 hp.ne_zero)
    have := log_le_log (by positivity) this
    rw [log_pow] at this
    nlinarith [log_two_gt_d9, (Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d).cast_nonneg (α := ℝ)]
  · by_contra! k
    have t : ∀ l : ℕ, l ≠ 0 → u l w < hEvalSingle w → w.valuation L l = 1 := fun l z k => by
      rw [valuation_eq_exp_neg_vanishingOrder2 (Nat.cast_ne_zero.2 z), show projectiveVanishingOrder w (l : L) = 0 from by_contra fun n => k.ne (if_neg n)]; rfl
    have t2 : w.valuation L 2 = 1 := t 2 (by omega) (by linarith [u0 3 w, u0 p w, v0 w])
    have hVal3 : w.valuation L 3 = 1 := t 3 (by omega) (by linarith [u0 2 w, u0 p w, v0 w])
    have hVal6p : w.valuation L (6 * p) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, t2, hVal3, t p (by omega) (by linarith [u0 2 w, u0 3 w, v0 w])]
      simp
    refine n ⟨t2, hVal3, hVal6p, vanishingOrder_nonneg_iff.1 (not_lt.1 fun z => ?_)⟩
    have : v w = hEvalSingle w := if_pos ⟨z, by rw [projectiveVanishingOrder, hVal6p]; simp⟩
    linarith [u0 2 w, u0 3 w, u0 p w]

theorem quadratic_log_root_discriminant_bound (W : FinitePlaceFacts2) (E : Ext) (S : TorsionIntegralDistinct) (C : GaloisConjugateTorsion) (I : GaloisTransportOfMatrices) (hReciprocalSum : SquarefreeReciprocalSumBound) (hDiscBound7 : DiscriminantBoundByInertia) (G : ComputableBound) : QuadraticLogRootDiscriminantBound := by
  intro p _ K _ _ ι P φ j hp hj st ce hd fx
  have pp : p.Prime := Fact.out
  choose σ hσ using (E K ι).1
  choose Q hC4Eq hC6Eq using fun e => (C (σ e) P).1
  choose M hM using fun e => (((C (σ e) P).2 (Q e) st.cm (hC4Eq e) (hC6Eq e)).2 p pp.one_lt).imp fun _ k => k.1
  choose X hX using fun e => show ∃ X, (∀ Y, ¬IsMobiusTransform Y P.τ (Q e).τ) ∨ IsPrimitiveMatrix X ∧ IsMobiusTransform X P.τ (Q e).τ by
    by_cases k : ∃ Y, IsMobiusTransform Y P.τ (Q e).τ
    · obtain ⟨Y, k⟩ := k
      obtain ⟨l, Z, a, b, rfl⟩ := exists_primitive_smul k.1.ne'
      exact ⟨Z, .inr ⟨b, (affineCompatible_smul_iff a).1 k⟩⟩
    · exact ⟨0, .inl (not_exists.1 k)⟩
  have pr : ∀ e, IsMobiusTransform (X e) P.τ (Q e).τ → IsPrimitiveMatrix (X e) := fun e k => ((hX e).resolve_left (· _ k)).1
  choose q hValOne38 hTwoLt4 hPrimeSpec12 using fun e B => show ∃ q > B, q.Prime ∧ (IsMobiusTransform (X e) P.τ (Q e).τ → ¬(p : ℤ) ∣ (X e).det →
      (X e).det = 1 ∨ ¬IsSquare ((X e).det : ZMod q)) by
    by_cases k : IsMobiusTransform (X e) P.τ (Q e).τ ∧ ¬(p : ℤ) ∣ (X e).det ∧ (X e).det ≠ 1
    · have a := Int.natAbs_of_nonneg k.1.1.le
      have := (ce ![P.τ, (Q e).τ, (Q e).τ] _ 1 _ (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩, Fin.forall_fin_two.2
        ⟨⟨_, conjugate_j_of_translation (hM e)⟩, _, conjugate_j_of_translation (hM e)⟩⟩) (pr e k.1) (fun l Y z => .of_mul_eq_one _
          (congrFun (congrFun z 0) 0).symm) (pr e k.1) k.1 ⟨by simp, by simp⟩ k.1).1
      rw [primeToPart_eq_of_det_eq_pow_mul pp (a := 0) (n := (X e).det.natAbs) (by rw [pow_zero, one_mul, a])
        (mt Int.natCast_dvd.2 k.2.1)] at this
      exact (exists_large_prime_nonsquare this (fun z => k.2.2 (by rw [← a, z]; rfl)) B).imp fun q t => ⟨t.1, t.2.1, fun _ _ => .inr (a ▸ t.2.2)⟩
    · exact (Nat.exists_infinite_primes (B + 1)).imp fun q t => ⟨t.1, t.2, fun a b => .inl (by tauto)⟩
  obtain ⟨cubeRoot, h4⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.1
  obtain ⟨sqRoot, hSqRootEq⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.2
  have hIntegral : ∀ (e : K →+* ℂ) x, IsIntegral ℚ (e x) := fun e x => (Algebra.IsIntegral.isIntegral x).map e.toRatAlgHom
  obtain ⟨L, _, _, _, κ, hκ⟩ := exists_galois_field_containing2 (T := (⋃ e : K →+* ℂ, Set.range fun i => e (finBasis ℚ K i)) ∪
      ⋃ N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)), {z | z ^ N = 1} ∪ P.x N '' {a | a ≠ 0})
    ((Set.finite_iUnion fun e => Set.finite_range _).union ((Set.finite_Ioc _ _).biUnion fun N n =>
      have : NeZero N := ⟨by have := n.1; omega⟩
      ((Polynomial.nthRoots N (1 : ℂ)).finite_toSet.subset fun z k =>
        (Polynomial.mem_nthRoots (NeZero.pos N)).2 k).union ((Set.toFinite _).image _))) (by
      simp only [Set.mem_union, Set.mem_iUnion]
      rintro z (⟨e, i, rfl⟩ | ⟨N, n, k | ⟨a, k, rfl⟩⟩)
      exacts [hIntegral _ _, .of_pow (one_pos.trans n.1) (by rw [show z ^ N = 1 from k]; exact isIntegral_one), valuation_le_one2 S (h4 ▸ hIntegral _ _) n.1 k])
  choose f hf using fun e : K →+* ℂ => show ∃ f : K →+* L, ∀ x, κ (f x) = e x from
    ⟨κ.rangeRestrictFieldEquiv.symm.toRingHom.comp (e.codRestrict κ.fieldRange fun x => by
      rw [← (finBasis ℚ K).sum_repr x, map_sum]
      exact sum_mem fun i _ => map_rat_smul e _ _ ▸ SubfieldClass.qsmul_mem _ _
        (hκ _ (.inl (Set.mem_iUnion.2 ⟨e, i, rfl⟩)))),
      fun x => congrArg Subtype.val (κ.rangeRestrictFieldEquiv.apply_symm_apply _)⟩
  let _ := (f ι).toAlgebra
  have hC4Image : ∀ e, κ (f e cubeRoot) = (Q e).c₄ := fun e => by rw [hf, ← hσ, h4, hC4Eq]
  have hC6Image : ∀ e, κ (f e sqRoot) = (Q e).c₆ := fun e => by rw [hf, ← hσ, hSqRootEq, hC6Eq]
  have hjCube : j = cubeRoot ^ 3 := ι.injective (by rw [hj, map_pow, h4, modularJ_eq])
  have hCurveEq : ∀ e, f e cubeRoot ^ 3 - 1728 = f e sqRoot ^ 2 := fun e => κ.injective (by
    rw [map_sub, map_pow, map_pow, hC4Image, hC6Image, ← modularJ_eq, map_ofNat, j_sub_1728_eq_c6_sq2])
  let isGoodPlace (w : HeightOneSpectrum (𝓞 L)) := w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧
    w.valuation L (f ι j) ≤ 1
  have hValLe : ∀ w, isGoodPlace w → w.valuation L (f ι cubeRoot) ≤ 1 := fun w g => by
    have := g.2.2.2
    rwa [hjCube, map_pow, map_pow, pow_le_one_iff three_ne_zero] at this
  choose t t0 t1 using fun w => show ∃ t, (t = cubeRoot ∨ t = sqRoot) ∧ (isGoodPlace w → w.valuation L (f ι t) ≤ 1 ∧
      ∀ e (s : L ≃ₐ[ℚ] L), IsInertia w s → (∀ x, s (f ι x) = f e x) →
        w.valuation L (f e cubeRoot - f ι cubeRoot) ≤ w.valuation L (f e t - f ι t) ∧
          w.valuation L (f e sqRoot - f ι sqRoot) ≤ w.valuation L (f e t - f ι t)) by
    by_cases g : isGoodPlace w
    · obtain ⟨b, c, k⟩ := valuation_le_one_of_cube_sub_eq_sq _ g.1 g.2.1 (hValLe w g) (hCurveEq ι)
      have k := fun e (s : L ≃ₐ[ℚ] L) (i : IsInertia w s) (r : ∀ x, s (f ι x) = f e x) =>
        k _ _ (hCurveEq e) (r _ ▸ i _ (hValLe w g)) (r _ ▸ i _ b)
      by_cases z : c <;> simp only [z, if_true, if_false] at k
      exacts [⟨_, .inl rfl, fun _ => ⟨hValLe w g, k⟩⟩, ⟨_, .inr rfl, fun _ => ⟨b, k⟩⟩]
    · exact ⟨_, .inl rfl, fun k => (g k).elim⟩
  have hGalois := fun w (g : isGoodPlace w) e (s : L ≃ₐ[ℚ] L) (i : IsInertia w s) => show ∃ ρ : ℂ ≃+* ℂ, (∀ x, ρ (κ x) = κ (s x)) ∧
      ∀ {Q' B ρ' Y}, Q' = Q e ∧ Y = X e ∨ Y = 0 → GaloisTorsionMatrix ρ' P Q' p B → ρ P.c₄ = Q'.c₄ → ρ P.c₆ = Q'.c₆ →
        LocalIsogenyCondition κ w ρ ρ' P Q' φ B Y from
    ((E L κ).1 (κ.comp s)).imp fun ρ r => ⟨r, fun {Q' B ρ' Y} z => by
      have z : IsMobiusTransform Y P.τ Q'.τ → Q' = Q e ∧ Y = X e := fun k => z.resolve_right fun u => k.1.ne' (by simp [u])
      obtain ⟨O, o⟩ := (W L).2.2.2 κ w
      obtain ⟨n, n1, hSquareLe, hValOne37⟩ : ∃ n, 2 < q e n ∧ q e n ≤ q e (q e 2) ∧ w.valuation L (q e n) = 1 := by
        by_contra! k
        have m : ∀ n, w.valuation L (q e n) ≠ 1 → F.residueChar2 w = q e n := fun n k =>
          (Nat.prime_dvd_prime_iff_eq (F.residueChar_prime w) (hTwoLt4 e n)).1 ((F.natCast_mem_iff_dvd w _).1 (by_contra fun z =>
            k (by simpa using F.valuation_eq_one_of_not_mem3 w z)))
        exact (hValOne38 e (q e 2)).ne ((m _ (k 2 (hValOne38 e 2) (hValOne38 e _).le)).symm.trans (m _ (k _ ((hValOne38 e 2).trans (hValOne38 e _)) le_rfl)))
      have := Fact.mk (hTwoLt4 e n)
      have := hSquareLe.trans (Finset.single_le_sum (f := fun e => q e (q e 2)) (fun _ _ => zero_le) (Finset.mem_univ e))
      exact exists_kernel_matrix_of_det_eq_zero (φ := φ) (X := Y) S C I hp ce st.cm (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact pr e k) o g.2.2.1
        (h4 ▸ hf ι cubeRoot ▸ (o _).1.2 (hValLe w g)) n1 hValOne37 (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact hPrimeSpec12 e n k) (fun N k _ =>
          have m : N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)) := by rcases k with rfl | rfl <;> constructor <;> nlinarith
          ⟨hκ _ (.inr (Set.mem_biUnion m (.inl (isPrimitiveRoot_rootOfUnity N).pow_eq_one))),
            fun a k => hκ _ (.inr (Set.mem_biUnion m (.inr ⟨a, k, rfl⟩)))⟩) i r⟩
  let isBadPair (w e) := isGoodPlace w ∧ f e (t w) - f ι (t w) ≠ 0 ∧ ∃ s, IsInertia w s ∧ ∀ x, s (f ι x) = f e x
  let k (e w) : ℕ := if isBadPair w e then (projectiveVanishingOrder w (f e (t w) - f ι (t w))).toNat else 0
  have hBadValLe : ∀ w e, isBadPair w e → 1 ≤ projectiveVanishingOrder w (f e (t w) - f ι (t w)) := fun w e ⟨g, n, s, i, r⟩ =>
    one_le_vanishingOrder_of_valuation_lt_one n (r _ ▸ i _ (t1 w g).1)
  have kf : ∀ e, {w | isBadPair w e}.Finite := fun e => ((vanishingOrder_product_formula L (f e cubeRoot - f ι cubeRoot)).1.union
    (vanishingOrder_product_formula L (f e sqRoot - f ι sqRoot)).1).subset fun w c =>
      (t0 w).imp (fun z => (one_pos.trans_le (z ▸ hBadValLe w e c)).ne') fun z => (one_pos.trans_le (z ▸ hBadValLe w e c)).ne'
  have kf' : ∀ e, (fun w => (k e w : ℝ)).support.Finite := fun e => (kf e).subset fun w c =>
    by_contra fun n => c (Nat.cast_eq_zero.2 (if_neg n))
  obtain ⟨b, hbSupportFinite, hTagCapacity, hbHeightSumLe, hBRest⟩ := exists_local_weight_sum_le_log_sq_height W pp hp hd (f ι j)
  have pl := (W L).2.2.1 K
  have sf := (Set.Finite.biUnion (Finset.univ).finite_toSet fun e _ => kf' e).subset
    (Finset.support_sum Finset.univ fun e w => (k e w : ℝ))
  have := hDiscBound7 L K (fun w => ∑ e, (k e w : ℝ) + b w) ((sf.union hbSupportFinite).subset (Function.support_add _ _)) fun w => by
    by_cases g : isGoodPlace w
    swap
    · exact .inl ((hBRest w g).trans (le_add_of_nonneg_left (by positivity)))
    have ex : ∀ s : L ≃ₐ[ℚ] L, ∃ e, ∀ x, s (f ι x) = f e x := fun s =>
      ⟨κ.comp ((s : L →+* L).comp (f ι)), fun x => κ.injective (by rw [hf]; rfl)⟩
    refine .inr ⟨f ι (t w), (t1 w g).1, fun s i z x => ?_, le_trans ?_ (le_add_of_nonneg_right (hTagCapacity w))⟩
    · obtain ⟨e, r⟩ := ex s
      have := (t1 w g).2 e s i r
      rw [← r (t w), z, sub_self, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero, sub_eq_zero,
        sub_eq_zero] at this
      obtain ⟨ρ, r1, r2⟩ := hGalois w g e s i
      have a : ρ P.c₄ = P.c₄ := by rw [← h4, ← hf, r1, r, this.1]
      have a' : ρ P.c₆ = P.c₆ := by rw [← hSqRootEq, ← hf, r1, r, this.2]
      exact κ.injective ((r1 _).symm.trans ((congrArg ρ (hf ι x)).trans (((fx ρ).2 ⟨(r2 (B := 1) (ρ' := .refl _) (.inr rfl)
        ⟨rfl, rfl, by simp, by simp⟩ a a').1 rfl, a, a'⟩ x).trans (hf ι x).symm)))
    · have : {t' | ∃ s, IsInertia w s ∧ s (f ι (t w)) = t'} = (Finset.univ.filter fun e =>
          ∃ s, IsInertia w s ∧ ∀ x, s (f ι x) = f e x).image fun e => f e (t w) := Set.ext fun y => by
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, i, z⟩ => (ex s).imp fun e r => ⟨⟨s, i, r⟩, (r _).symm.trans z⟩,
          fun ⟨e, ⟨s, i, r⟩, z⟩ => ⟨s, i, (r _).trans z⟩⟩
      rw [this, finsum_mem_coe_finset]
      refine (Finset.sum_le_sum fun y _ => Int.cast_le.2 (Int.self_le_toNat _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ((Finset.sum_le_sum fun e m => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)))
      by_cases z : f e (t w) - f ι (t w) = 0
      · simp [z, projectiveVanishingOrder]
      · exact (congrArg Nat.cast (if_pos ⟨g, z, (Finset.mem_filter.1 m).2⟩)).ge
  rw [average_add sf hbSupportFinite, average_finset_sum _ fun e _ => kf' e] at this
  refine this.trans (add_le_add ?_ (pl _ p j ▸ hbHeightSumLe))
  have hLogPNonneg := log_natCast_nonneg p
  have p0 : 0 ≤ badReductionHeight p j := average_nonneg fun w => ite_nonneg (Int.cast_nonneg (by linarith [((W K).1 w).1])) le_rfl
  have h0 : 0 ≤ ht j := ht_nonneg j
  have one : ∀ e ε, 0 ≤ ε → CoveredByBoundedSubspaces P.τ (Q e).τ (admissibleReductionSet φ (M e) (X e) P.τ (Q e).τ) ε → finiteHeightSum (fun w => (k e w : ℝ)) ≤
      577 * (10 ^ 40 * ε * (2 * (ht j + log p ^ 3 + badReductionHeight p j))) := fun e ε e0 ⟨i, y, n, T, n1, hSquareLe, hValOne37, hBoundA, hBoundB, hBoundC⟩ => by
    have : Nonempty SixthRootPoint := ⟨P⟩
    choose! g R r1 r2 hImageEq2 evalFour hNonzero70 using fun w (c : isBadPair w e) => show ∃ (g : SL(2, ℤ)) (R : SixthRootPoint), _ from c.2.2.elim fun s r => (hGalois w c.1 e s r.1).elim fun ρ z =>
      (z.2 (.inl ⟨rfl, rfl⟩) (hM e) (by rw [← h4, ← hf, z.1, r.2, hC4Image]) (by rw [← hSqRootEq, ← hf, z.1, r.2, hC6Image])).2
        ((fx (ρ.trans (σ e).symm)).1 fun x => (σ e).symm_apply_eq (x := ρ (ι x)) |>.2 (by rw [hσ, ← hf, z.1, r.2, hf])).1 fun u => c.2.1 (sub_eq_zero.2
          (κ.injective (by
            rcases t0 w with v | v <;> rw [v, hf ι]
            exacts [(hC4Image e).trans ((congrArg Prod.fst u).trans h4.symm), (hC6Image e).trans ((congrArg Prod.snd u).trans hSqRootEq.symm)])))
    let s (U : Sub p) (w) : Finset SixthRootPoint := if isBadPair w e ∧ reduceMod p (g w).1 ∈ U then {R w} else ∅
    have sf : ∀ U ∈ T, (fun w => ∑ Q ∈ s U w, (lo y U P.τ Q.τ * k e w : ℝ)).support.Finite := fun U _ =>
      (kf' e).subset fun w c z => c (by simp [show (k e w : ℝ) = 0 from z])
    refine le_of_mul_le_mul_left (a := (n : ℝ)) ?_ (Nat.cast_pos.2 n1)
    rw [← average_const_mul]
    refine (F.monotone_of_le (fun _ => by positivity) (fun w => ?_) ((T.finite_toSet.biUnion sf).subset
      (Finset.support_sum T _))).trans ?_
    · by_cases c : isBadPair w e
      · obtain ⟨U, u, m⟩ := hBoundC _ (hNonzero70 w c)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) u)
        rw [show s U w = {R w} from if_pos ⟨c, m⟩, Finset.sum_singleton, r1 w c]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_lo_of_small_multiples st.cm (affineCompatible_sl2_smul _ _) (fun z => (hNonzero70 w c).1 (by simp [z])) m
          (lt_of_pow_lt_pow_left₀ 4 zero_le ((hSquareLe.trans hValOne37).trans_lt (Nat.pow_lt_pow_right pp.one_lt ?_)))
          (by rw [(g w).2, mul_one, ← pow_mul]; exact_mod_cast hSquareLe))) (by positivity)
        rcases (hBoundB U u).1.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      · rw [show k e w = 0 from if_neg c]; simp
    rw [average_finset_sum _ sf, mul_left_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun U u => ?_).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hBoundA) (by positivity)))
    have hh : ∀ e, ht (f e j) = ht j := fun e => letI := (f e).toAlgebra; height_algebraMap_eq j
    refine (G p i y U hp ((Nat.one_le_pow _ _ n1).trans hSquareLe) hValOne37 (hBoundB U u).1 L κ P.τ (Q e) (f ι j) (f e j)
      ((hf _ _).trans hj) (by rw [hf, ← hσ, hj, conjugate_j_of_translation (hM e)]) st.cm ((C _ P).2 _ st.cm (hC4Eq e) (hC6Eq e)).1 (s U)
      (fun w _ => k e w) fun w => ?_).trans (by
        rw [hh, hh, pl, pl, ← mul_assoc, mul_left_comm (n : ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hBoundB U u).2 (by positivity)) (by linarith [pow_nonneg hLogPNonneg 3])
          (by positivity) (by positivity))
    by_cases c : isBadPair w e ∧ reduceMod p (g w).1 ∈ U
    swap
    · rw [show s U w = ∅ from if_neg c]; simp
    rw [show s U w = {R w} from if_pos c]
    obtain ⟨c, -⟩ := c
    obtain ⟨r, i, z⟩ := c.2.2
    have v := (t1 w c.1).2 e r i z
    have ke : (k e w : ℤ) = _ := (congrArg Nat.cast (if_pos c)).trans (Int.toNat_of_nonneg (zero_le_one.trans (hBadValLe w e c)))
    rw [valuation_eq_exp_neg_vanishingOrder2 c.2.1, ← ke, Valuation.map_sub_swap, Valuation.map_sub_swap _ (f e sqRoot)] at v
    have ne : ((Q e).c₄, (Q e).c₆) ≠ ((R w).c₄, (R w).c₆) := fun u => c.2.1 (sub_eq_zero.2 (κ.injective (by
      rw [r2 w c, hImageEq2 w c] at u
      rcases t0 w with v | v <;> rw [v, hf ι]
      exacts [(hC4Image e).trans ((congrArg Prod.fst u).trans h4.symm), (hC6Image e).trans ((congrArg Prod.snd u).trans hSqRootEq.symm)])))
    refine ⟨fun m => ne (by rw [Finset.mem_singleton.1 m]), by
      rw [Finset.coe_pair]
      rintro _ (rfl | rfl) _ (rfl | rfl) u
      exacts [rfl, (ne u).elim, (ne u.symm).elim, rfl], fun _ m => Finset.mem_singleton.1 m ▸
      ⟨by rw [projectiveVanishingOrder, c.1.2.2.1]; simp, vanishingOrder_nonneg_iff.2 c.1.2.2.2, vanishingOrder_nonneg_iff.2 (by
        simpa [z] using Valuation.map_add_le _ (i _ c.1.2.2.2).le c.1.2.2.2), by exact_mod_cast ke ▸ hBadValLe w e c,
        ⟨_, by rw [map_sub, hC4Image e, hf, h4, r2 w c], v.1⟩, ⟨_, by rw [map_sub, hC6Image e, hf, hSqRootEq, hImageEq2 w c], v.2⟩, evalFour w c⟩⟩
  have hPrimeWeightPos : 0 < primeWeight2 φ := rpow_pos_of_pos (Nat.cast_pos.2 pp.pos) _
  refine (Finset.sum_le_sum fun e _ => one e _ (by positivity)
    (pair2 hp st.ne st.tr st.cm (hM e).2.2.1.ne_zero (hX e))).trans ?_
  simp only [← mul_ite_zero, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  have := mul_le_mul (div_le_div_of_nonneg_left (a := 50) (by norm_num) (by have := pp.pos; positivity)
    (rpow_le_rpow_of_exponent_le (x := p) (y := 1 / 80) (z := 1 / 12) (Nat.one_le_cast.2 pp.pos) (by norm_num)))
    (embedding_degree_sum_bound I hReciprocalSum hj st ce hd fx σ Q M X hσ hM hX) (by positivity) (by positivity)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a : 0 ≤ finrank ℚ K * (primeWeight2 φ)⁻¹ := by positivity
  have a' : 0 ≤ exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) * ((p : ℝ) ^ (1 / 80 : ℝ))⁻¹ := by positivity
  simp only [div_eq_mul_inv _ (primeWeight2 φ), div_eq_mul_inv _ ((p : ℝ) ^ (1 / 80 : ℝ))] at this ⊢
  linarith

end LargeGaloisImages.H
