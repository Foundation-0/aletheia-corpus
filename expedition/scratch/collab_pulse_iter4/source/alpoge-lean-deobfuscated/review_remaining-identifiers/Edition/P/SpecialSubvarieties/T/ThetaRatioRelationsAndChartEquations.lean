/- Reading edition
Proves nonvanishing and algebraic relations among theta constants on Siegel blocks, counts
unordered index pairs, and assembles bounded chart equations from several uniformity
statements.
-/

import P.SpecialSubvarieties.T.TranscendenceDegreeRelationBounds
import P.MixedShimura.T.ThetaFactorizationAndQuadraticDeformations
import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.K
open MvPolynomial Finset Siegel2 Siegel2.FrobeniusProjectiveFiltration MixedShimura2 MixedShimura2.Special2.ResidueBox Matrix
open GrowthBounds (ScaleAtLeast65536 E Le)
open MixedShimura2.Special2 (thetaCharAtLevel)
open Siegel2.AnalyticUniformization (archimedeanSum)
open TorusUnlikelyIntersections (rangeTrDeg)

variable {g r M : ℕ}

theorem exists_theta_nonvanishing (h2 : 2 ∣ M) (h : 0 < M) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (z : Fin g → ℂ) : ∃ c, thetaCharAtLevel M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := MixedShimura2.IsKeyConsistent.exists_halfShift_thetaChar_ne_zero hτ ((((2 * q : ℕ) : ℂ))⁻¹ • GaloisActionOnDomainPoints.matrixCentralizer 0) z
  rw [← MixedShimura2.IsKeyConsistent.cellsFromWires (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := MixedShimura2.IsKeyConsistent.reduce2 h (0 + (q : ℤ) • m)
  rw [MixedShimura2.IsKeyConsistent.thetaFun_eq]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem theta_ratio_algebraic_relation (h4 : 4 ∣ M) (h : 0 < M) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (h0 : ∀ c, MixedShimura2.co M T (none, c) = thetaConstantAtLevel M (tau2 T) c)
    {N d : ℕ} (hPos13 : 0 < N) (hz : Special2.seq2 M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (PreservesUpper g r M) → ℂ} (S0 : S none = Special2.seq2 M) (S1 : ∀ k, S (some k) = s * MixedShimura2.co M T k) (p : archimedeanSum r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × LayeredIndex g M)) ℤ, HasPermutationExpansion A d (2 ^ d) ∧ HasPermutationExpansion Q d (2 ^ d) ∧ aeval (S ∘ degree_blockSum_ge p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ degree_blockSum_ge p) A) = aeval (S ∘ degree_blockSum_ge p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : tau2 T ∈ siegelProof g := hT.2
  have v0 : ∀ c, S (degree_blockSum_ge p (some (0, c))) = s * thetaConstantAtLevel M (tau2 T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (thetaCharAtLevel M (tau2 T) c (localLift T o) * ex (lowerBlockMinor T o)) := fun o c => by rw [S1, co_eq_theta_mul_exp hT.1]
  have v1 : ∀ c, S (degree_blockSum_ge p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (degree_blockSum_ge p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have hSNone : S (degree_blockSum_ge p none) = Special2.seq2 M := S0
  rw [show localLift T (some p) = localLift T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + localLift T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [localLift, localLift, localLift, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [flattenMatrix, MixedShimura2.pairIndicator, a, e]
    · simp [flattenMatrix, MixedShimura2.pairIndicator, a]] at v3
  have x := fun o => GaloisActionOnDomainPoints.ex_ne_zero (lowerBlockMinor T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have hDiagSecond := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have hAtP := x (some p)
  clear x v
  generalize ex (lowerBlockMinor T (some p)) = routing_index_count_le_two_pow_T, ex (lowerBlockMinor T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (lowerBlockMinor T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = routing_lower_bound, localLift T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    localLift T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := exists_theta_nonvanishing h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := MixedShimura2.IsKeyConsistent.weightLevelSet h4 h hτ 0
  refine ⟨(exists_theta_nonvanishing h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a hAtP)),
    2 ^ g * thetaCharAtLevel M (tau2 T) b (z - w) * (s * l1 ^ 2 * routing_lower_bound ^ 2 / routing_index_count_le_two_pow_T), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ hDiagSecond)) hAtP), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := MixedShimura2.IsKeyConsistent.weightLevelSet h4 h hτ (MixedShimura2.IsKeyConsistent.liftToIntegerVector c + MixedShimura2.IsKeyConsistent.liftToIntegerVector b + MixedShimura2.IsKeyConsistent.liftToIntegerVector q)
  obtain ⟨n, y, hy⟩ := MixedShimura2.IsKeyConsistent.addition_formula_statement g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, MixedShimura2.IsKeyConsistent.liftToIntegerVector] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((HasPermutationExpansion.X _).mul (HasPermutationExpansion.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (HasPermutationExpansion.sum2 univ (D := d) (B := 1) fun η _ => (((HasPermutationExpansion.X _).pow _).mul
      ((((HasPermutationExpansion.X _).mul (HasPermutationExpansion.X _)).mul (HasPermutationExpansion.X _)).mul (HasPermutationExpansion.X _))).mono (by have := Nat.mod_lt (n η) hPos13; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (SymplecticIndex g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, hSNone, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * routing_lower_bound ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem two_mul_card_pairs_eq (n : ℕ) : 2 * Fintype.card (archimedeanSum n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def genericThetaIndependence : Prop := ∀ g M b, GrowthBounds.Good g M b → ∀ c₀ : LayeredIndex g M, ∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 → ∃ p ∈ siegelProof g,
  thetaConstantAtLevel M p c₀ ≠ 0 ∧ ∃ j : archimedeanSum g → LayeredIndex g M, AlgebraicIndependent ℚ (valueRatio M c₀ p ∘ j)

theorem exists_block_extension_of_siegel {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (r : ℕ) : ∃ T ∈ siegelBlockMatrices g r, tau2 T = τ := by
  have e : tau2 ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : CoordinateFamily (g + r)) = τ := by
    ext i j; simp [tau2]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ siegelProof g) e).mpr h⟩, e⟩

theorem polynomial_cut_statement_holds (hgZero2 : UniformThetaBoundsAndRelations) (cut : GrowthBounds.Q.BoundedDefiningEquations) (gp : genericThetaIndependence) (dq : uniformHeightOrSubspace.galoisClosedDescent) (hGoodPrime : MixedShimura2.MumfordTateAlgebraStatement) (cl : MixedShimura2.uniformThetaSelfBound) (rk : MixedShimura2.hLambdaR)
    (gc : MixedShimura2.GaloisTransportExists) (b1 : MixedShimura2.hBOne) : BoundedThetaChartEquations := by
  intro g M lv r R hRLarge c₀
  classical
  have G := hgZero2 g M lv
  have hPureBase := G.pure.1.1
  by_cases h0 : ∃ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ HasPermutationExpansion.one2.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (hGoodPrime g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, hClassify⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 hClassify
  rw [(hp T₀ t1).2.2] at c1
  have M0 := hPureBase.scaled_adjoint_product_nonneg
  have h4 : 4 ∣ M := hPureBase.grading_rep.2.1
  have hPos13 : 0 < 8 * M ^ 2 := by positivity
  have hz : Special2.seq2 M ^ (8 * M ^ 2) = 1 := by
    rw [Special2.seq2, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hPos13.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ siegelBlockMatrices g r, ∀ c, MixedShimura2.co M T (none, c) = thetaConstantAtLevel M (tau2 T) c := fun T a c =>
    (((b1 g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := exists_scale_transfer_relations c2 (mem_algebraicClosure_iff.2 (.of_pow hPos13 (hz ▸ isAlgebraic_one)) : Special2.seq2 M ∈ F.AlgNumbers)
  have ind : ∀ {σ : Type} [Fintype σ] (k : PreservesUpper g r M) (j : σ → PreservesUpper g r M), ∀ T' ∈ siegelBlockMatrices g r, MixedShimura2.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => MixedShimura2.co M T' (j i) / MixedShimura2.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * MixedShimura2.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := exists_scaled_alg_indep c
    refine alg_indep_of_specialization (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / MixedShimura2.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, hQMem, -⟩ := MixedShimura2.IsKeyConsistent.weightLevelSet h4 M0 hT.2 0
  have hCoeffNe := (nu T hT q).trans_ne hQMem
  have hCoNeZero : MixedShimura2.co M T ≠ 0 := fun e => hCoeffNe (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.AlgNumbers _ _ hCoNeZero hCoNeZero).1 _ hCoeffNe _).1 c1.ge
  have hOptionFamily := ModularZilberPink.ValuationLowerBound2.card_le_trdeg_of_indep (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) fun k => s * MixedShimura2.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT hCoeffNe (hj.restrictScalars (algebraMap ℚ F.AlgNumbers).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ hPureBase q _ hT.2 hQMem
  obtain ⟨T', hTMem, rfl⟩ := exists_block_extension_of_siegel p1 r
  have hIndStep := ind (none, q) (fun i => (none, f i)) T' hTMem ((nu T' hTMem q).trans_ne p2) (by simp only [nu T' hTMem]; exact hf)
  have hR := hPureBase.hundred_le_lam.mono hRLarge.1
  have l := fun j n (h : n ≤ 65536) => Le.of_nat2 (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.pairSub (j := j) h
  have g1 : g ≤ R := le_of_add_le_left hRLarge.2
  have r1 : r ≤ R := le_of_add_le_right hRLarge.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (hPureBase.le.1.trans hRLarge.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := GrowthBounds.le_E_one_of_Le hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have hTowerBound := GrowthBounds.le_E_one_of_Le hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (hPureBase.le.2.trans hRLarge.1))).add (l 3 1 (by norm_num))).mono
  have hE5LeE9 : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [GrowthBounds.E_comp, GrowthBounds.E_comp]; exact GrowthBounds.E_mono_index (by norm_num) R
  have hFirstLe := hRLarge.1.trans (GrowthBounds.le_E 1 R)
  have h65536LeE9 : 65536 ≤ E 9 R := hR.E 9
  have hParamSpace := hPureBase.vanishing_polynomial_linear_combination
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := exists_finite_defining_relations cut (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) fun k => s * MixedShimura2.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) hTowerBound) fun L _ _ _ y hy => (trdeg_le_of_relation_bounds (g := g) (f := fun o : Option (archimedeanSum g) => o.elim q f)
      (by convert hIndStep using 2 with o; cases o <;> rfl) hPos13 (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (hParamSpace fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, expansion_bound_mono v.2.1 hFirstLe, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, expansion_bound_mono v.2.1 hFirstLe, by
        have := v.2.2 _ hT.2 (localLift T o) s (s * ex (lowerBlockMinor T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (co_eq_theta_mul_exp hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (theta_ratio_algebraic_relation h4 M0 hT (nu T hT) hPos13 hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := two_mul_card_pairs_eq g
        have d2 := two_mul_card_pairs_eq r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) hOptionFamily)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((HasPermutationExpansion.X _).sub2 (HasPermutationExpansion.one2.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.embed2, v]⟩, fun P v => ⟨expansion_bound_mono (e1 P v).1 hE5LeE9, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := hClassify x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (siegelBlockMatrices g r) (MixedShimura2.co M) (Subfield.closure {Special2.seq2 M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 hPureBase.is_galois_of_algebraic_alg_closed σ (by
            rw [Siegel2.IsKeyConsistent.thetaComparison_eq_pow_four, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, hU1Mem, hQEq⟩
    obtain ⟨b, hBNe, P, hP⟩ := dual_apply_sum_mul_eval hU1Mem
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left hBNe
    rw [hP]
    exact mul_eq_zero_of_right _ ((Siegel2.IsKeyConsistent.eval_smul_of_isHomogeneous2 u1 s _).trans (mul_eq_zero_of_right _ (hQEq T hT)))
  have v : MixedShimura2.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end ZilberPink3.K
