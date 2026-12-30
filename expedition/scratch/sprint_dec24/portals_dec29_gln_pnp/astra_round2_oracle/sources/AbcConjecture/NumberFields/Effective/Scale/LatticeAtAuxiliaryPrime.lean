import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Arith} {q : Nat.Primes}

private theorem dist_nu_nsmul_le (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).nu ((m : ℝ≥0) • y)) ((A.pl q).nu ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).nu_ray_laws _ _).1.trans ?_
  rw [Fil.centering_smul, Fil.centering_smul, HCone.dist_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Fil.dist_centered_le₂ (A.pl q).mass_one y y') (Nat.cast_nonneg m)

private theorem dist_smul_nu_nsmul_le (g : GG) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).nu ((m : ℝ≥0) • y)) ((A.pl q).nu ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).nu ((m : ℝ≥0) • y) = (A.pl q).nu ((m : ℝ≥0) • (g • y)) :=
    (Arith.nu_smul (A := A) q g ((m : ℝ≥0) • y) y ((A.pl q).nu y)).1.symm.trans
      (congrArg (A.pl q).nu (A.toLeveledPartitionPartyModel.mv_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_nu_nsmul_le m (g • y) y

theorem latticeFactsOf : LatticeFactsOf := by
  intro kits rungCombinatoricsOf₂ gramFacts standardRepLaws₂ famOfMove rpDist moveComposition₂ ladderMove
  intro A d n ι _ _ K dep τ hK hS R q m hG
  have hRung := rungCombinatoricsOf₂ K dep τ hK hS
  have hGram := gramFacts K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.conf.1
  have norms_le_uniformBound : ∀ α, K.zX ≤ sz K dep α := fun α => (hRung.size α).2
  have hfam : Fam K.S R.Z (10 * K.π) 0 :=
    (famOfMove K hK R.Z R.Z (sz K dep) 1 R.conf norms_le_uniformBound hRung.card.1).2.1
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.nat_mul_pow_le (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have he60 : 1 ≤ K.er 60 := hK.one_le_errorUnit le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := ladderMove K dep τ hK hS q R.Z ((A.pl q).nu ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59) hloc (div_nonneg hK.prob.1.le (hK.pow_pos' 20).le)
      (mul_nonneg hm (hK.errorUnit_pos₂ 59).le) hG.step
    have hB := (moveComposition₂ R.Z ((A.pl q).nu ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.pt q m) hL
    have h5 := rpDist K hK R.Z (a0 K dep τ) (aP K dep τ) R.y₀ R.yp (K.er 60) (K.er 60) 100 100 1 1
      hfam R.rep₀' R.repP.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.er 60 + K.er 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, hGram.ends]
    have hd : dist ((A.pl q).nu ((m : ℝ≥0) • R.yp)) (R.pt q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.er 60 + K.er 60 + 1)) :=
      (dist_nu_nsmul_le m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.er 59) = m * K.er 44 := by
      rw [mul_left_comm, hK.pow_mul_errorUnit (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.mul_pow_le (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.er 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.er 60 + K.er 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h44 : K.er 44 ≤ K.lam := (hK.er_anti_of_le (i := 0) (j := 44) (by norm_num)).trans_eq Ctx.Nums.errorUnit_zero
      have h60 : K.er 60 ≤ K.lam := (hK.er_anti_of_le (i := 0) (j := 60) (by norm_num)).trans_eq Ctx.Nums.errorUnit_zero
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2 hK.lam_pos.le
      linarith [hK.one_le_lam]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.pow_mul_div K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.mul_pow_le (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.prob.1.le (by norm_num) (by linarith)
    refine (moveComposition₂ R.Z (R.pt q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmu := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmu]
  ·
    intro g hoff
    have hconfY : IsConfiguration₂ (R.Z ∘ Sum.inl) (sz K dep ∘ Sum.inl) 0 :=
      kits.var.1 R.Z (sz K dep) 0 R.conf ⟨Sum.inl, Sum.inl_injective⟩
    have hfamY : Fam K.S (R.Z ∘ Sum.inl) (10 * K.π) 0 :=
      (famOfMove K hK (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) (sz K dep ∘ Sum.inl) 1 hconfY
        (fun α => norms_le_uniformBound (Sum.inl α)) hRung.card.2.1).2.1
    have h1 := (standardRepLaws₂ K hK (EffectiveUpperChainIndex K dep)).mv (R.Z ∘ Sum.inl) (aY K dep τ) R.y₀ (K.er 60) 100 1 g
      (fun α => hloc (Sum.inl α)) R.rep₀
    have h2 := (standardRepLaws₂ K hK (EffectiveUpperChainIndex K dep)).off _ _ _ _ _ 99 _ hoff h1
    have h3 := rpDist K hK (R.Z ∘ Sum.inl) (aY K dep τ) (aY K dep τ) (g • R.y₀) R.y₀ (K.er 60) (K.er 60)
      99 100 1 1 hfamY h2 R.rep₀ (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.er 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_smul_nu_nsmul_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := rpDist K hK R.Z (a0 K dep τ) (a0 K dep τ) R.y₀ R.y₀ (K.er 60) (K.er 60) 100 100 1 1
      hfam R.rep₀' R.rep₀' (by norm_num) (by norm_num) hc
    have hN : 0 ≤ nrm R.y₀.ctr := by
      have h := dist_nonneg (x := (A.pl q).nu R.y₀) (y := Chain.o)
      rwa [Place.dist_nu_o] at h
    have hgd : 0 ≤ gd K.S (a0 K dep τ) 0 := Real.sqrt_nonneg _
    have hlog : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.zs.1]
    have h73 : K.er 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := by
      refine mul_le_mul_of_nonneg_right ?_ hK.J_pos.le
      have h1 : K.er 73 ≤ K.lam := (hK.er_anti_of_le (i := 0) (j := 73) (by norm_num)).trans_eq Ctx.Nums.errorUnit_zero
      have h2 := hK.mul_pow_le (i := 0) (j := 8) (by norm_num)
      rw [pow_zero, mul_one] at h2
      nlinarith [hK.lam_pos]
    unfold LipLaw Ref.pt
    rw [Place.dist_nu_o, Fil.centering_smul, nrm_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * nrm R.y₀.ctr) = (m * Real.log (q : ℕ)) * nrm R.y₀.ctr := by ring
      _ ≤ K.L * nrm R.y₀.ctr := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (gd K.S (a0 K dep τ) 0 + K.er 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * gd K.S (a0 K dep τ) 0 + K.er 73 * K.J := by rw [mul_add, Ctx.Nums.L_mul_errorUnit]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by linarith [hGram.all]

end AbcNumberFields.E.Scale
