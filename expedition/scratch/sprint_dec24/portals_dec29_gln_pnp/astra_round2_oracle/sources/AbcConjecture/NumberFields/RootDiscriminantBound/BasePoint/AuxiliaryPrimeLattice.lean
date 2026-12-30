import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)
open AbcNumberFields.E.Scale (app)
open AbcNumberFields.G (Blk BlockVariableName)

namespace LatticeFacts

variable {A : Host} {q : Nat.Primes}

theorem dist_nu_nsmul_le (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).nu ((m : ℝ≥0) • y)) ((A.pl q).nu ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).nu_ray_laws _ _).1.trans ?_
  rw [Fil.centering_smul, Fil.centering_smul, HCone.dist_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Fil.dist_centered_le₂ (A.pl q).mass_one y y') (Nat.cast_nonneg m)

theorem dist_smul_nu_nsmul_le (g : GG) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).nu ((m : ℝ≥0) • y)) ((A.pl q).nu ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).nu ((m : ℝ≥0) • y) = (A.pl q).nu ((m : ℝ≥0) • (g • y)) :=
    (A.nu_smul q g ((m : ℝ≥0) • y) y ((A.pl q).nu y)).1.symm.trans
      (congrArg (A.pl q).nu (A.toLeveledPartitionPartyModel.mv_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_nu_nsmul_le m (g • y) y

end LatticeFacts

open LatticeFacts in
theorem latticeFactsOf : LatticeFactsOf := by
  intro rungCombinatoricsOf₂ gramFacts standardRepLaws₂ boxMoves rpDist moveComposition₂ ladderMove A n ι _ _ K dep τ hK hS R q m hG
  have hRung := rungCombinatoricsOf₂ K dep τ hK hS
  have hGram := gramFacts K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.conf.1
  have norms_le_uniformBound : ∀ α, K.zX ≤ sz K dep α := fun α => (hRung.size α).2
  have hfam : K.S.Fam R.Z ((10 : ℕ) * K.π) :=
    ((boxMoves K hK).2 R.Z (sz K dep) R.conf hRung.card.1).1 norms_le_uniformBound 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.nat_mul_pow_le (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have he60 : 1 ≤ K.er 60 := hK.one_le_geomScale le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := ladderMove K dep τ hK hS q R.Z ((A.pl q).nu ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59) hloc (div_nonneg hK.prob.1.le (hK.pow_pos' 20).le)
      (mul_nonneg hm (hK.geomScale_pos 59).le) hG.step
    have hB := (moveComposition₂ R.Z ((A.pl q).nu ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.pt q m) hL
    have h5 := rpDist K hK R.Z (K.rows _) (a0 K dep τ) (aP K dep τ) R.y₀ R.yp (K.er 60) (K.er 60)
      100 100 1 1 hfam R.rep₀' R.repP.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.er 60 + K.er 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, hGram.ends]
    have hd : dist ((A.pl q).nu ((m : ℝ≥0) • R.yp)) (R.pt q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.er 60 + K.er 60 + 1)) :=
      (dist_nu_nsmul_le m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.er 59) = m * K.er 44 := by
      rw [mul_left_comm, hK.pow_mul_geomScale (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.mul_pow_le (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.er 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.er 60 + K.er 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h44 : K.er 44 ≤ K.lam :=
        (hK.geomScale_antitone (i := 0) (j := 44) (by norm_num)).trans_eq Ctx.Nums.geomScale_zero
      have h60 : K.er 60 ≤ K.lam :=
        (hK.geomScale_antitone (i := 0) (j := 60) (by norm_num)).trans_eq Ctx.Nums.geomScale_zero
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
    have hconfY : IsConfiguration₂ (R.Z ∘ Prod.map Sum.inl id) (K.fl (sz K dep ∘ Sum.inl)) 0 :=
      AbcNumberFields.E.varTop.1 R.Z _ 0 R.conf
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hfamY : K.S.Fam (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((boxMoves K hK).2 _ (sz K dep ∘ Sum.inl) hconfY hRung.card.2.1).1 (fun α => norms_le_uniformBound _) 10
        (by norm_num)
    have hpull : Pulls id (K.rows (UpperChainIndex K dep)) (K.rows (UpperChainIndex K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hoff' : Off (mvF g (R.Z ∘ Prod.map Sum.inl id)) (app id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (standardRepLaws₂ K hK (R.Z ∘ Prod.map Sum.inl id) (K.rows (UpperChainIndex K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.rows (UpperChainIndex K dep)) g (aY K dep τ) R.y₀ (K.er 60) 99 1 1
      (fun α => hloc _) hoff' hpull R.rep₀
    have h3 := rpDist K hK (R.Z ∘ Prod.map Sum.inl id) (K.rows (UpperChainIndex K dep)) (aY K dep τ) (aY K dep τ)
      (g • R.y₀) R.y₀ (K.er 60) (K.er 60) 99 100 1 1 hfamY h2 R.rep₀ (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.er 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_smul_nu_nsmul_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := rpDist K hK R.Z (K.rows _) (a0 K dep τ) (a0 K dep τ) R.y₀ R.y₀ (K.er 60) (K.er 60)
      100 100 1 1 hfam R.rep₀' R.rep₀' (by norm_num) (by norm_num) hc
    have hN : 0 ≤ nrm R.y₀.ctr := by
      have h := dist_nonneg (x := (A.pl q).nu R.y₀) (y := Chain.o)
      rwa [Place.dist_nu_o] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.zs.1]
    unfold LipLaw Ref.pt
    rw [Place.dist_nu_o, Fil.centering_smul, nrm_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * nrm R.y₀.ctr) = (m * Real.log (q : ℕ)) * nrm R.y₀.ctr := by ring
      _ ≤ K.L * nrm R.y₀.ctr := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (gd K.S (a0 K dep τ) 0 + K.er 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * gd K.S (a0 K dep τ) 0 + K.er 73 * K.J := by rw [mul_add, Ctx.Nums.L_mul_geomScale]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h73 : K.er 73 ≤ K.lam :=
            (hK.geomScale_antitone (i := 0) (j := 73) (by norm_num)).trans_eq Ctx.Nums.geomScale_zero
          have h8 := hK.mul_pow_le (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h8
          have hlJ : K.er 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.lam_pos]) hK.J_pos.le
          linarith [hGram.all]

end AbcNumberFields.DegreeFree.Layer.Bounded
