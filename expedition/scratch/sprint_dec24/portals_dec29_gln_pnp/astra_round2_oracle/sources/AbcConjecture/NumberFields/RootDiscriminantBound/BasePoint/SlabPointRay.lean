import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.G (Blk BlockVariableName)

private theorem center_box_eq {L : Type*} [RkLat L] (u w : Fil L) : u.ctr ⊞₂ w.ctr = (u ⊞₂ w).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box,
    HCone.box_comm, Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

private theorem sqrt_two_mul_le_of_le {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem anchorRayOf : AnchorRayOf := by
  intro rungCombinatoricsOf₂ gramFacts standardRepLaws₂ boxMoves rpDist A n ι _ _ K dep τ hK hS R q m hg ω hω hcl x hx
  have hR := rungCombinatoricsOf₂ K dep τ hK hS
  have hG := gramFacts K dep τ hK hS
  have L := standardRepLaws₂ K hK R.F (K.rows (BlockVariableName dep))
  have fam : K.S.Fam R.F ((10 : ℕ) * K.π) :=
    ((boxMoves K hK).2 R.F (sz K dep ∘ base K dep τ) R.confF hR.card.2.2).1
      (fun α => (hR.size (base K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.IsStandardRep R.F (K.rows (BlockVariableName dep)) (th K dep τ ω) (R.Θ ω) (K.er 60) 100 1 := R.repΘ ω
  have hxN := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have q23 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.nat_mul_pow_le (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.nat_one_le_pow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.Q_ge]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have q10 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.nat_mul_pow_le (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.Q_ge (Nat.le_self_pow (by norm_num) _))
  have dΘx := rpDist K hK R.F _ _ _ _ _ _ _ 100 10 _ _ fam hΘ hxN (by norm_num) (by norm_num) q23
  have dx := rpDist K hK R.F _ _ _ _ _ _ _ 10 10 _ _ fam hx hx (by norm_num) (by norm_num) q10
  have dΘ := rpDist K hK R.F _ _ _ _ _ _ _ 100 100 _ _ fam hΘ hΘ (by norm_num) (by norm_num) q0
  have hω1 : ∀ β : Blk dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.Blk.l β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.Blk.l β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have gw := (hG.wt_nrm 1 0 (fun β => ω (G.Blk.l β)) hω1).1
  simp only [Nat.cast_one, one_smul, one_mul] at gw
  have gcut := hG.th_cut ω hω
  have gth := hG.th_nrm ω
  have hQ := hK.Q_ge'
  have hlam := hK.one_le_lam
  have hJ := hK.J_pos
  have hL0 := hK.L_pos
  have e60 := (hK.geomScale_antitone (Nat.zero_le 60)).trans_eq Ctx.Nums.geomScale_zero
  have e50 := (hK.geomScale_antitone (Nat.zero_le 50)).trans_eq Ctx.Nums.geomScale_zero
  have e37 := (hK.geomScale_antitone (Nat.zero_le 37)).trans_eq Ctx.Nums.geomScale_zero
  have hlam0 : 0 ≤ K.lam := hK.lam_pos.le
  have cQ2 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.mul_pow_le (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hlam0
  have cQ14 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.mul_pow_le (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hlam0
  have cQ : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hlam0
  have eN : ((K.Q ^ 13 : ℕ) : ℝ) * K.er 50 = K.er 37 := by
    rw [Nat.cast_pow]; exact hK.pow_mul_geomScale rfl
  have hnx : nrm x.ctr ≤ K.Q * K.lam := by
    have := (abs_le.1 dx.2.2.1).2
    linarith
  have hnt : nrm (R.Θ ω).ctr ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 dΘ.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 dΘx.1).2
    linarith
  have hdc : dist (R.Θ ω).ctr (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).ctr ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (Fil.dist_centered_le₂ (show AbcFoundations.mass (A.M.Sub Unit) = 1 from A.mass) _ _).trans hD
  have hNx : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).ctr = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.ctr := Fil.centering_smul _ _
  rw [hNx] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have hlog : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have huL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.zs.1))
  have hLu := hg.lo
  have kL : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.er 11 * K.J := by
    simp only [Ctx.L, Ctx.Nums.geomScale_eq_div_pow]; field_simp
  have kJ : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.pow_mul_L
  have obj65 : K.er 11 ≤ K.er 10 := hK.geomScale_antitone (by norm_num)
  have e10p := hK.geomScale_pos 10
  have e11p := hK.geomScale_pos 11
  have tri : nrm (R.Θ ω).ctr ≤ (K.Q : ℝ) ^ 13 * nrm x.ctr + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : nrm (R.Θ ω).ctr ≤ dist (R.Θ ω).ctr (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.ctr) +
        nrm (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.ctr) := dist_triangle _ _ _
    rw [HCone.nrm_smul, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.referenceLattice q m ω) (R.pt q m) ≤ m * nrm (R.Θ ω).ctr := by
      unfold Ref.referenceLattice Ref.pt
      rw [HCone.smul_box]
      refine ((A.pl q).nu_ray_laws _ _).1.trans_eq ?_
      rw [← center_box_eq, dist_comm, HCone.dist_box_self, Fil.centering_smul, HCone.nrm_smul,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd hlog.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * nrm (R.Θ ω).ctr ≤ K.L * nrm (R.Θ ω).ctr :=
      mul_le_mul_of_nonneg_right huL (nrm_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left tri hL0.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * nrm x.ctr + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * nrm x.ctr + 8 / 10 * (K.er 11 * K.J) := by
      rw [← kL, ← kJ]; ring
    have h₅ : K.er 11 * K.J ≤ K.er 10 * K.J := mul_le_mul_of_nonneg_right obj65 hJ.le
    have h₆ : 0 ≤ K.er 11 * K.J := by positivity
    linarith
  ·
    unfold Ref.referenceLattice Ref.pt
    rw [HCone.smul_box]
    have g1 := K.S.laws.twist.ray q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Fil.centering_smul, HCone.coneInner_smul_right, NNReal.coe_natCast] at g1
    have my : K.Mild 1 R.y₀ := R.rep₀.1
    have mΘ : K.Mild 1 (R.Θ ω) := (R.repΘ ω).1
    have g2 := K.S.laws.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.Q_ge]) _)
    rw [NNReal.coe_natCast] at g2
    have c24 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.col q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hcl.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.crossDefect q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * nrm (R.Θ ω).ctr ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [c24] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * nrm (R.Θ ω).ctr ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * nrm (R.Θ ω).ctr ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := sqrt_two_mul_le_of_le hK.Q_pos hm1 (nrm_nonneg _) hcd
    have kA : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [Ctx.L]; field_simp
    have kB : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.er 11 * K.J) := by
      simp only [Ctx.L, Ctx.Nums.geomScale_eq_div_pow]; field_simp
    have k43 : K.J / (K.Q : ℝ) ^ 43 ≤ K.er 11 * K.J := by
      have h₁ : K.er 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [Ctx.Nums.geomScale_eq_div_pow]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.er 43 * K.J ≤ K.er 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.geomScale_antitone (by norm_num)) hJ.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12 := by
      have := nrm_nonneg (R.Θ ω).ctr
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.er 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right huL hS1
      have h₂ : nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hnv := nrm_nonneg v.ctr
    set cd := A.B.crossDefect q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hcdef
    have hsqL : Real.log (q : ℕ) * (nrm v.ctr * √(2 * cd)) ≤
        nrm v.ctr * (28 / 10 * (K.er 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hlog.le hnv)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hnv
      calc Real.log (q : ℕ) * (nrm v.ctr * √(2 * cd))
          = Real.log (q : ℕ) * nrm v.ctr * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * nrm v.ctr *
            (m * (2 / (K.Q : ℝ) ^ 30 + nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12)) := h₁
        _ = nrm v.ctr * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + nrm (R.Θ ω).ctr / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := HCone.product_sub_product_le v.ctr (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).ctr (R.Θ ω).ctr
    rw [hNx, HCone.coneInner_smul_right, cN] at hip
    have hdc' : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.ctr) (R.Θ ω).ctr ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (nrm v.ctr * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.ctr) (R.Θ ω).ctr) ≤
        nrm v.ctr * (8 / 10 * (K.er 11 * K.J)) := by
      have h₁ := mul_le_mul huL (mul_le_mul_of_nonneg_left hdc' hnv) (mul_nonneg hnv dist_nonneg)
        hL0.le
      calc _ ≤ K.L * (nrm v.ctr * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = nrm v.ctr * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [kL]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← kJ]; exact mul_le_mul_of_nonneg_right huL (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hLu (pow_pos hK.Q_pos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [Ctx.L]; field_simp
      linarith
    have hJ47 : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJ (pow_pos hK.Q_pos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hipx := HCone.abs_coneInner_le v.ctr x.ctr
    have hI3 : -(nrm v.ctr * (K.er 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * ip v.ctr x.ctr := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * ip v.ctr x.ctr| ≤
          K.J / (K.Q : ℝ) ^ 47 * (nrm v.ctr * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hipx.trans (mul_le_mul_of_nonneg_left hnx hnv)) (abs_nonneg _)
          hJ47.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (nrm v.ctr * (K.Q * K.lam)) =
          nrm v.ctr * (K.er 46 * K.J) := by
        rw [Ctx.Nums.geomScale_eq_div_pow]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * ip v.ctr x.ctr)
      linarith
    have hE : K.er 46 * K.J + 36 / 10 * (K.er 11 * K.J) ≤ K.er 10 * K.J := by
      have h₁ : K.er 46 * K.J ≤ K.er 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.geomScale_antitone (by norm_num)) hJ.le
      have h₂ : 100 * K.er 11 * K.J ≤ K.er 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.hundred_mul_geomScale_le (by norm_num)) hJ.le
      have h₃ : 0 ≤ K.er 11 * K.J := by positivity
      linarith
    have hE' := mul_le_mul_of_nonneg_left hE hnv
    have g1' := mul_le_mul_of_nonneg_left g1 hlog.le
    have hI4 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
