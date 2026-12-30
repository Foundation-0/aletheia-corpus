import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂)
open AbcNumberFields.G (Blk BlockVariableName)

section
variable {A : Host} {n : ℕ} {K : Ctx A n}

private theorem gain_error_le (h : K.Nums) {ℓ N X₀ Xₐ : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hℓL : ℓ ≤ K.L) (hX₀ : 0 ≤ X₀) (hLX₀ : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hXₐ : 0 ≤ Xₐ) (hXₐN : Xₐ ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.er 50 * X₀ + K.er 60 * (Xₐ + 2 * (N * K.er 50)) + 1) ≤
      N * ((K.er 9 - 2 * K.er 10) * K.lam * K.J) := by
  have hJ := h.J_pos
  have hlam := h.lam_pos
  have hQ := h.Q_pos
  have hL := h.L_pos
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg hN0 (mul_nonneg hlam.le hJ.le)
  have e42 : (K.Q : ℝ) ^ 8 * K.er 50 = K.er 42 :=
    h.pow_mul_geomScale (a := 8) (i := 42) (j := 50) (by norm_num)
  have e73 : (K.Q : ℝ) ^ 31 * K.er 73 = K.er 42 :=
    h.pow_mul_geomScale (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.er 60 = K.er 73 * K.J := Ctx.Nums.L_mul_geomScale 60
  have b₁ : ℓ * (N * K.er 50 * X₀) ≤ K.er 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hℓL hX₀).trans hLX₀
    calc ℓ * (N * K.er 50 * X₀) = (N * K.er 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.er 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hN0 (h.geomScale_pos 50).le)
      _ = K.er 42 * (N * (K.lam * K.J)) / 2 := by rw [← e42]; ring
  have b₂ : ℓ * (K.er 60 * (Xₐ + 2 * (N * K.er 50))) ≤ K.er 42 * (N * (K.lam * K.J)) := by
    have h50 : K.er 50 ≤ K.lam := (h.geomScale_antitone (Nat.zero_le 50)).trans_eq Ctx.Nums.geomScale_zero
    have hin : Xₐ + 2 * (N * K.er 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h50 hN0
      linarith
    have hQ2 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.mul_pow_le (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_Q]
    have h60 := (h.geomScale_pos 60).le
    have h73 := (h.geomScale_pos 73).le
    calc ℓ * (K.er 60 * (Xₐ + 2 * (N * K.er 50)))
        ≤ K.L * (K.er 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hℓL (mul_le_mul_of_nonneg_left hin h60)
            (mul_nonneg h60 (add_nonneg hXₐ
              (mul_nonneg zero_le_two (mul_nonneg hN0 (h.geomScale_pos 50).le)))) hL.le
      _ = (K.er 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.er 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.er 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.er 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2 h73) hP
      _ = K.er 42 * (N * (K.lam * K.J)) := by rw [← e73]; ring
  have b₃ : ℓ ≤ K.er 42 * (N * (K.lam * K.J)) := by
    have hLJ : K.L ≤ K.J := div_le_self hJ.le (h.one_le_pow 13)
    have h1 : 1 ≤ K.er 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_geomScale (by norm_num)) hN) h.one_le_lam
    calc ℓ ≤ K.J := hℓL.trans hLJ
      _ ≤ (K.er 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJ.le h1
      _ = K.er 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.er 10 + 3 * K.er 42 ≤ K.er 9 := by
    have c₁ := h.hundred_mul_geomScale_le (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_geomScale_le (i := 41) (j := 42) (by norm_num)
    have c₃ := h.geomScale_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.geomScale_pos 9, h.geomScale_pos 10, h.geomScale_pos 42]
  have hmP := mul_le_mul_of_nonneg_right hm hP
  have h42P : 0 ≤ K.er 42 * (N * (K.lam * K.J)) := mul_nonneg (h.geomScale_pos 42).le hP
  have hsplit : ℓ * (N * K.er 50 * X₀ + K.er 60 * (Xₐ + 2 * (N * K.er 50)) + 1) =
      ℓ * (N * K.er 50 * X₀) + ℓ * (K.er 60 * (Xₐ + 2 * (N * K.er 50))) + ℓ := by ring
  have hgoal : N * ((K.er 9 - 2 * K.er 10) * K.lam * K.J) =
      K.er 9 * (N * (K.lam * K.J)) - 2 * (K.er 10 * (N * (K.lam * K.J))) := by ring
  have hmP' : 2 * (K.er 10 * (N * (K.lam * K.J))) + 3 * (K.er 42 * (N * (K.lam * K.J))) ≤
      K.er 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.er 10 + 3 * K.er 42) * (N * (K.lam * K.J)) =
        2 * (K.er 10 * (N * (K.lam * K.J))) + 3 * (K.er 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem anchorGainOf : AnchorGainOf := by
  intro rungCombinatoricsOf₂ gramFacts gramGain stdRepExtension boxMoves rpDist A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have rf := rungCombinatoricsOf₂ K dep τ h hs
  have gf := gramFacts K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hlog : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hℓ0 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog
  have hℓL : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.zs.1])
  obtain ⟨a, ha_base, ha_off, ha_nrm, ha_gain⟩ :=
    gramGain K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have rpA : K.IsStandardRep R.Z (K.rows (VariableIndex K dep)) a y (N * K.er 50) 10 (K.Q ^ 10) :=
    stdRepExtension K h (base K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.conf.1 rf.base_inj rf.kind.2
      ha_base ha_off hy
  have fam : K.S.Fam R.Z ((10 : ℕ) * K.π) :=
    ((boxMoves K h).2 R.Z (sz K dep) R.conf rf.card.1).1 (fun α => (rf.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.nat_mul_pow_le (i := 10) (j := 59) (by norm_num)
    have h2 := h.nat_one_le_pow 10
    omega
  have dst := (rpDist K h R.Z (K.rows (VariableIndex K dep)) a (a0 K dep τ) y R.y₀ (N * K.er 50) (K.er 60)
    10 100 (K.Q ^ 10) 1 fam rpA R.rep₀' le_rfl (by norm_num) hc).2.1
  have auxiliaryFunction₃ := ((A.pl q).busemann_nu_bounds y ((m : ℝ≥0) • R.y₀)).1
  rw [Fil.centering_smul, HCone.coneInner_smul_right, NNReal.coe_natCast] at auxiliaryFunction₃
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * ip y.ctr R.y₀.ctr) ≤
      Real.log ((q : ℕ) : ℝ) * (A.pl q).b y (R.pt q m) :=
    mul_le_mul_of_nonneg_left auxiliaryFunction₃ hlog
  have hX₀ : 0 ≤ gd K.S (a0 K dep τ) 0 := by unfold gd; exact Real.sqrt_nonneg _
  have hXₐ : 0 ≤ gd K.S a 0 := by unfold gd; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (Gam K.S (fun x => (a x : ℝ))
      (fun x => (a0 K dep τ x : ℝ)) - (N * K.er 50 * gd K.S (a0 K dep τ) 0 +
        K.er 60 * (gd K.S a 0 + 2 * (N * K.er 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * ip y.ctr R.y₀.ctr :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hℓ0
  have herr := gain_error_le h (N := N) (Nat.one_le_cast.2 hN) hℓ0 hℓL hX₀ gf.all hXₐ ha_nrm
  linarith [ha_gain, hI, hb, herr]

end AbcNumberFields.DegreeFree.Layer.Bounded
