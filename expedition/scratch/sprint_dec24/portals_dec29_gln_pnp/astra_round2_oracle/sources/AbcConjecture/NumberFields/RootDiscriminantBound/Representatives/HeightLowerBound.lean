import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.G (Blk BlockVariableName)

theorem heightLowerOf : HeightLowerOf := by
  intro shapedFiltrationLawsOf rungCombinatoricsOf₂ gramFacts mildClosure _ boxMoves rpDist A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hgain := a.gain N s t y hN hst hrp
  have hmid : K.Mid y := (mildClosure K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hshaped := (shapedFiltrationLawsOf K.S a.F).rep _ _ y _ _ _ hrp.2
  have hshaped' : K.S.Shaped a.F y (N * K.er 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hshaped
    exact hshaped
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJ := hK.J_pos
  have hlam := hK.one_le_lam
  have e10 := hK.geomScale_pos 10
  have e40 := hK.geomScale_pos 40
  have e50 := hK.geomScale_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.er 50 := mul_nonneg (Nat.cast_nonneg N) e50.le
  have htop := a.top y (N * K.er 50) hmid he0 hshaped'
  unfold Host.TwistedHeight at htop
  have hfam := ((boxMoves K hK).2 a.F a.zF a.conf (rungCombinatoricsOf₂ K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.nat_mul_pow_le (show 10 < 59 by norm_num)
  have hnrm := (rpDist K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : nrm y.ctr ≤ N * (9 / 10 * K.Q * K.lam) + N * K.er 50 := by
    have hw := ((gramFacts K dep τ hK hS).wt_nrm N s t hst).1
    have := (abs_le.1 hnrm).2
    linarith
  have hQe : (K.Q : ℝ) * K.er 10 = K.er 9 := hK.Q_mul_geomScale_succ 9
  have h39 : (K.Q : ℝ) ^ 11 * K.er 50 = K.er 39 := hK.pow_mul_geomScale (by norm_num)
  have h50 : K.er 50 ≤ K.lam := by
    have := hK.geomScale_antitone (show 0 ≤ 50 by norm_num)
    rwa [Ctx.Nums.geomScale_zero] at this
  have c10 := hK.hundred_mul_geomScale_le (show 9 < 10 by norm_num)
  have c39 := hK.hundred_mul_geomScale_le (show 9 < 39 by norm_num)
  have c40 := hK.hundred_mul_geomScale_le (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJ.le) (zero_le_one.trans hlam)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hlam
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJ.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.er 10 * K.J * nrm y.ctr ≤
      K.er 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.er 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg e10.le hJ.le)
  have a2 : K.er 10 * K.J * (N * K.er 50) ≤ K.er 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.er 10 * K.J * (N * K.er 50) = (K.er 10 * K.J * N) * K.er 50 := by ring
      _ ≤ (K.er 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h50 (mul_nonneg (mul_nonneg e10.le hJ.le) (Nat.cast_nonneg N))
      _ = K.er 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.er 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.er 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.er 50) =
      K.er 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h39]; ring
  have a5 : K.er 40 * K.J ≤ K.er 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 e40.le
  have b10 := mul_le_mul_of_nonneg_right c10 hP0
  have b39 := mul_le_mul_of_nonneg_right c39 hP0
  have b40 := mul_le_mul_of_nonneg_right c40 hP0
  have b9 := mul_nonneg (hK.geomScale_pos 9).le hP0
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
