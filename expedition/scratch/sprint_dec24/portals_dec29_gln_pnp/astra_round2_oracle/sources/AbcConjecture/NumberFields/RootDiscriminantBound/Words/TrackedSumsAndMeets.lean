import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

private theorem d1_sup_sup_le {L : Type*} [Lattice L] [ValLat L] (a a' b b' : L) :
    ValLat.d1 (a ⊔ a') (b ⊔ b') ≤ ValLat.d1 a b + ValLat.d1 a' b' := by
  have right := ValLat.d1_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ValLat.d1_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), ValLat.d1_sup_le a b a']

private theorem d1_inf_inf_le {L : Type*} [Lattice L] [ValLat L] (a a' b b' : L) :
    ValLat.d1 (a ⊓ a') (b ⊓ b') ≤ ValLat.d1 a b + ValLat.d1 a' b' := by
  have right := ValLat.d1_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ValLat.d1_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), ValLat.d1_inf_le a b a']

private theorem markov_count {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hcc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D₀_pos
  have hq := hK.pow_pos' 60
  have h9 := hK.mul_pow_le (i := 9) (j := 20) (by norm_num)
  have h9' := (hK.pow_pos' 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.pow_mul_D₀_le
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.mu_nonneg
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have e4 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3 hq.le).trans e2

theorem trackOpsOf : TrackOpsOf := by
  intro pairCountingLawsOf A n ι _ _ K dep τ a hK _ T T' U U' ϱ ϱ' c c' hT
  have most := pairCountingLawsOf K.S
  obtain ⟨wT, dT, mT⟩ := hT
  have hD := hK.D₀_pos
  have hμ := hK.mu_nonneg
  refine ⟨fun hϱ hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨wT, dT.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      most.mono mT (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hϱ⟩
  obtain ⟨wT', dT', mT'⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, binf⟩ := K.S.laws.box.sup T T' wT wT'
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.pow_pos' 60
    positivity
  have hX : 4 - A.deg T - A.deg T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hcount := markov_count hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.deg T - A.deg T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have mSup := most.and (most.and mT mT') (most.of_below bsup hsum hε)
  have mInf := most.and (most.and mT mT') (most.of_below binf hsum hε)
  refine ⟨⟨Host.word_sup wT wT', ?_, most.mono mSup count fun P _ hP E hE => ?_⟩,
    ⟨Host.word_inf wT wT', ?_, most.mono mInf count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [d1_sup_sup_le (A.red P T) (A.red P T') (U P E) (U' P E),
      ValLat.d1_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [d1_inf_inf_le (A.red P T) (A.red P T') (U P E) (U' P E),
      ValLat.d1_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end AbcNumberFields.DegreeFree.Layer.Bounded
