import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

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

private theorem markov_count {A : Arith} {d : Degree A} {n : ℕ} {K : Ctx d n} (hK : K.Nums) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hcc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D₀_pos
  have hμ := hK.mu_nonneg
  have hq := hK.pow_pos' 60
  have h9 := hK.mul_pow_le (i := 9) (j := 20) (by norm_num)
  have h9' := (hK.pow_pos' 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.lost.2.2.trans e1)
  have e3 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3 hq.le).trans e2

theorem trackOpsOf : TrackOpsOf := by
  intro kits A d n ι _ _ K dep τ a hK _ T T' U U' ϱ ϱ' c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, ofSum, -⟩ := kits.world
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := kits.steps
  obtain ⟨wT, dT, mT⟩ := hT
  have hD := hK.D₀_pos
  have hμ := hK.mu_nonneg
  refine ⟨fun hϱ hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨wT, dT.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ mT (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hϱ⟩⟩
  obtain ⟨wT', dT', mT'⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' wT wT'
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.supDef P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (AbcFoundations.WindowLength.summable_supDef d wT wT').sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold Steps.iotaAt at hi
    calc ∑ P ∈ s, A.supDef P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.supDef P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have mS := ofSum K.S (fun P => A.supDef P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.pow_pos' 60; positivity) hsum
  have mAll := both K.S _ _ _ _ (both K.S _ _ _ _ mT mT') mS
  have hcount := markov_count hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨Arith.word_sup wT wT', ?_, mono K.S _ _ _ _ mAll count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨Arith.word_inf wT wT', ?_, mono K.S _ _ _ _ mAll count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' wT wT').1
    have s := d1_sup_sup_le (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [ValLat.d1_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' wT wT').2
    have s := d1_inf_inf_le (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [ValLat.d1_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end AbcNumberFields.E.Scale
