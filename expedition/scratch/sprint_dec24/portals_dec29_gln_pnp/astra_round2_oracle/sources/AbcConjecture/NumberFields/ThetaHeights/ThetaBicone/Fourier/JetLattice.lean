module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ThetaJet

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {g M : ℕ}

private theorem jetSlotPhase_mem (hM : 0 < M) {m : ThetaJetVariable g M →₀ ℕ}
    (n : JetSlot m → Fin g → ℤ) : jetSlotPhase n ∈ levelCyclotomicField M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, jetSlotShift n s j *
        (((jetVariableCharacteristic s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((jetVariableCharacteristic s.1).1 j : ℕ)) *
        ((jetVariableCharacteristic s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [jetSlotShift]
    field_simp
  rw [jetSlotPhase, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((jetVariableCharacteristic s.1).1 j : ℕ)) *
    ((jetVariableCharacteristic s.1).2 j : ℕ)
  have hphase : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      levelRootOfUnity M 1 ^ r := by
    rw [levelRootOfUnity, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hphase]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem jetSlotTauFrequency_finite (hM : 0 < M) (m : ThetaJetVariable g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : JetSlot m → Fin g → ℤ | jetSlotTauFrequency n = A} := by
  refine (Set.Finite.pi (t := fun _ : JetSlot m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : jetSlotShift n s j * jetSlotShift n s j ≤ A j j := by
    rw [← hn, jetSlotTauFrequency, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => jetSlotShift n s j * jetSlotShift n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M := by positivity
  have ha1 : (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((jetVariableCharacteristic s.1).1 j).isLt
  have hu : jetSlotShift n s j =
      n s j + (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |jetSlotShift n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (jetSlotShift n s j), abs_nonneg (jetSlotShift n s j),
      sq_nonneg (|jetSlotShift n s j| - 1)]
  have h1 := le_abs_self (jetSlotShift n s j)
  have h2 := neg_abs_le (jetSlotShift n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem jetSlotTauFrequency_isSymm {m : ThetaJetVariable g M →₀ ℕ}
    (n : JetSlot m → Fin g → ℤ) : (jetSlotTauFrequency n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [jetSlotTauFrequency, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem jetSlotTauFrequency_den (hM : 0 < M) {m : ThetaJetVariable g M →₀ ℕ}
    (n : JetSlot m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * jetSlotTauFrequency n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * jetSlotTauFrequency n j k =
      ((∑ s, (n s j * M + ((jetVariableCharacteristic s.1).1 j : ℕ)) *
        (n s k * M + ((jetVariableCharacteristic s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [jetSlotTauFrequency, Matrix.sum_apply, Matrix.of_apply, jetSlotShift]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem jetSlotZFrequency_den (hM : 0 < M) {m : ThetaJetVariable g M →₀ ℕ}
    (n : JetSlot m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * jetSlotZFrequency n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * jetSlotZFrequency n j =
      ((∑ s, if jetVariableInZ s.1 then
        (M : ℤ) * (n s j * M + ((jetVariableCharacteristic s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [jetSlotZFrequency, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [jetSlotShift]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem jetFourierLattice_holds (g M : ℕ) : JetFourierLattice g M := by
  intro hM m A v
  have hfin : Set.Finite {n : JetSlot m → Fin g → ℤ |
      jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v} :=
    (jetSlotTauFrequency_finite hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun hne => ?_⟩
  · have : Finite {n : JetSlot m → Fin g → ℤ //
        jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v} := hfin
    have := Fintype.ofFinite {n : JetSlot m → Fin g → ℤ //
        jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v}
    rw [jetMonomialFourierCoeff, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (jetSlotPhase_mem hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, hv⟩⟩ : Nonempty {n : JetSlot m → Fin g → ℤ //
        jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hne (by rw [jetMonomialFourierCoeff, tsum_empty])
    subst hA hv
    exact ⟨jetSlotTauFrequency_isSymm n, jetSlotTauFrequency_den hM n,
      jetSlotZFrequency_den hM n⟩

end AbcNumberFields.ThetaHeights
