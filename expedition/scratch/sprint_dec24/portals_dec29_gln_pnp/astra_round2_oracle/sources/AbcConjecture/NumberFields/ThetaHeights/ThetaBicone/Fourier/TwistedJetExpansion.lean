module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ThetaJet
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.JetExpansion

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def jetVariablePerm (σ : Characteristic g M ≃ Characteristic g M) :
    ThetaJetVariable g M ≃ ThetaJetVariable g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma jetVariableCharacteristic_perm (σ : Characteristic g M ≃ Characteristic g M)
    (x : ThetaJetVariable g M) :
    jetVariableCharacteristic (jetVariablePerm σ x) = σ (jetVariableCharacteristic x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma jetVariableInZ_perm (σ : Characteristic g M ≃ Characteristic g M)
    (x : ThetaJetVariable g M) : jetVariableInZ (jetVariablePerm σ x) = jetVariableInZ x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma weightFactor_perm (σ : Characteristic g M ≃ Characteristic g M) (f : Fin g → ℚ)
    (x : ThetaJetVariable g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : Characteristic g M × Fin g => f p.2)
        (jetVariablePerm σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : Characteristic g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma twistedThetaJetValue_eq (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) (z : Fin g → ℂ)
    (x : ThetaJetVariable g M) :
    twistedThetaJetValue M τ σ ε z x =
      ε (jetVariableCharacteristic x) * thetaJetValue M τ z (jetVariablePerm σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def monomialTwistScalar (ε : Characteristic g M → ℂ) (m : ThetaJetVariable g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (jetVariableCharacteristic x) ^ m x

private lemma monomialTwistScalar_eq_prod_slots (ε : Characteristic g M → ℂ)
    (m : ThetaJetVariable g M →₀ ℕ) :
    monomialTwistScalar ε m = ∏ s : JetSlot m, ε (jetVariableCharacteristic s.1) := by
  rw [monomialTwistScalar, Fintype.prod_sigma]
  simp

private def jetPolynomialTwist (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (P : MvPolynomial (ThetaJetVariable g M) ℂ) :
    MvPolynomial (ThetaJetVariable g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (jetVariablePerm σ) m) (P.coeff m * monomialTwistScalar ε m)

private lemma eval_jetPolynomialTwist (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (P : MvPolynomial (ThetaJetVariable g M) ℂ) :
    eval (thetaJetValue M τ z) (jetPolynomialTwist σ ε P) =
      eval (twistedThetaJetValue M τ σ ε z) P := by
  rw [eval_eq' (twistedThetaJetValue M τ σ ε z), jetPolynomialTwist, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [twistedThetaJetValue_eq, mul_pow, Finset.prod_mul_distrib, monomialTwistScalar,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (jetVariablePerm σ).symm _ _ fun y => by simp

private lemma jetFourierCoeff_eq_sum_of_subset (P : MvPolynomial (ThetaJetVariable g M) ℂ)
    (S : Finset (ThetaJetVariable g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    jetFourierCoeff P A v = ∑ m ∈ S, P.coeff m * jetMonomialFourierCoeff m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma jetFourierCoeff_jetPolynomialTwist (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (P : MvPolynomial (ThetaJetVariable g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    jetFourierCoeff (jetPolynomialTwist σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * monomialTwistScalar ε m *
        jetMonomialFourierCoeff (Finsupp.equivMapDomain (jetVariablePerm σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (jetVariablePerm σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (jetVariablePerm σ x)
  have hcoeff : ∀ m ∈ P.support,
      (jetPolynomialTwist σ ε P).coeff (Finsupp.equivMapDomain (jetVariablePerm σ) m) =
        P.coeff m * monomialTwistScalar ε m := by
    intro m hm
    rw [jetPolynomialTwist, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (jetPolynomialTwist σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (jetVariablePerm σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [jetPolynomialTwist, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [jetFourierCoeff_eq_sum_of_subset _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma finite_jetSlot_tauFrequency (hM : 0 < M) (m : ThetaJetVariable g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : JetSlot m → Fin g → ℤ | jetSlotTauFrequency n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : jetSlotShift n s j * jetSlotShift n s j ≤ A j j := by
    rw [← hn, jetSlotTauFrequency, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => jetSlotShift n s j * jetSlotShift n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : jetSlotShift n s j =
      (n s j : ℚ) + (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M := by positivity
  have ha1 : (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((jetVariableCharacteristic s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (jetSlotShift n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (jetSlotShift n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def jetSlotPerm (σ : Characteristic g M ≃ Characteristic g M)
    (m : ThetaJetVariable g M →₀ ℕ) :
    JetSlot (Finsupp.equivMapDomain (jetVariablePerm σ) m) ≃ JetSlot m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (jetVariablePerm σ).symm

private lemma sum_jetSlotPerm {X : Type*} [AddCommMonoid X]
    (σ : Characteristic g M ≃ Characteristic g M) (m : ThetaJetVariable g M →₀ ℕ)
    (n : JetSlot m → Fin g → ℤ) (f : ThetaJetVariable g M → (Fin g → ℤ) → X) :
    ∑ s : JetSlot (Finsupp.equivMapDomain (jetVariablePerm σ) m), f s.1 (n (jetSlotPerm σ m s)) =
      ∑ s : JetSlot m, f (jetVariablePerm σ s.1) (n s) :=
  Fintype.sum_equiv (jetSlotPerm σ m) _ _ fun s => by
    show f s.1 _ = f (jetVariablePerm σ ((jetVariablePerm σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma jetSlotPerm_fst (σ : Characteristic g M ≃ Characteristic g M)
    (m : ThetaJetVariable g M →₀ ℕ) (s : JetSlot (Finsupp.equivMapDomain (jetVariablePerm σ) m)) :
    s.1 = jetVariablePerm σ (jetSlotPerm σ m s).1 :=
  ((jetVariablePerm σ).apply_symm_apply s.1).symm

private lemma jetSlotShift_perm (σ : Characteristic g M ≃ Characteristic g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : ThetaJetVariable g M →₀ ℕ) (n : JetSlot m → Fin g → ℤ)
    (s : JetSlot (Finsupp.equivMapDomain (jetVariablePerm σ) m)) :
    jetSlotShift (fun s => n (jetSlotPerm σ m s)) s = jetSlotShift n (jetSlotPerm σ m s) := by
  funext j
  simp only [jetSlotShift]
  rw [jetSlotPerm_fst σ m s, jetVariableCharacteristic_perm, hσ1]

private lemma exp_eq_levelRootOfUnity_zpow (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      levelRootOfUnity M k ^ x := by
  rw [levelRootOfUnity, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma twist_phase_factor (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, exp_eq_levelRootOfUnity_zpow, map_zpow₀, hφ, ← exp_eq_levelRootOfUnity_zpow,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma twist_jetSlotPhase (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k)
    (σ : Characteristic g M ≃ Characteristic g M) (hσ : ∀ c, σ c = twistCharacteristic hM k c)
    (m : ThetaJetVariable g M →₀ ℕ) (n : JetSlot m → Fin g → ℤ) :
    monomialTwistScalar (twistScalar M k) m * jetSlotPhase (fun s => n (jetSlotPerm σ m s)) =
      φ (jetSlotPhase n) := by
  have hperm := sum_jetSlotPerm σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((jetVariableCharacteristic x).1 j : ℕ) : ℚ) / M) *
      (((jetVariableCharacteristic x).2 j : ℕ) : ℚ) / M
  simp only [jetSlotPhase, jetSlotShift]
  rw [hperm, monomialTwistScalar_eq_prod_slots]
  simp only [jetVariableCharacteristic_perm, hσ, twistCharacteristic, twistScalar, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact twist_phase_factor φ k hφ hM (n s j) _ _

private lemma twist_jetMonomialFourierCoeff (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k)
    (σ : Characteristic g M ≃ Characteristic g M) (hσ : ∀ c, σ c = twistCharacteristic hM k c)
    (m : ThetaJetVariable g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    monomialTwistScalar (twistScalar M k) m *
        jetMonomialFourierCoeff (Finsupp.equivMapDomain (jetVariablePerm σ) m) A v =
      φ (jetMonomialFourierCoeff m A v) := by
  have hσ1 : ∀ x : ThetaJetVariable g M,
      (jetVariableCharacteristic (jetVariablePerm σ x)).1 = (jetVariableCharacteristic x).1 := by
    intro x
    rw [jetVariableCharacteristic_perm, hσ]
    rfl
  have hσ1' : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have htau : ∀ n : JetSlot m → Fin g → ℤ,
      jetSlotTauFrequency (fun s => n (jetSlotPerm σ m s)) = jetSlotTauFrequency n := by
    intro n
    simp only [jetSlotTauFrequency, jetSlotShift_perm σ hσ1' m n]
    exact Equiv.sum_comp (jetSlotPerm σ m)
      (fun s => Matrix.of fun j l => jetSlotShift n s j * jetSlotShift n s l)
  have hz : ∀ n : JetSlot m → Fin g → ℤ,
      jetSlotZFrequency (fun s => n (jetSlotPerm σ m s)) = jetSlotZFrequency n := by
    intro n
    have hinz : ∀ s : JetSlot (Finsupp.equivMapDomain (jetVariablePerm σ) m),
        jetVariableInZ s.1 = jetVariableInZ (jetSlotPerm σ m s).1 := fun s => by
      rw [jetSlotPerm_fst σ m s, jetVariableInZ_perm]
    simp only [jetSlotZFrequency, jetSlotShift_perm σ hσ1' m n, hinz]
    exact Equiv.sum_comp (jetSlotPerm σ m)
      (fun s => if jetVariableInZ s.1 then jetSlotShift n s else 0)
  have hw : ∀ n : JetSlot m → Fin g → ℤ,
      jetSlotWeight (fun s => n (jetSlotPerm σ m s)) = jetSlotWeight n := by
    intro n
    unfold jetSlotWeight
    refine Fintype.prod_equiv (jetSlotPerm σ m) _ _ fun s => ?_
    rw [jetSlotShift_perm σ hσ1' m n s]
    conv_lhs => rw [jetSlotPerm_fst σ m s]
    exact weightFactor_perm σ (jetSlotShift n (jetSlotPerm σ m s)) _
  let E : {n : JetSlot m → Fin g → ℤ // jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v} ≃
      {n : JetSlot (Finsupp.equivMapDomain (jetVariablePerm σ) m) → Fin g → ℤ //
        jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (jetSlotPerm σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ jetSlotTauFrequency (fun s => n (jetSlotPerm σ m s)) = A ∧
        jetSlotZFrequency (fun s => n (jetSlotPerm σ m s)) = v
      rw [htau, hz]
  have : Finite {n : JetSlot m → Fin g → ℤ //
      jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v} :=
    ((finite_jetSlot_tauFrequency hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : JetSlot m → Fin g → ℤ //
      jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v}
  unfold jetMonomialFourierCoeff
  rw [← Equiv.tsum_eq E (fun n => (jetSlotWeight n.1 : ℂ) * jetSlotPhase n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (jetSlotPerm σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← twist_jetSlotPhase hM φ k hφ σ hσ m n.1]
  ring

private theorem jetTwistedFourierExpansion_of_expansion (hM : 0 < M)
    (h : JetFourierExpansion g M) : JetTwistedFourierExpansion g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (jetPolynomialTwist σ (twistScalar M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [eval_jetPolynomialTwist] at hs
  have hc : ∀ Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      jetFourierCoeff (jetPolynomialTwist σ (twistScalar M k) (Q.map (φ : ℂ →+* ℂ))) Av.1 Av.2 =
        φ (jetFourierCoeff Q Av.1 Av.2) := by
    intro Av
    rw [jetFourierCoeff_jetPolynomialTwist,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, jetFourierCoeff, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, twist_jetMonomialFourierCoeff hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem jetTwistedFourierExpansion_holds (g M : ℕ) (hM : 0 < M) :
    JetTwistedFourierExpansion g M hM :=
  jetTwistedFourierExpansion_of_expansion hM jetFourierExpansion_holds

end AbcNumberFields.ThetaHeights
