module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm

@[expose] public section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private theorem eval₂Hom_const_apply {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem mem_thetaRelations_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Characteristic g M) L) :
    P ∈ thetaRelations L i τ M ↔ ∀ z, eval₂ i (fun c => thetaFunction M τ z c) P = 0 := by
  unfold thetaRelations
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [eval₂Hom_const_apply] at hz
    exact hz
  · intro h
    funext z
    rw [eval₂Hom_const_apply]
    exact h z

private theorem map_ne_zero_of_eval₂_ne_zero {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} (hρ : IsThetaCone L i τ M F ρ)
    (P : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => thetaFunction M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, mem_thetaRelations_iff] at hmem
  exact hz (hmem z)

private theorem eval₂_substituteThetaNulls {L : Type} [Field L] (i : L →+* ℂ)
    (y : Characteristic g M → L) (v : Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L) :
    eval₂ i v (substituteThetaNulls y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold substituteThetaNulls
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem eval₂_sumElim_smul {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem isHomogeneous_substituteThetaNulls {L : Type} [Field L] (y : Characteristic g M → L)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (functionDegreeWeight g M) e) :
    (substituteThetaNulls y P).IsHomogeneous e := by
  classical
  unfold substituteThetaNulls
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have hprod : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (Characteristic g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, functionDegreeWeight g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [functionDegreeWeight] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [functionDegreeWeight] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, functionDegreeWeight g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at hprod
  simpa [algebraMap_eq] using hprod.C_mul (P.coeff m)

private theorem exists_map_eq {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem isWeightedHomogeneous_of_map {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem exists_thetaConstant_ne_zero {T : Finset (Characteristic g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : IsQuarterTransversal M T)
    (h : eval (thetaVector M τ) (chiProduct T) ≠ 0) : ∃ c, thetaConstant M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [chiProduct, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem normalizedFormAtOf_holds : NormalizedFormAtOf := by
  intro hEx hTw hMod hDen hTB hOverL hNZ hRange hcyc hext hZJ hchi _ g
  obtain ⟨M₁, hM₁, hEx'⟩ := hEx g
  obtain ⟨M₂, hM₂, hOverL'⟩ := hOverL g
  obtain ⟨M₃, hM₃, hZJ'⟩ := hZJ g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hM₃) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := hZJ' M hM h3 τ hτ 0
  obtain ⟨T, hT, hTne⟩ := hchi g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := exists_thetaConstant_ne_zero τ hT hTne
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, hid, z₁, hBz, hWz⟩ := hEx' M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (biconeValue M τ z₁) A *
      thetaConstant M τ b ^ 2 * thetaFunction M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← hid τ hτ z₁]
    exact mul_ne_zero hBz hWz
  have hAz : eval (biconeValue M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : thetaFunction M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨AL, rfl⟩ := exists_map_eq i A fun m => hRange M L i ζ' hζ' _ (hAK m)
  obtain ⟨BL, rfl⟩ := exists_map_eq i B fun m => hRange M L i ζ' hζ' _ (hBK m)
  have hAL : IsBihomogeneous AL d e :=
    ⟨isWeightedHomogeneous_of_map i hA.1, isWeightedHomogeneous_of_map i hA.2⟩
  have hBL : IsBihomogeneous BL d e :=
    ⟨isWeightedHomogeneous_of_map i hB.1, isWeightedHomogeneous_of_map i hB.2⟩
  obtain ⟨κ₀, hκ₀⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L),
      P.IsWeightedHomogeneous (nullDegreeWeight g M) d →
      eval (biconeValue M τ z) (P.map i) =
        κ₀ ^ d * eval₂ i (fun c => thetaFunction M τ z c) (substituteThetaNulls y P) := by
    intro z P hP
    rw [eval_map, eval₂_substituteThetaNulls, ← eval₂_sumElim_smul i κ₀ _ _ P d hP]
    unfold biconeValue
    rw [hκ₀]
  have hρA : ρ (substituteThetaNulls y AL) ≠ 0 := by
    refine map_ne_zero_of_eval₂_ne_zero hρ _ z₁ fun h => hAz ?_
    rw [hsub z₁ AL hAL.1, h, mul_zero]
  have hρB : ρ (substituteThetaNulls y BL) ≠ 0 := by
    refine map_ne_zero_of_eval₂_ne_zero hρ _ z₁ fun h => hBz ?_
    rw [hsub z₁ BL hBL.1, h, mul_zero]
  have hρc₀ : ρ (X (I none)) ≠ 0 :=
    map_ne_zero_of_eval₂_ne_zero hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := hNZ g M τ hM hτ (zeroCharacteristic hM)
  have hρ0 : ρ (X (zeroCharacteristic hM)) ≠ 0 :=
    map_ne_zero_of_eval₂_ne_zero hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [hκ₀]
    simp [h]
  have hgen := hOverL' M hM h2 τ hτ L i y ⟨κ₀, hκ₀⟩ hζ
  obtain ⟨x, hx, hxT⟩ := hTB g M hM τ hτ L i F ρ hρ hρ0 hgen I ⟨z₁, hWz⟩
  obtain ⟨m₀, hmc, hmf⟩ := hMod g M hM L y F ρ b (substituteThetaNulls y AL)
    (substituteThetaNulls y BL) e x (isHomogeneous_substituteThetaNulls y AL e hAL.2)
    (isHomogeneous_substituteThetaNulls y BL e hBL.2) hρA hρB hyb hρ0 hxT
  refine ⟨m₀, fun s k hk hks σ hσ τ' κ hτ' hker hnull => ?_⟩
  obtain ⟨φ, hφ⟩ := hext L i s
  have hφs : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have hφζ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k := by
    rw [← hζ', hφ, hks ζ' hζ']
  have htw := hTw g M hM φ k hk hφζ σ hσ I b (AL.map i) (BL.map i) hAK hBK hid τ' hτ'
  simp only [map_map, hφs] at htw
  have hε : ∀ c : Characteristic g M, twistScalar M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', hT'ne⟩ := hchi g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := exists_thetaConstant_ne_zero τ' hT' hT'ne
    intro h
    have hc := congrFun hnull (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact hDen g M hM L y F ρ m₀ I b AL BL d e s τ' σ (twistScalar M k) κ hAL hBL hyb hκ hρA hρc₀
    (fun j => by rw [hmc j]; exact hx j) hmf hτ' hε hker hnull htw

end AbcNumberFields.ThetaHeights
