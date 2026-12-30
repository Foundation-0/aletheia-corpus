import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericPointStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.GenericDerivationRelation

open MvPolynomial

noncomputable section

section Elim

variable {Kf : Type*} [Field Kf] [CharZero Kf] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem chain_eval₂ (φ : R →+* Kf) (η : Fin 10 → Kf) (δ : Derivation ℚ Kf Kf)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem pderiv_out (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem elim_aux (φ : R →+* Kf) (η : Fin 10 → Kf) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ Kf Kf)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G hdeg hG hS hev
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, hjS, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have hdeg' : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have hev' : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := chain_eval₂ φ η (δ j) (hφ j hjS) G
        rw [hev, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j hjS j hjS, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases hbS : b ∈ S
          · rw [hη j hjS b hbS, if_neg hb, mul_zero]
          · rw [pderiv_out S G hS b hbS, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, hφα⟩ := ih _ hdeg' hj0 hS' hev'
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at hφα
      rcases mul_eq_zero.mp hφα with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have hzero : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra hne
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast hne
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [hzero α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at hev
      · simpa using hev
      · intro b hb hb0
        exact absurd (hzero b (mem_support_iff.mp hb)) hb0
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end Elim

end

end IsogenyEstimate.M.GenericDerivationRelation

namespace IsogenyEstimate.M.GenericDerivationRelation

open MvPolynomial

noncomputable section

section Chain

variable {Kf : Type*} [Field Kf] [CharZero Kf]

theorem chainD (d : Derivation ℚ Kf Kf) (yy : Fin 5 → Kf)
    (hd : ∀ k, d (yy k) = d (yy 0) * aeval yy (D ℚ (X k))) (B : FiveVariablePolynomialRing ℚ) :
    d (aeval yy B) = d (yy 0) * aeval yy (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem aevalD0 (yy : Fin 5 → Kf) : aeval yy (D ℚ (X 0)) = 1 := by
  simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem aevalD1 (yy : Fin 5 → Kf) : aeval yy (D ℚ (X 1)) = -(2 * yy 1 ^ 2 * (2 * yy 0 - 1)) := by
  simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem aeval_derivation_rat_eq_int (yy : Fin 5 → Kf) (k : Fin 5) : aeval yy (D ℚ (X k)) = aeval yy (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, pderiv_X]

theorem of_r0 (d : Derivation ℚ Kf Kf) (yy : Fin 5 → Kf) (h : aeval yy (r0 ℤ) = 0) :
    d (yy 1) = d (yy 0) * (-(2 * yy 1 ^ 2 * (2 * yy 0 - 1))) := by
  have h1 : 2 * yy 0 * (yy 0 - 1) * yy 1 - 1 = 0 := by simpa [r0, VariableL, VariableA] using h
  have d2 : d (2 : Kf) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination yy 1 * h2 - d (yy 1) * h1

theorem derivation_coord_eq_of_defect_zero (d : Derivation ℚ Kf Kf) (yy : Fin 5 → Kf) (hr : aeval yy (r0 ℤ) = 0)
    (hn : IsDerivationDefectVector d yy 0) : ∀ k, d (yy k) = d (yy 0) * aeval yy (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [aevalD0]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [of_r0 d yy hr, aevalD1]
  · have := hn 0
    rw [aeval_derivation_rat_eq_int]
    simpa [indexPQR] using this
  · have := hn 1
    rw [aeval_derivation_rat_eq_int]
    simpa [indexPQR] using this
  · have := hn 2
    rw [aeval_derivation_rat_eq_int]
    simpa [indexPQR] using this

theorem iter_zero (d : Derivation ℚ Kf Kf) (yy : Fin 5 → Kf)
    (hd : ∀ k, d (yy k) = d (yy 0) * aeval yy (D ℚ (X k))) (hd0 : d (yy 0) ≠ 0) (B : FiveVariablePolynomialRing ℚ)
    (hB : aeval yy B = 0) : ∀ j, aeval yy ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := chainD d yy hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hd0

theorem derivation_aeval_two_eq_zero (d : Derivation ℚ Kf Kf) (u : Fin 2 → Kf) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf)
    (hx : ∀ i, aeval ξ (lam i) = IsogenyEstimate.E.xOf y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : FiveVariablePolynomialRing ℚ)
    (hB : aeval (IsogenyEstimate.E.yAt lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (IsogenyEstimate.E.yAt lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = IsogenyEstimate.E.yAt lam η := by
      funext k
      simp only [L, IsogenyEstimate.E.yAt, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, IsogenyEstimate.E.xOf, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end IsogenyEstimate.M.GenericDerivationRelation

namespace IsogenyEstimate.M.GenericDerivationRelation

open MvPolynomial IsogenyEstimate.E IsogenyEstimate.G

noncomputable section

section Rel

theorem lead_map {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : Lead j p) :
    Lead j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have hdeg : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨hv, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact hv
  · rw [hdeg, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [hdeg]; exact hpos

theorem totalDegree_map_le' (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def auxVariableExponent (z' kk : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kk + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def lambdaYExponent {z' kk : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (kk + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem auxVariableExponent_apply_emb (z' kk : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kk + 1)) (k : Fin z') :
    auxVariableExponent z' kk hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold auxVariableExponent
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem auxVariableExponent_apply_out (z' kk : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kk + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : auxVariableExponent z' kk hz ι m = 0 := by
  unfold auxVariableExponent
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem auxVariableExponent_deg (z' kk : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kk + 1)) :
    ((auxVariableExponent z' kk hz ι).sum fun _ e => e) ≤ z' * kk := by
  unfold auxVariableExponent
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', kk :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * kk := by simp

theorem lambdaYExponent_inj {z' kk : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (kk + 1))
    (h1 : auxVariableExponent z' kk hz ι = auxVariableExponent z' kk hz ι') (h2 : lambdaYExponent ι = lambdaYExponent ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [lambdaYExponent] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [auxVariableExponent_apply_emb] at this
    exact Fin.ext this

theorem ineq_count (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * kRel δ + 0 * 1 + 1) ^ (z' + 1) < (kRel δ + 1) ^ (2 + z') := by
  set kk := kRel δ with hkk
  have hk : kk = 11 ^ 10 * δ ^ 10 := by rw [hkk]; unfold kRel rho; rfl
  have h1 : (z' + 2) * kk + 0 * 1 + 1 ≤ (z' + 2) * (kk + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * kk + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (kk + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (kk + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (kk + 1) ^ (z' + 1) := by gcongr
    _ = kk * (kk + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (kk + 1) * (kk + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (kk + 1) ^ (2 + z') := by ring

variable {Kf : Type*} [Field Kf] [CharZero Kf]

theorem rel_abs (hE4 : E4a) (z' δ : ℕ) (hz : z' ≤ 9) (_hδ : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (htri : Tri (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (hlam : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → Kf) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * kRel δ) ∧
      eval₂ (aeval (![yAt lam η 0, yAt lam η i] : Fin 2 → Kf)).toRingHom η G = 0 := by
  set kk := kRel δ
  set I := Fin 2 ⊕ Fin z' → Fin (kk + 1)
  set L0 : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set Li : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    L0 ^ (ι (Sum.inl 0)).val * Li ^ (ι (Sum.inl 1)).val * monomial (auxVariableExponent z' kk hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (totalDegree_map_le' _) (hlam i').totalDegree_le
  have hΨdeg : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * kk := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := auxVariableExponent_deg z' kk hz ι
    calc (Ψ ι).totalDegree
        ≤ (L0 ^ (ι (Sum.inl 0)).val).totalDegree + (Li ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (auxVariableExponent z' kk hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((auxVariableExponent z' kk hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * kk := by nlinarith
  have hP : (∏ j ∈ upSet (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ upSet (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (upSet (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [upSet] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (totalDegree_map_le' _) (htri j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (kk + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, hv, A, -, hA⟩ := hE4 10 (z' + 1) 1 0 ((z' + 2) * kk) Rel I Ψ
    (fun j hj => by simpa [Rel] using lead_map (htri j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    hΨdeg
    (by rw [hcard]; exact ineq_count z' δ _ hz (by omega) hP)
  have hA0 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at hA0
  have hzero : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [hA0, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [upSet] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let Gabs : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (auxVariableExponent z' kk hz ι) (monomial (lambdaYExponent ι) (v ι))
  have hcoeff : ∀ α, Gabs.coeff α =
      ∑ ι, if auxVariableExponent z' kk hz ι = α then monomial (lambdaYExponent ι) (v ι) else 0 := by
    intro α
    simp only [Gabs, coeff_sum, coeff_monomial]
  refine ⟨Gabs, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ι0, hι0⟩ := Function.ne_iff.mp hv
    intro hG
    have h := congrArg (fun G => (G.coeff (auxVariableExponent z' kk hz ι0)).coeff (lambdaYExponent ι0)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single ι0] at h
    · simp at h; exact hι0 h
    · intro b _ hb
      by_cases h1 : auxVariableExponent z' kk hz b = auxVariableExponent z' kk hz ι0
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (lambdaYExponent_inj hz b ι0 h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : auxVariableExponent z' kk hz ι = α
    · rw [← h1]; exact auxVariableExponent_apply_out z' kk hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : auxVariableExponent z' kk hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [lambdaYExponent]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at hzero
    rw [← hzero]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![yAt lam η 0, yAt lam η i] : Fin 2 → Kf) (monomial (lambdaYExponent ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [lambdaYExponent]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, L0, Li, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, yAt, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end IsogenyEstimate.M.GenericDerivationRelation

namespace IsogenyEstimate.M.GenericDerivationRelation

theorem kRel_le (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * IsogenyEstimate.E.kRel δ ≤ δ ^ 14 := by
  unfold IsogenyEstimate.E.kRel IsogenyEstimate.E.rho
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end IsogenyEstimate.M.GenericDerivationRelation

namespace IsogenyEstimate.M

open MvPolynomial IsogenyEstimate.E IsogenyEstimate.G

theorem M4_of_E4a (hE4 : IsogenyEstimate.E.E4a) : IsogenyEstimate.M.M4 := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst Kf _ _ η d hgen hr0 hdual w hw hdw hN
  obtain ⟨hz10, hlin, hx, htri, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set yy := yAt lam η with hyy
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (yy k) = d j (yy 0) * aeval yy (D ℚ (X k)) :=
    fun j hj => GenericDerivationRelation.derivation_coord_eq_of_defect_zero (d j) yy hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨Gabs, hG0, hS, hdegc, hev⟩ := GenericDerivationRelation.rel_abs hE4 z' δ (by omega) hδ m htri lam
    (fun i => (hlin.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ Kf Kf := fun j => d j - (d j (yy 0) / d w (yy 0)) • d w
  have hδ'y : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (yy k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ hdw, sub_self]
  obtain ⟨α, hα, hφα⟩ := GenericDerivationRelation.elim_aux (aeval (![yy 0, yy i] : Fin 2 → Kf)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact GenericDerivationRelation.derivation_aeval_two_eq_zero (δ' j) ![yy 0, yy i]
        (fun b => by fin_cases b <;> simp [hδ'y j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have hm'' : m'.val < z' := by simpa [S] using hm'
      have hne : m' ≠ w := fun h => by rw [h] at hm''; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [hdual j (by omega) m' (by omega), hdual w hwz m' (by omega), if_neg hne, mul_zero, sub_zero])
    (Gabs.totalDegree + 1) Gabs (Nat.lt_succ_self _) hG0
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) hev
  refine ⟨Gabs.coeff α, hα, le_trans (hdegc α) (GenericDerivationRelation.kRel_le δ hδ), fun j => ?_⟩
  apply GenericDerivationRelation.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply GenericDerivationRelation.iter_zero (d w) yy (hd w hwz) hdw
  have hc : aeval yy (aeval (![X 0, X i] : Fin 2 → FiveVariablePolynomialRing ℚ) (Gabs.coeff α)) =
      aeval (![yy 0, yy i] : Fin 2 → Kf) (Gabs.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval yy ((![X 0, X i] : Fin 2 → FiveVariablePolynomialRing ℚ) b)) = ![yy 0, yy i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact hφα

end IsogenyEstimate.M
