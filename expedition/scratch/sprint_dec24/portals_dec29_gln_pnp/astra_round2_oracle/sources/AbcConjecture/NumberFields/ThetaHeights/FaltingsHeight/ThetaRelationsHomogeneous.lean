module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Matrix Complex

variable {g : ℕ}

private lemma mem_thetaRelations_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (Characteristic g M) L) :
    P ∈ thetaRelations L i τ M ↔ ∀ z, eval₂ i (fun c => thetaFunction M τ z c) P = 0 := by
  rw [thetaRelations, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => thetaFunction M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => thetaFunction M τ z c) P) z = eval₂ i (fun c => thetaFunction M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma dotProduct_mulVec_comm_of_isSymm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma thetaFunction_add_mulVec {M : ℕ} (hM : M ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℤ) (z : Fin g → ℂ) (c : Characteristic g M) :
    thetaFunction M τ (z + τ *ᵥ fun k => (M : ℂ) * w k) c =
      exp (-(Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ τ *ᵥ fun k => (M : ℂ) * w k)) -
        2 * Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ z)) * thetaFunction M τ z c := by
  set v : Fin g → ℂ := fun k => (M : ℂ) * w k with hv
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  unfold thetaFunction
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (M • w)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight]
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  set b : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hb
  have hshift : (fun j => (((n + M • w) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + v := by
    funext j
    simp only [hu, hv, Pi.add_apply, Pi.smul_apply]
    push_cast [nsmul_eq_mul]
    ring
  have hz : (fun j => (z + τ *ᵥ v) j + ((c.2 j : ℕ) : ℂ) / M) = (z + b) + τ *ᵥ v := by
    funext j
    simp only [hb, Pi.add_apply]
    ring
  have hz' : (fun j => z j + ((c.2 j : ℕ) : ℂ) / M) = z + b := rfl
  have hvb : v ⬝ᵥ b = ((∑ k, w k * (c.2 k : ℕ) : ℤ) : ℂ) := by
    simp only [hv, hb, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [hshift, hz, hz', ← exp_add]
  have key : -(Real.pi * I * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * (v ⬝ᵥ z) +
      (Real.pi * I * ((u + v) ⬝ᵥ τ *ᵥ (u + v)) + 2 * Real.pi * I * ((u + v) ⬝ᵥ (z + b))) =
      Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + b + τ *ᵥ v)) +
        ((∑ k, w k * (c.2 k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [add_dotProduct, dotProduct_add, mulVec_add]
    rw [dotProduct_mulVec_comm_of_isSymm hτ u v, hvb]
    ring
  rw [key, exp_add (_ + _), exp_int_mul_two_pi_mul_I, mul_one, exp_add]

private lemma eval₂_smul_homogeneousComponent {σ L : Type} [Field L] (i : L →+* ℂ)
    (P : MvPolynomial σ L) (d : ℕ) (t : ℂ) (x : σ → ℂ) :
    eval₂ i (t • x) (homogeneousComponent d P) =
      t ^ d * eval₂ i x (homogeneousComponent d P) := by
  rw [homogeneousComponent_apply, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨-, hdeg⟩ := Finset.mem_filter.mp hs
  rw [← hdeg]
  simp only [eval₂_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

theorem thetaRelationsHomogeneous_holds : ThetaRelationsHomogeneous := by
  intro g M hg L _ i τ hτ P hP d
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have : IsEmpty (Characteristic g 0) := ⟨fun c => (c.1 ⟨0, hg⟩).elim0⟩
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule 0 P).mpr
      (isHomogeneous_of_isEmpty (f := P)))]
    split_ifs
    · exact hP
    · exact zero_mem _
  rw [mem_thetaRelations_iff] at hP ⊢
  intro z
  set x : Characteristic g M → ℂ := fun c => thetaFunction M τ z c with hx
  let E : (Fin g → ℤ) → ℂ := fun w =>
    exp (-(Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ τ *ᵥ fun k => (M : ℂ) * w k)) -
      2 * Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ z))
  let Q : Polynomial ℂ := ∑ e ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval₂ i x (homogeneousComponent e P)) * Polynomial.X ^ e
  have hQ : ∀ w, Q.eval (E w) = 0 := by
    intro w
    have hEx : E w • x = fun c => thetaFunction M τ (z + τ *ᵥ fun k => (M : ℂ) * w k) c := by
      funext c
      rw [thetaFunction_add_mulVec hM.ne' hτ.1 w z c]
      rfl
    have hsum := congrArg (eval₂ i (E w • x)) (sum_homogeneousComponent P)
    rw [eval₂_sum, hEx, hP] at hsum
    rw [← hsum]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hEx, eval₂_smul_homogeneousComponent]
    ring
  have hQ0 : Q = 0 := by
    let j0 : Fin g := ⟨0, hg⟩
    have hpos : 0 < (τ j0 j0).im := by
      have := hτ.2.diag_pos (i := j0)
      simpa using this
    let A : ℝ := Real.pi * M ^ 2 * (τ j0 j0).im
    let b0 : ℝ := 2 * Real.pi * M * (z j0).im
    have hA : 0 < A :=
      mul_pos (mul_pos Real.pi_pos (pow_pos (Nat.cast_pos.mpr hM) 2)) hpos
    have hnorm : ∀ j : ℕ, ‖E (Pi.single j0 (j : ℤ))‖ = Real.exp (A * j ^ 2 + b0 * j) := by
      intro j
      have hv : (fun k => (M : ℂ) * (((Pi.single j0 (j : ℤ) : Fin g → ℤ) k : ℤ) : ℂ)) =
          Pi.single j0 ((M : ℂ) * j) := by
        funext k
        by_cases hk : k = j0
        · subst hk
          simp
        · simp [Pi.single_eq_of_ne hk]
      simp only [E, hv]
      rw [norm_exp]
      congr 1
      simp [single_dotProduct, mulVec_single, A, b0, mul_re, mul_im]
      ring
    have hrange : (Set.range fun j : ℕ => E (Pi.single j0 (j : ℤ))).Infinite := by
      intro hfin
      obtain ⟨B, hB⟩ := (hfin.image (fun y : ℂ => ‖y‖)).bddAbove
      obtain ⟨j, hj⟩ := exists_nat_gt ((|b0| + |B|) / A + 1)
      have h1 : ‖E (Pi.single j0 (j : ℤ))‖ ≤ B := hB ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [hnorm] at h1
      have h2 := Real.add_one_le_exp (A * j ^ 2 + b0 * j)
      have h0 : (0 : ℝ) ≤ (|b0| + |B|) / A := by positivity
      have h3 : |b0| + |B| + A < A * j := by
        rw [div_add_one hA.ne', div_lt_iff₀ hA] at hj
        linarith
      have hj1 : (1 : ℝ) ≤ j := by linarith
      have h4 : -|b0| * j ≤ b0 * j := mul_le_mul_of_nonneg_right (neg_abs_le b0) (by linarith)
      have h5 : 0 ≤ ((j : ℝ) - 1) * (A * j - |b0|) :=
        mul_nonneg (by linarith) (by linarith [abs_nonneg B])
      nlinarith [le_abs_self B, abs_nonneg B]
    refine Polynomial.eq_zero_of_infinite_isRoot Q (hrange.mono ?_)
    rintro _ ⟨j, rfl⟩
    exact hQ _
  rcases lt_or_ge P.totalDegree d with hd | hd
  · rw [homogeneousComponent_eq_zero (h := hd), eval₂_zero]
  · have hc := congrArg (fun q : Polynomial ℂ => q.coeff d) hQ0
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hc
    have hlt : d < P.totalDegree + 1 := Nat.lt_succ_of_le hd
    simpa only [hlt, ↓reduceIte] using hc

end AbcNumberFields.ThetaHeights
