/- Reading edition
Uses a symplectic basis hypothesis with bounded denominators together with cyclic
companion matrices to build bounded symplectic coordinates in which odd power parts remain
infinitesimally symplectic.
-/

import P.PureShimura.I.IdempotentBlockCoordinateBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SymplecticModel
open Matrix Finset Polynomial

def BoundedSymplecticBasisExists (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → Db B ψ → Db B ψ⁻¹ → Db B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ Db ((B + 2) ^ c) σ ∧ Db ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem ratReal_symplecticJ : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem cast_mul_eq_one {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem cancel_left_of_leftInverse {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem IsIntertwining.restrict_skew {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : IsIntertwining G A (-A)) (e : A * K = K * C) : IsIntertwining (Kᵀ * G * K) C (-C) := by
  rw [IsIntertwining, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem joinedRays [NeZero (degree4 a)] {C : Matrix (Fin (degree4 a)) (Fin (degree4 a)) ℚ} (hBase44 : BoundedSymplecticBasisExists m c) (ir : Irreducible (minpoly ℚ a)) (hDominatedA : Db 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (haStep : IsIntertwining ψ a (-a)) (g2 : degree4 a = 2 * g) (hIntertwine5 : ∀ v, a * krylovMatrix a v = krylovMatrix a v * C) (hLayout : HasCyclicBasis (R C))
    (t : -(R C * R C).trace ≤ T) (dPsi : Db T ψ) (hTransformInput : Db T ψ⁻¹) (l1 : degree4 a * 4 ≤ T) (hSmallLeT : (degree4 a).factorial ≤ T) (ja : j * R a = R a * j) (h : isChartPlace Q)
    (x : IsAdStable ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ degree4 a) : ∃ (K : Matrix (Fin m) (Fin (degree4 a)) ℚ) (Y : Matrix (Fin (degree4 a)) (Fin m) ℚ)
      (t : Matrix (Fin (degree4 a)) (Fin (degree4 a)) ℝ), BoundedSplitting (((T + 2) ^ (c + (degree4 a + 2))) ^ (6 * degree4 a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (degree4 a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [eq_zero_of_mulVec_eq_zero5 z, rank_zero])
  obtain ⟨-, -, r, -⟩ := exists_leftInverse_of_invariant_vector ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, hTransform18, -, hRelation33⟩ := hBase44 ψ π g T k u dPsi hTransformInput x.d x.i x.s (by omega)
  obtain ⟨U, u1, hUSpec, -⟩ := x.upper_companion s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, hwSpec, hwProp⟩ := (h.pull (cast_mul_eq_one s1)).exists_short_integer_vector (by
    rw [hUSpec, hTransform18, ratReal_symplecticJ, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, hYSpec, -, y2⟩ := exists_leftInverse_of_invariant_vector ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => hwSpec (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have hDominated2 : Db ((T + 2) ^ c) (krylovMatrix a (σ' *ᵥ fun i => w i)) := heightDominated_iff.2 ((heightDominated_iff.1 hRelation33).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [krylovMatrix, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (denomBounded_one_iff_integral.1 (hDominatedA.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have hMulVec : R (krylovMatrix a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, krylovMatrix, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have hIntertwine5 := hIntertwine5 (σ' *ᵥ fun i => w i)
  generalize krylovMatrix a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, hsProp, hsSpec⟩ := x.upper_companion hYSpec (y2 l)
  have hConj : R a * R K = R K * R C := by simpa using congrArg R hIntertwine5
  have cm : Commute s (R C) := cancel_left_of_leftInverse (cast_mul_eq_one hYSpec) (by
    rw [← Matrix.mul_assoc, ← hsProp, Matrix.mul_assoc, ← hConj, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, hsProp, ← Matrix.mul_assoc, hConj, Matrix.mul_assoc])
  have p := h.pull (cast_mul_eq_one hYSpec)
  have b : IsIntertwining ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, IsIntertwining, ← mul_assoc, (haStep.restrict_skew hIntertwine5).R, ratReal_neg, mul_assoc, mul_assoc, cm.neg_right.eq]
  have hFourLeT : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have hTLe23 : T ≤ (T + 2) ^ (c + (degree4 a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, blockCoordinate_of_bounded_section ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s hYSpec (y2 l) (dPsi.mono hTLe23) (hDominated2.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (hSmallLeT.trans hTLe23), hIntertwine5, cm, hsProp, hsSpec⟩
  have := hLayout.partitionEntropy p b (by linarith) t (isChartPlace.first_joint_of_inputs (hLayout.exists_nonzero_control_one_of_inv_ht p b cm t1).1 t1).neg2 zero_le_one (E := T) (by
    rw [partitionEntropy (_ * R K), pull, hMulVec, ← pull]
    exact hwProp.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ degree4 a * T) ≤ ((T + 2) ^ (c + (degree4 a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ degree4 a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (degree4 a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem ratReal_oddPow {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (CoordPolynomial C k) = CoordPolynomial (R C) k := by unfold CoordPolynomial; split_ifs <;> simp
theorem denomBounded_oddPow {C : Matrix (Fin d) (Fin d) ℚ} (h : Db 1 C) (k : ℕ) : Db 1 (CoordPolynomial C k) := by
  unfold CoordPolynomial
  split_ifs
  exacts [h.pow k, denomBounded_one_iff_integral.2 fun _ _ => zero_mem _]
theorem transportModel [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (hBase44 : BoundedSymplecticBasisExists d c) (g2 : d = 2 * g) (hDomC : Db 1 C)
    (hLayout : HasCyclicBasis (R C)) (h : isChartPlace G) (b : IsIntertwining G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (hSmallLeT : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), BoundedSplitting (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ isChartPlace (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, IsIntertwining (J (Fin g) ℚ) (σ * CoordPolynomial C k * σ') (-(σ * CoordPolynomial C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, hTraceBounds, hTopGram⟩ := hLayout.exists_integer_posDef_combination h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := hLayout.traceGramMatrix h b
  have r1 : R (traceGramMatrix C) = traceGramMatrix (R C) := Matrix.ext fun k l => (trace_ratReal (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [traceGramMatrix])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k) = ∑ k : Fin d, (z k : ℝ) • CoordPolynomial (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (ratReal_smul _).trans (by simp [ratReal_oddPow]))
  have h' : (traceGramMatrix C)ᵀ = traceGramMatrix C := ratReal_injective (by simpa [r1] using h.1)
  have b' : IsIntertwining (traceGramMatrix C) C (-C) := ratReal_injective (by simpa [r1, IsIntertwining] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k) := Commute.sum_right _ _ _ fun k _ => (commute_oddPow (Commute.refl C) k).smul_right _
  have k : (traceGramMatrix C * ∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k)ᵀ = -(traceGramMatrix C * ∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k) := by
    rw [transpose_mul, h', IsIntertwining.sum2 fun k : Fin d => (oddPow_isAdjointPair_neg b' k).smul (z k : ℚ)]; simp
  have s : IsIntertwining (traceGramMatrix C * ∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k) C (-C) := by rw [IsIntertwining, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have hDominated : Db 1 (traceGramMatrix C * ∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k) := Db.mul (T := 1) (T' := 1)
    (denomBounded_one_iff_integral.2 fun k l => sum_mem (t := univ) fun i _ => denomBounded_one_iff_integral.1 ((hDomC.neg2.pow k).mul (hDomC.pow l)) i i) (denomBounded_one_iff_integral.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (denomBounded_one_iff_integral.1 (denomBounded_oddPow hDomC k) i j))
  rw [← r1, ← r2, ← cast_mul4] at hTraceBounds hTopGram
  generalize traceGramMatrix C * ∑ k : Fin d, (z k : ℚ) • CoordPolynomial C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (posDef_iff_isPositiveForm.2 hTraceBounds).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have hTLe23 : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have hEntryBound : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from hTopGram i j)
  have i := ((hDominated.mono (by omega)).inv2 (mul_nonsing_inv Ω u0.isUnit) hEntryBound (by simpa using hSmallLeT.trans hTLe23)).1
  rw [Fintype.card_fin] at i
  have hLeSelfPow := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have hLeSelfPow2 := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, hTransform18, hRelation33, -⟩ := hBase44 Ω 1 g B k u0 (hDominated.mono (by omega)) i (one_dominated.mono (by omega)) (mul_one 1) IsIntertwining.one2 (by simpa using g2)
  refine ⟨σ, σ', blockCoordinate_of_bounded_section ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg IsIntertwining.one2 s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ denomBounded_one_intCast (J (Fin g) ℤ) : Db 1 (J (Fin g) ℚ)).neg2.mono (by omega))
    (hRelation33.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => hTransform18 ▸ (oddPow_isAdjointPair_neg s k).restrict_skew (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← hTransform18, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (hEntryBound i j).trans (Nat.cast_le.2 (by omega))
  · convert hTraceBounds.pull (cast_mul_eq_one s1) using 1
    simp only [← ratReal_symplecticJ, ← hTransform18, cast_mul4, ratReal_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), cast_mul_eq_one s2, Matrix.one_mul]
end PureShimura2.ModularFunctionBounds.SymplecticModel
