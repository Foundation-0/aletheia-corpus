import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

noncomputable section

namespace ProjectionSurjectivity

theorem int_mul_of_dvd (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem int_scale (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => int_mul_of_dvd (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem psi_zero (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : Phi θ z w = 0) :
    Psi θ z w = 0 := by
  unfold Phi at h
  have hz : DeltaC z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : DeltaC w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem scal_of (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem rel_of (h5a : I5a) (h5b : I5b) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (hbr : ∀ p r, θ (br p r) = br (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • sq a c) (h2 : θ ![0, 0, 1] = mu • sq a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, Phi θ z w = 0 → MobiusRel g w z := by
  have hW1 := (h5a θ lam mu a c a' c' hbr hl hm h1 h2).1
  have hW0 : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at hW1
    norm_num at hW1
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' hW0
  obtain ⟨D, g, hD, hg⟩ := int_scale !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have hPsi := psi_zero θ z w hz
  rw [h5b θ lam mu a c a' c' hbr hl hm h1 h2 z w] at hPsi
  have hlC : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hin := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 hPsi).resolve_left hlC)
  have hLC : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff hLC).1 (sub_eq_zero.1 hin)
  have hgc : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have hdet : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hW0))))
    rw [← hdet] at hpos
    exact_mod_cast hpos
  · rw [hgc, hgc, hgc, hgc]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem vec_first_eq_smul (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem vec_third_eq_smul (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end ProjectionSurjectivity

open ProjectionSurjectivity

theorem projectionSurjective_of_I3 (h3b : I3b) (h3c : I3c) (h3d : I3d) {n : ℕ} (X : Setup n) : ProjectionSurjective X := by
  intro i hi p
  obtain ⟨⟨γ1, P1, ho1, hg1, e1, he1, hx1⟩, ⟨γ2, P2, ho2, hg2, e2, he2, hx2⟩⟩ := h3d n X i hi
  have m1 := h3c n X γ1 P1 ho1 hg1
  have m2 := h3c n X γ2 P2 ho2 hg2
  obtain ⟨-, hadd, hsmul, hbr⟩ := h3b n X.α0 X.S0
  refine ⟨(p 0 / e1) • xiArc γ1 P1 X.S0 + ((p 1 / (2 * e1 * e2)) •
      brT (xiArc γ1 P1 X.S0) (xiArc γ2 P2 X.S0) + (p 2 / e2) • xiArc γ2 P2 X.S0),
    hadd _ (hsmul _ _ m1) _ (hadd _ (hsmul _ _ (hbr _ m1 _ m2)) _ (hsmul _ _ m2)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, brT, hx1, hx2]
  have h1 := he1.ne'
  have h2 := he2.ne'
  ext j; fin_cases j <;> simp [br] <;> field_simp

theorem projectionSurjective_of_lieSubalgebra (h3b : I3b) (h3c : I3c) (h3d : I3d) : I3e :=
  fun _ X => projectionSurjective_of_I3 h3b h3c h3d X

theorem axSchanuel_of_parts (h3b : I3b) (h3c : I3c) (h3d : I3d) (h4b : I4b) (h4c : I4c) (h5a : I5a)
    (h5b : I5b) (h6 : I6) : AxSchanuelForPieces := by
  intro n C α0 S0 hov hne hsub
  let X : Setup n := ⟨C, α0, S0, hov, hne, hsub⟩
  have hPS : ProjectionSurjective X := projectionSurjective_of_I3 h3b h3c h3d X
  by_cases hall : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ gLie X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (h4b n X hPS hall)
  right
  push Not at hall
  obtain ⟨i, hi, k, hk, hik, hz⟩ := hall
  obtain ⟨θ, hθbr, hθ⟩ := h4c n X hPS i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨γ1, P1, ho1, hg1, e1, he1, hx1⟩, ⟨γ2, P2, ho2, hg2, e2, he2, hx2⟩⟩ := h3d n X i hi
  have t1 : ((P1.e k : ℕ) : ℚ) • sq (γ1 k 0 0 : ℚ) (γ1 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (h3c n X γ1 P1 ho1 hg1)
    rw [hx1, vec_first_eq_smul] at this
    exact this
  have t2 : ((P2.e k : ℕ) : ℚ) • sq (γ2 k 0 0 : ℚ) (γ2 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (h3c n X γ2 P2 ho2 hg2)
    rw [hx2, vec_third_eq_smul] at this
    exact this
  obtain ⟨hl, h1⟩ := scal_of θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := scal_of θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 he2 _ t2
  obtain ⟨g, hg⟩ := rel_of h5a h5b θ _ _ _ _ _ _ hθbr hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (h6 n X i hi k hk hik θ hθbr hθ u hu)⟩

theorem independence_of_parts (h3b : I3b) (h3c : I3c) (h3d : I3d) (h4b : I4b) (h4c : I4c) (h5a : I5a)
    (h5b : I5b) (h6 : I6) : I7 :=
  axSchanuel_of_parts h3b h3c h3d h4b h4c h5a h5b h6

theorem BlockI_of_parts (h1a : I1a) (h1b : I1b) (h1c : I1c) (h1d : I1d) (h1e : I1e) (h2 : I2)
    (h3a : I3a) (h3b : I3b) (h3c : I3c) (h3d : I3d) (h4a : I4a) (h4b : I4b) (h4c : I4c)
    (h5a : I5a) (h5b : I5b) (h5c : I5c) (h5d : I5d) (h5e : I5e) (h6 : I6) : BlockI :=
  ⟨⟨h1a, h1b, h1c, h1d, h1e⟩, h2, ⟨h3a, h3b, h3c, h3d, projectionSurjective_of_lieSubalgebra h3b h3c h3d⟩, ⟨h4a, h4b, h4c⟩,
    ⟨h5a, h5b, h5c, h5d, h5e⟩, h6, independence_of_parts h3b h3c h3d h4b h4c h5a h5b h6⟩

end

end ZilberPinkModularCurves.I
