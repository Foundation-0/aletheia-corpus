import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WittEmbedding
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ProjectorWeight
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.CoprimeForms

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem isWeightedHomogeneous_rename {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra hne
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact hne (by rw [← hu, weight_mapDomain]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem levelZero_index_injective : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem isWeightedHomogeneous_levelZero {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (w3 a j : ℤ)) e) :
    (lv0 K h).IsWeightedHomogeneous (fun v => (w6 a p v : ℤ)) e :=
  isWeightedHomogeneous_rename (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [w6])

theorem pderiv_levelZero_zero (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (lv0 K h) = lv0 K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename levelZero_index_injective i h

theorem pderiv_levelZero_one (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (lv0 K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (lv0 K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [lv0]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [lv0, MvPolynomial.pderiv_X]

theorem pderiv_pow_char (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : B3 K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem nablaY_lv0 (p : ℕ) (h : MvPolynomial (Fin 3) K) : nablaY p K (lv0 K h) = lv0 K (MvPolynomial.pderiv 1 h) := by
  rw [nablaY_apply, pderiv_levelZero_zero, pderiv_levelZero_one, mul_zero, sub_zero]

theorem nablaY_second (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (hdC : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    nablaY p K (∑ j, lv0 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + lv0 K C0) =
      -(lv0 K f ^ (p - 1) * nablaY p K (lv0 K f)) := by
  rw [nablaY_lv0, nablaY_apply]
  simp only [map_add, Derivation.leibniz, pderiv_levelZero_zero, pderiv_levelZero_one, hdC, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, pderiv_pow_char]
  simp [lv0]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem derivative_coeff_isHomogeneous {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : BinaryFormRing K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem eval_homogeneous_fin_two {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (weight_one_eq_add_fin_two d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem eval₂_dehom {H : (BinaryFormRing K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [eval_homogeneous_fin_two hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem evalRingHom_comp_dehom (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem eval_dehomogeniseForm (Δ : BinaryFormRing K) (t0 : K) : (dehomogeniseForm Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (evalRingHom_comp_dehom t0) Δ

theorem evalBivariate_dehomogenise (H : (BinaryFormRing K)[X]) (t0 s0 : K) :
    at2 (dehomogenise₂ H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [at2, dehomogenise₂, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    evalRingHom_comp_dehom, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem eval_levelZero_ternary (ξ : Fin 3 × Fin 2 → K) (H : (BinaryFormRing K)[X]) :
    MvPolynomial.eval ξ (lv0 K (toRel3 H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [lv0, MvPolynomial.eval_rename, toRel3, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem pderiv_rename_zero_two (c : BinaryFormRing K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem pderiv_toRel3 (H : (BinaryFormRing K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (toRel3 H) = toRel3 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [toRel3, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [toRel3, toRel3, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_rename_zero_two, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem level_zero : LevelZero := by
  intro p _ K _ _ a N Gw C0 b ξ hLift hhom hAff hΔh
  obtain ⟨α, β, lam, hD⟩ := hLift.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hnat := map_toRel3 (wittReduction (p := p) (K := K)) Gw
  have hf : (MvPolynomial.map wittReduction (toRel3 Gw)).IsWeightedHomogeneous (fun j => (w3 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (isWeightedHomogeneous_intCast_iff _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have hwGoneEq : wG p K Gw 1 = ∑ j, lv0 K (MvPolynomial.pderiv j (MvPolynomial.map wittReduction (toRel3 Gw)) ^ p) *
      MvPolynomial.X (j, 1) + lv0 K C0 := hLift.w1
  have h1 : (w3 a 1 : ℤ) = a := by simp [w3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hnat, hwGoneEq]
    exact nablaY_second p _ C0 hLift.dC
  · rw [← hnat, nablaY_lv0, ← isWeightedHomogeneous_intCast_iff]
    have h := isWeightedHomogeneous_levelZero (p := p) (isWeightedHomogeneous_pderiv hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← hnat, ← isWeightedHomogeneous_intCast_iff]
    exact isWeightedHomogeneous_levelZero hf
  · rw [hwGoneEq, ← isWeightedHomogeneous_intCast_iff]
    refine MvPolynomial.IsWeightedHomogeneous.add (isWeightedHomogeneous_finsetSum _ _ fun j _ => ?_) ?_
    · have h := (isWeightedHomogeneous_levelZero (p := p) ((isWeightedHomogeneous_pderiv hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (w6 a p v : ℤ)) (j, 1))
      convert h using 1
      simp [w6]
      ring
    · exact isWeightedHomogeneous_levelZero ((isWeightedHomogeneous_intCast_iff _ _ _).2 hLift.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have hcG : ∀ i, (Gw.map (MvPolynomial.map wittReduction)).coeff i ≠ 0 →
        ((Gw.map (MvPolynomial.map wittReduction)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have hiN : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a hiN⟩
      rw [← Nat.mul_sub]
      exact hG.hom i hiN
    have hcD : ∀ i, (derivative (Gw.map (MvPolynomial.map wittReduction))).coeff i ≠ 0 →
        ((derivative (Gw.map (MvPolynomial.map wittReduction))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivative_coeff_isHomogeneous hG i, not_lt.1 fun h => hi (derivative_coeff_eq_zero hG i h)⟩
    have hat : at2 (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_levelZero_ternary, hy, eval₂_dehom hcG hx] at h0
      rw [evalBivariate_dehomogenise]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_dehomogeniseForm]
      rw [eval_homogeneous_fin_two hΔh hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [nablaY_lv0, pderiv_toRel3, eval_levelZero_ternary, hy, eval₂_dehom hcD hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← evalBivariate_dehomogenise, dehomogenise₂, ← Polynomial.derivative_map, ← dehomogenise₂]
    obtain ⟨q, hq⟩ := hAff.hb
    have hE := congrArg (fun u : K[X][X] => at2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [at2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end AbcNumberFields.D
