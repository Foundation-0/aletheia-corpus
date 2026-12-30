import AbcConjecture.NumberFields.CurveHeightBound.WittAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open MvPolynomial

section Carry
variable (p : ℕ) [hp : Fact p.Prime]

def wittAddCarry : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0) (WittVector.wittAdd p 1)

theorem natCast_prime_ne_zero (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

theorem p_mul_wittAdd_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem p_mul_wittAddCarry :
    (p : MvPolynomial (Fin 2) ℤ) * wittAddCarry p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (p_mul_wittAdd_one p)
  simpa [wittAddCarry] using h

theorem wittAdd_one_eq :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (wittAddCarry p) := by
  apply mul_left_cancel₀ (natCast_prime_ne_zero p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (p_mul_wittAddCarry p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [p_mul_wittAdd_one]
  linear_combination -h1

theorem p_mul_wittMul_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem wittMul_one_eq :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (natCast_prime_ne_zero p _) (p_mul_wittMul_one p)

theorem coeff_one_add {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (wittAddCarry p) := by
  rw [WittVector.add_coeff, wittAdd_one_eq]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) = ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem coeff_one_mul {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, wittMul_one_eq]
  simp [WittVector.peval, Function.uncurry]

end Carry

section Chain

theorem pderiv_eval₂Hom_two {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on
  next n =>
    have h : eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) := by
      rw [coe_eval₂Hom, eval₂_C, eq_intCast, map_intCast]
    rw [h, pderiv_C]
    simp
  next f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  next f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X, Pi.single_apply] <;> ring

theorem ringHom_eval₂Hom_two {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on
  next n => simp [coe_eval₂Hom, eval₂_C]
  next f g hf hg => simp only [map_add, hf, hg]
  next f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp [coe_eval₂Hom, eval₂_X]

theorem isWeightedHomogeneous_eval₂Hom_two {σ R : Type} [CommRing R] {w : σ → ℕ} {c : MvPolynomial (Fin 2) ℤ}
    {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have hdeg : d 0 + d 1 = n := by
    have := hc (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hC : (Int.castRingHom (MvPolynomial σ R) (c.coeff d)).IsWeightedHomogeneous w 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isWeightedHomogeneous_C w _
  have key := hC.mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  have hw : 0 + (d 0 • e + d 1 • e) = n * e := by
    rw [← hdeg]
    simp only [smul_eq_mul, zero_add]
    ring
  rw [hw] at key
  exact key

end Chain

section CarryProperties
variable (p : ℕ) [hp : Fact p.Prime]

theorem wittAddCarry_isHomogeneous : (wittAddCarry p).IsHomogeneous p := by
  have hR : ((X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) p)
    have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
      simpa using ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).add (isHomogeneous_X (R := ℤ) (1 : Fin 2))).pow p
    rw [← mem_homogeneousSubmodule] at h1 h2 ⊢
    exact Submodule.sub_mem _ h1 h2
  intro d hd
  apply hR
  rw [← p_mul_wittAddCarry, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

theorem pderiv_zero_wittAddCarry :
    pderiv 0 (wittAddCarry p) = (X 0 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (natCast_prime_ne_zero p _)
  have h := congrArg (pderiv (0 : Fin 2)) (p_mul_wittAddCarry p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

theorem pderiv_one_wittAddCarry :
    pderiv 1 (wittAddCarry p) = (X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (natCast_prime_ne_zero p _)
  have h := congrArg (pderiv (1 : Fin 2)) (p_mul_wittAddCarry p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

end CarryProperties

section Shape
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {a : ℕ}

theorem levelZero_eval_intPolynomial_pair (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    lv0 K (eval₂Hom (Int.castRingHom _) ![g, h] c) = eval₂Hom (Int.castRingHom _) ![lv0 K g, lv0 K h] c :=
  ringHom_eval₂Hom_two (lv0 K).toRingHom c g h

def WittShape (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map wittReduction f).IsWeightedHomogeneous (w3 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w3 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) f).coeff 0 = lv0 K (MvPolynomial.map wittReduction f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) f).coeff 1 =
      ∑ j, lv0 K (MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p) * MvPolynomial.X (j, 1) + lv0 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittReduction f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittReduction f)

theorem wittShape_zero (e : ℕ) : WittShape p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem wittShape_C (c : WittVector p K) : WittShape p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, lv0, rename_C]
    rfl
  · simp [lv0, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem wittShape_X (i : Fin 3) : WittShape p K a (w3 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [u3, lv0]
  · fin_cases i <;> simp [u3, lv0, pderiv_X, Pi.single_apply, Fin.sum_univ_three, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, Pi.single_apply, hp.out.ne_zero]

theorem WittShape.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittShape p K a e g)
    (hh : WittShape p K a e h) : WittShape p K a e (g + h) := by
  obtain ⟨hg0, C1, hC1, hg1, hg2, hg3⟩ := hg
  obtain ⟨hh0, C2, hC2, hh1, hh2, hh3⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add hh0,
    C1 + C2 + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map wittReduction g, MvPolynomial.map wittReduction h]
      (wittAddCarry p), ?_, ?_, ?_, ?_⟩
  · exact (hC1.add hC2).add (isWeightedHomogeneous_eval₂Hom_two (wittAddCarry_isHomogeneous p) hg0 hh0)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hh1, map_add, map_add]
  · rw [eval₂_add, coeff_one_add, hg1, hh1, hg2, hh2, map_add (MvPolynomial.map wittReduction), ← levelZero_eval_intPolynomial_pair]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map wittReduction), map_add, map_add, hg3, hh3, pderiv_eval₂Hom_two,
      pderiv_zero_wittAddCarry, pderiv_one_wittAddCarry]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_pow_char]
    ring

theorem WittShape.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittShape p K a e₁ g)
    (hh : WittShape p K a e₂ h) : WittShape p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hC1, hg1, hg2, hg3⟩ := hg
  obtain ⟨hh0, C2, hC2, hh1, hh2, hh3⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul hh0,
    MvPolynomial.map wittReduction g ^ p * C2 + MvPolynomial.map wittReduction h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have k1 := (hg0.pow p).mul hC2
    have k2 := (hh0.pow p).mul hC1
    have w1 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w2 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w1] at k1
    rw [w2] at k2
    exact k1.add k2
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1, map_mul, map_mul]
  · rw [eval₂_mul, coeff_one_mul, hg1, hh1, hg2, hh2]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map wittReduction)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hh3, mul_zero, add_zero]
    rw [add_pow_char]
    have hpow : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [hpow]
    ring

theorem WittShape.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittShape p K a e g) (n : ℕ) :
    WittShape p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using wittShape_C (p := p) (K := K) (a := a) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem wittShape_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    WittShape p K a (Finsupp.weight (w3 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (w3 a) m = 0 + (m 0 * w3 a 0 + m 1 * w3 a 1 + m 2 * w3 a 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (wittShape_C c).mul ((((wittShape_X 0).pow _).mul ((wittShape_X 1).pow _)).mul ((wittShape_X 2).pow _))

end Shape

theorem witt_carry : WittCarry := by
  intro p _ K _ _ a e f hf
  have key : WittShape p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ (WittShape p K a e) (fun _ _ h1 h2 => h1.add h2) (wittShape_zero e) ?_
    intro m hm
    have hm' := wittShape_monomial (a := a) m (f.coeff m)
    rwa [hf (mem_support_iff.mp hm)] at hm'
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end AbcNumberFields.D
