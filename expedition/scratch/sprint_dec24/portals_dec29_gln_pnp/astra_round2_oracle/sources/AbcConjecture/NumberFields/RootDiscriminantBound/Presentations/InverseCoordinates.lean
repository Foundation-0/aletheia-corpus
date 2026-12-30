import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def vanishing (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma mem_vanishing {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ vanishing R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma jetEq_iff {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    JetEq m p q ↔ p - q ∈ vanishing R r m := by
  simp only [JetEq, mem_vanishing, coeff_sub, sub_eq_zero]

private lemma vanishing_anti {k l : ℕ} (hkl : k ≤ l) : vanishing R r l ≤ vanishing R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ hkl)

private lemma mem_vanishing_zero (p : MvPolynomial (Fin r) R) : p ∈ vanishing R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mul_mem_vanishing {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ vanishing R r k) (hq : q ∈ vanishing R r l) : p * q ∈ vanishing R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma X_mem_vanishing (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ vanishing R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constantCoeff_eq_zero {p : MvPolynomial (Fin r) R} (hp : p ∈ vanishing R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma pow_mem_vanishing {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ vanishing R r k)
    (n : ℕ) : p ^ n ∈ vanishing R r (n * k) := by
  induction n with
  | zero => simpa using mem_vanishing_zero (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_vanishing ih hp

private lemma prod_mem_vanishing {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ vanishing R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_vanishing_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := pow_mem_vanishing (hA j) (d j)
    rw [mul_one] at h
    exact mul_mem_vanishing h ih

private lemma bind₁_mem_vanishing {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ vanishing R r k) : bind₁ A p ∈ vanishing R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (vanishing_anti ?_ (prod_mem_vanishing hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma pow_sub_pow_mem_vanishing {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ vanishing R r 1) (hx : x ∈ vanishing R r 1) (hax : a - x ∈ vanishing R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ vanishing R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (vanishing_anti ?_ (mul_mem_vanishing hax (pow_mem_vanishing ha n)))
      (vanishing_anti ?_ (mul_mem_vanishing hx ih)) <;> omega

private lemma prod_sub_prod_mem_vanishing {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ vanishing R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := pow_sub_pow_mem_vanishing (hA j) (X_mem_vanishing j) (hAX j) (d j)
    have h2 := pow_mem_vanishing (X_mem_vanishing (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (vanishing_anti ?_ (mul_mem_vanishing h1 (prod_mem_vanishing hA s d)))
      (vanishing_anti ?_ (mul_mem_vanishing h2 ih)) <;> omega

private lemma bind₁_sub_self_mem_vanishing {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ vanishing R r k) :
    bind₁ A p - p ∈ vanishing R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (vanishing_anti ?_ (prod_sub_prod_mem_vanishing hA hAX _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bind₁_sub_bind₁_mem {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def defect (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma defect_apply (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    defect A p = p - bind₁ A p := rfl

private lemma defect_pow_mem_vanishing {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ vanishing R r k) (n : ℕ) :
    (defect A ^ n) p ∈ vanishing R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, defect_apply, ← neg_sub, ← add_assoc]
    exact neg_mem (bind₁_sub_self_mem_vanishing hA hAX ih)

private def truncInv (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, defect A ^ n) (X i)

private lemma truncInv_mem_vanishing {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) (m : ℕ)
    (i : Fin r) : truncInv A m i ∈ vanishing R r 1 := by
  rw [truncInv, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    vanishing_anti (by omega) (defect_pow_mem_vanishing hA hAX (X_mem_vanishing i) n)

private lemma bind₁_truncInv {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (truncInv A m i) - X i ∈ vanishing R r m := by
  have key := mul_neg_geom_sum (defect A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - defect A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [truncInv, h, sub_sub_cancel_left]
  simpa using neg_mem (defect_pow_mem_vanishing hA hAX (mem_vanishing_zero (X i)) m)

private lemma bind₁_bind₁_truncInv {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (truncInv A m) y) - y ∈ vanishing R r m := by
  have h := bind₁_sub_bind₁_mem (A := fun i => bind₁ A (truncInv A m i)) (B := X)
    (bind₁_truncInv hA hAX m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma mem_vanishing_of_bind₁ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ vanishing R r m) : x ∈ vanishing R r m := by
  suffices ∀ k ≤ m, x ∈ vanishing R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mem_vanishing_zero x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (vanishing_anti hk hx)
      (bind₁_sub_self_mem_vanishing hA hAX (ih (by omega)))

private lemma bind₁_truncInv_bind₁ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ vanishing R r 1) (hAX : ∀ j, A j - X j ∈ vanishing R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (truncInv A m) (bind₁ A y) - y ∈ vanishing R r m := by
  refine mem_vanishing_of_bind₁ hA hAX ?_
  rw [map_sub]
  exact bind₁_bind₁_truncInv hA hAX m (bind₁ A y)

private def shear (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bind₁_shear_shear {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (shear i₁ a) (bind₁ (shear i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (shear i₁ a) (shear i₁ (-a) i)) = X := by
    funext i
    simp only [shear, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma shear_mem_vanishing (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    shear i₁ a j ∈ vanishing R r 1 :=
  Ideal.sub_mem _ (X_mem_vanishing j) (Ideal.mul_mem_left _ _ (X_mem_vanishing i₁))

private lemma aeval_normalJet (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (normalJet i₁ a h) η = bind₁ (shear i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem inverseCoordinates : InverseCoordinates := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ vanishing R r 2 := fun i => by simpa using jetEq_iff.1 (hh i)
  have hFX : ∀ i, F i - X i ∈ vanishing R r 2 := fun i => by simpa [hF] using h2 i
  have hF1 : ∀ i, F i ∈ vanishing R r 1 := fun i =>
    Ideal.add_mem _ (X_mem_vanishing i) (vanishing_anti (by omega) (h2 i))
  have hΨ := truncInv_mem_vanishing hF1 hFX m
  refine ⟨fun i => bind₁ (truncInv F m) (shear i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constantCoeff_eq_zero (bind₁_mem_vanishing hΨ (shear_mem_vanishing i₁ (-a) i))
  · exact constantCoeff_eq_zero (bind₁_mem_vanishing (shear_mem_vanishing i₁ a) (hF1 i))
  · have e := bind₁_shear_shear (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [jetEq_iff, aeval_normalJet, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact bind₁_truncInv_bind₁ hF1 hFX m η
  · have key := bind₁_mem_vanishing (shear_mem_vanishing i₁ a)
      (bind₁_bind₁_truncInv hF1 hFX m (bind₁ (shear i₁ (-a)) η))
    rw [map_sub, bind₁_shear_shear ha] at key
    rw [jetEq_iff, aeval_normalJet, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end AbcNumberFields.DegreeFree
