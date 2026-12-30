module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.GaloisClosureModel
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Monotonicity

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
open MvPolynomial IntermediateField

section Constants

theorem l1Norm_C {σ : Type} (c : ℤ) : l1Norm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold l1Norm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem small_C {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : Small X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [l1Norm_C]; exact h⟩

theorem natAbs_le_of_small_C {X a : ℕ} {σ : Type} {c : ℤ} (h : Small X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← l1Norm_C (σ := σ)]; exact h.2

end Constants

section EmbedsInSubsystems
variable (hHC : HouseCalculus) {X s : ℕ} (hX : 2 ≤ X)
include hHC hX

theorem house_mono {a b : ℕ} {y : IntMvPolynomialIntegralClosure s} (hy : House X a y) (hab : a ≤ b) : House X b y :=
  (hHC s X a b y y hX).1 hy hab

theorem house_mul {a b : ℕ} {y y' : IntMvPolynomialIntegralClosure s} (hy : House X a y) (hy' : House X b y') : House X (a + b) (y * y') :=
  (hHC s X a b y y' hX).2.2.2.1 hy hy'

theorem house_add {a b : ℕ} {y y' : IntMvPolynomialIntegralClosure s} (hy : House X a y) (hy' : House X b y') :
    House X (max a b + 1) (y + y') :=
  (hHC s X a b y y' hX).2.2.1 hy hy'

theorem house_of_small {b : ℕ} {P : IntMvPolynomial s} (h : Small X b P) : House X b (toInt P) :=
  (hHC s X b b 0 0 hX).2.2.2.2.1 P h

theorem house_zero (a : ℕ) : House X a (0 : IntMvPolynomialIntegralClosure s) := by
  have h := house_of_small hHC hX (small_C (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h

theorem house_one : House X 0 (1 : IntMvPolynomialIntegralClosure s) := by
  have h := house_of_small hHC hX (small_C (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h

theorem house_pow {a : ℕ} {y : IntMvPolynomialIntegralClosure s} (hy : House X a y) : ∀ n : ℕ, House X (n * a) (y ^ n)
  | 0 => by simpa using house_one hHC hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact house_mul hHC hX (house_pow hy n) hy

theorem house_sum_range {a : ℕ} (f : ℕ → IntMvPolynomialIntegralClosure s) :
    ∀ n : ℕ, (∀ k < n, House X a (f k)) → House X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using house_zero hHC hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := house_sum_range f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := house_add hHC hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this

end EmbedsInSubsystems

theorem coe_toInt {s : ℕ} (P : IntMvPolynomial s) :
    ((toInt P : IntMvPolynomialIntegralClosure s) : ClosureZ s) = algebraMap (IntMvPolynomialFractionRing s) (ClosureZ s) (algebraMap (IntMvPolynomial s) (IntMvPolynomialFractionRing s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem exists_house_scaled (hHC : HouseCalculus) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (IntMvPolynomial s))
    (hq : SmallPoly X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : IntMvPolynomialIntegralClosure s)
    (hτ : House X β τ) :
    ∃ z : IntMvPolynomialIntegralClosure s, House X ((n + 1) * β + (n + 1)) z ∧ (z : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(τ : ClosureZ s)⟯ ∧
      ∀ (χ : IntMvPolynomialIntegralClosure s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp toInt) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), toInt (q.coeff k) * toInt (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine house_sum_range hHC hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := house_of_small hHC hX (hq.2 k)
    have h2 := house_pow hHC hX (house_of_small hHC hX (small_C (σ := Fin s) hh)) (n - k)
    have h3 := house_pow hHC hX hτ k
    refine house_mono hHC hX (house_mul hHC hX (house_mul hHC hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have hτK : (τ : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(τ : ClosureZ s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : IntMvPolynomial s, ((toInt P : IntMvPolynomialIntegralClosure s) : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(τ : ClosureZ s)⟯ := fun P => by
      rw [coe_toInt]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem hτK _)
  · intro χ c hc
    have hC : χ (toInt (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring

theorem exists_finrank_adjoin_le {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, hpm, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have hdeg : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hpm.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ hdeg

section Shear
variable {s r : ℕ} (e : Fin s → ℕ)

def shearRows : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def shearCols : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem shearRows_mul_inl {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (shearRows (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [shearRows, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem shearRows_mul_inr {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (shearRows (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [shearRows, Matrix.mul_apply, Pi.single_apply]

theorem shearRows_mul_shearCols : shearRows (r := r) e * shearCols (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [shearRows_mul_inl]
    simp [shearCols, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [shearRows_mul_inr]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [shearCols, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [shearCols, Matrix.one_apply, Pi.single_apply, eq_comm]

def sumShiftEquiv (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem shearCols_mul_shearRows : shearCols (r := r) e * shearRows (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (sumShiftEquiv s r).symm).mp (shearRows_mul_shearCols e)

theorem mul_shearCols_inl {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * shearCols (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [shearCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem mul_shearCols_inr_zero {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * shearCols (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [shearCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem mul_shearCols_inr_succ {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * shearCols (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [shearCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end Shear

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
