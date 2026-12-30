module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Directions

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Slopes
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem exists_logSlope_eq_sum (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.logSlope c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    evalRoot c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := evalRoot c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - evalRoot c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      evalRoot c t ϑ (𝒮.A l) - (e 𝒮.B m - evalRoot c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      evalRoot c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [Sheet.logSlope, Sheet.slope, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_sub_logSlope (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (Sum.elim z y) l - 𝒮.logSlope c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := exists_logSlope_eq_sum 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_reduced_eq (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (Sum.elim z y) l * 𝒮.minor c t ϑ I -
        ∑ i, 𝒮.logSlope c t ϑ (Sum.elim z y) (I i) * 𝒮.minor c t ϑ (Function.update I i l) =
      𝒮.logSlope c t ϑ (Sum.elim z y') l * 𝒮.minor c t ϑ I -
        ∑ i, 𝒮.logSlope c t ϑ (Sum.elim z y') (I i) * 𝒮.minor c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have hminor : 𝒮.minor c t ϑ I = M.det := rfl
  have hupd : ∀ i, 𝒮.minor c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold Sheet.minor
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have hcr : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.logSlope c t ϑ (Sum.elim z y) l' =
      𝒮.logSlope c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← logSlope_sub_logSlope 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [hupd, hminor, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← hcr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_mul_minor (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (hv : ∀ j, 𝒮.logSlope c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (Sum.elim z y) l * 𝒮.minor c t ϑ I =
      𝒮.logSlope c t ϑ (Sum.elim z y') l * 𝒮.minor c t ϑ I -
        ∑ i, 𝒮.logSlope c t ϑ (Sum.elim z y') (I i) * 𝒮.minor c t ϑ (Function.update I i l) := by
  rw [← logSlope_reduced_eq 𝒮 c t ϑ I z y y' l]
  simp [hv]

end Linear

section Represent
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))
  (ck : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (ck g)) (fun i => X (some i)))) (X none)

def point {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem evalRoot_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot (algebraMap k S ∘ ck) t ϑ h = aeval (point t ϑ) (subst ck h) := by
  unfold evalRoot point subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [evalAt]
    · intro i; cases i <;> simp [evalAt]
  · simp

def dirNum (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst ck (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def slopeNum (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  dirNum ck ζ h * subst ck (Polynomial.derivative 𝒮.W) - subst ck (Polynomial.derivative h) * dirNum ck ζ 𝒮.W

theorem sum_mul_evalRoot_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * evalRoot (algebraMap k S ∘ ck) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (point t ϑ) (dirNum ck ζ h) := by
  simp [dirNum, map_sum, evalRoot_eq_aeval]

omit [Fintype σ] [DecidableEq σ] in
theorem slope_mul_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (point t ϑ) (subst ck (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.slope (algebraMap k S ∘ ck) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (point t ϑ) (subst ck (Polynomial.derivative 𝒮.W)) = aeval (point t ϑ) (slopeNum 𝒮 ck ζ h) := by
  have e := sum_mul_evalRoot_eq_aeval ck t ϑ ζ
  simp only [Sheet.slope, evalRoot_eq_aeval] at *
  rw [e, e, slopeNum, map_sub, map_mul, map_mul]
  field_simp

def slopeDen : MvPolynomial (Option (Fin s)) k :=
  subst ck (Polynomial.derivative 𝒮.W) * subst ck 𝒮.B * ∏ l, subst ck (𝒮.A l)

def logNum (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (slopeNum 𝒮 ck ζ (𝒮.A l) * subst ck 𝒮.B - slopeNum 𝒮 ck ζ 𝒮.B * subst ck (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst ck (𝒮.A l')

theorem logSlope_mul_slopeDen {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (point t ϑ) (slopeDen 𝒮 ck) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.logSlope (algebraMap k S ∘ ck) t ϑ (algebraMap k S ∘ ζ) l * aeval (point t ϑ) (slopeDen 𝒮 ck) =
      aeval (point t ϑ) (logNum 𝒮 ck ζ l) := by
  have hprod := Finset.mul_prod_erase Finset.univ (fun l => aeval (point t ϑ) (subst ck (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [slopeDen, map_mul, map_prod] at hP
  rw [← hprod] at hP
  have hw : aeval (point t ϑ) (subst ck (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (point t ϑ) (subst ck 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (point t ϑ) (subst ck (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := slope_mul_eq_aeval 𝒮 ck t ϑ ζ (𝒮.A l) hw
  have hB := slope_mul_eq_aeval 𝒮 ck t ϑ ζ 𝒮.B hw
  simp only [Sheet.logSlope, slopeDen, logNum, evalRoot_eq_aeval, map_mul, map_sub, map_prod]
  rw [← hprod, ← hA, ← hB]
  field_simp

def minorNum (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => logNum 𝒮 ck (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem minor_mul_slopeDen {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (point t ϑ) (slopeDen 𝒮 ck) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.minor (algebraMap k S ∘ ck) t ϑ I * aeval (point t ϑ) (slopeDen 𝒮 ck) ^ s =
      aeval (point t ϑ) (minorNum 𝒮 ck I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (point t ϑ)) (slopeDen 𝒮 ck) ^ s = (aeval (point t ϑ)) (slopeDen 𝒮 ck) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [Sheet.minor, minorNum, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, logSlope_mul_slopeDen 𝒮 ck t ϑ _ hP]

def reducedNum (dk : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  logNum 𝒮 ck (Sum.elim dk 0) l * minorNum 𝒮 ck I -
    ∑ i, logNum 𝒮 ck (Sum.elim dk 0) (I i) * minorNum 𝒮 ck (Function.update I i l)

theorem logSlope_mul_den {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (dk : γ → k)
    (hP : aeval (point t ϑ) (slopeDen 𝒮 ck) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (hv : ∀ j, 𝒮.logSlope (algebraMap k S ∘ ck) t ϑ (Sum.elim (algebraMap k S ∘ dk) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.logSlope (algebraMap k S ∘ ck) t ϑ (Sum.elim (algebraMap k S ∘ dk) y) l *
        aeval (point t ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I) =
      aeval (point t ϑ) (reducedNum 𝒮 ck dk I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ dk) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim dk 0 := by
    funext x; cases x <;> simp
  have hC := logSlope_mul_minor 𝒮 (algebraMap k S ∘ ck) t ϑ I (algebraMap k S ∘ dk) y 0 hv l
  rw [hw0] at hC
  have hm := minor_mul_slopeDen 𝒮 ck t ϑ hP
  have hn := logSlope_mul_slopeDen 𝒮 ck t ϑ (Sum.elim dk 0) hP
  have hsum : ∑ i, aeval (point t ϑ) (logNum 𝒮 ck (Sum.elim dk 0) (I i)) *
      aeval (point t ϑ) (minorNum 𝒮 ck (Function.update I i l)) =
      (aeval (point t ϑ) (slopeDen 𝒮 ck) ^ s * aeval (point t ϑ) (slopeDen 𝒮 ck)) *
        ∑ i, 𝒮.logSlope (algebraMap k S ∘ ck) t ϑ (algebraMap k S ∘ Sum.elim dk 0) (I i) *
          𝒮.minor (algebraMap k S ∘ ck) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [reducedNum, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (point t ϑ) (slopeDen 𝒮 ck) ^ s * aeval (point t ϑ) (slopeDen 𝒮 ck)) * hC

end Represent

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def homog (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def cleared (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), homog M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem map_homog (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (homog M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [homog, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree ≤ M := (le_totalDegree hm).trans hp
  have hprod : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel hdeg, pow_add, Nat.add_sub_cancel]
  field_simp

theorem map_cleared (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (cleared Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), cleared, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, map_homog φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem totalDegree_coeff_mul_le {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem totalDegree_coeff_prod_le {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact totalDegree_coeff_mul_le (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem totalDegree_coeff_mul_X_pow_le {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem monic_mul_X_pow_sub {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem eval₂_eq_pow_add_sum (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Slopes
