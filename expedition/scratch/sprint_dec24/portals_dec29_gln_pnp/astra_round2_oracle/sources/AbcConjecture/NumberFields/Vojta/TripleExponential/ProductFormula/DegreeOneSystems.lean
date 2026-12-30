module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.DegreeOneSystems
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Rational AbcNumberFields.V.Rational.DegreeOne
open Fintype (card)

section Homogenise
variable {γ ι φ : Type}

private def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffNorm_eq_sum_of_subset {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffNorm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeffNorm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeffNorm_eq_sum_of_subset (support_add (p := P) (q := Q)),
    coeffNorm_eq_sum_of_subset (Finset.subset_union_left (s₂ := Q.support)),
    coeffNorm_eq_sum_of_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeffNorm_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffNorm (monomial m c) = c.natAbs := by
  classical
  unfold coeffNorm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeffNorm_sum_le {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coeffNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNorm (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffNorm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeffNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private def homVar : γ ⊕ ι → Option γ ⊕ Free ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def leftDeg (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def rightDeg (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem leftDeg_add_rightDeg (s : γ ⊕ ι →₀ ℕ) :
    leftDeg s + rightDeg s = s.sum fun _ e => e := by
  unfold leftDeg rightDeg
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def shiftMon (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Free ι φ →₀ ℕ :=
  s.mapDomain homVar + Finsupp.single (.inl none) (K - leftDeg s) +
    Finsupp.single (.inr (.inl none)) (K - rightDeg s)

private def homog (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Free ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (shiftMon K s) (P.coeff s)

private theorem evalAt_monomial {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    evalAt c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [evalAt, eval₂_monomial]

private theorem prod_elim_pow {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ leftDeg s * M ^ rightDeg s := by
  unfold leftDeg rightDeg Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem evalAt_homog (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Free ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    evalAt c' x (homog φ K P) = (c' none * x (.inl none)) ^ K * evalAt c t P := by
  have hv : ∀ v, Sum.elim c' x (homVar (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [homVar, hc, hx]
  have hmon : ∀ s ∈ P.support, evalAt c' x (monomial (shiftMon K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * evalAt c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := leftDeg_add_rightDeg s
    have e1 : c' none ^ leftDeg s * c' none ^ (K - leftDeg s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ rightDeg s * x (.inl none) ^ (K - rightDeg s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [evalAt_monomial, evalAt_monomial, shiftMon,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hv, mul_pow, Finsupp.prod_mul, prod_elim_pow, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [homog, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmon

private theorem bounded_homog (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded K P) :
    Bounded (2 * K) (homog φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := leftDeg_add_rightDeg s
    rw [shiftMon, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : coeffNorm (homog φ K P) ≤ coeffNorm P :=
      (coeffNorm_sum_le _ _).trans_eq (by simp only [coeffNorm_monomial]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end Homogenise


section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem size_le_of_le (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedLaws σ σ g g' P 0).1 h hP

private theorem size_X (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedLaws σ σ 0 0 0 0).2.2.1 i

private theorem size_neg (hP : Bounded g P) : Bounded g (-P) :=
  (boundedLaws σ σ g 0 P 0).2.2.2.2.1 hP

private theorem size_add (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (boundedLaws σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem size_mul (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedLaws σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem size_pow (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (boundedLaws σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem size_sum (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedLaws σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem size_prod (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (s.card * g) (∏ i ∈ s, f i) :=
  ((boundedLaws σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem bounded_eval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : BoundedPoly g q) (hr : Bounded g r) : Bounded ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => size_le_of_le (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (size_mul (hq.2 i) (size_pow hr i))
  refine size_le_of_le ?_ (size_sum _ _ hterm)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def sysDen (K A : ℕ) (Dh : MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (Bh Eh : φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ) : MvPolynomial (Option γ ⊕ Free ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * Dh * (∏ f, Bh f) *
      (∏ f, (X (.inr (Free.denominator f true)) * X (.inr (Free.denominator f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (Free.denominator f true)) ^ A * Eh f)

private def sysCof (K e : ℕ) (Dh Ph : MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (Bh : φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ) : MvPolynomial (Option γ ⊕ Free ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * Ph * Dh * (∏ f, Bh f) *
    (∏ f, (X (.inr (Free.denominator f true)) * X (.inr (Free.denominator f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def sysNum (K A : ℕ) (Dh : MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (Bh Eh : φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (Zh : φ × ζ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ) :
    Dependent ζ φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * Dh * (∏ f, Bh f) *
        (∏ f, (X (.inr (Free.denominator f true)) * X (.inr (Free.denominator f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (Free.denominator f true)) ^ A * Eh f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (Free.denominator f false)) ^ A * Eh f))
    fun fsi => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, Bh f) *
        (∏ f, (X (.inr (Free.denominator f true)) * X (.inr (Free.denominator f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (Free.denominator f true)) ^ A * Eh f) *
      (X (.inr (Free.denominator fsi.1 fsi.2.1)) * Zh (fsi.1, fsi.2.2))

open Classical in
private theorem presents_sys (𝒜 : Cover γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (Dh Ph : MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (Bh Eh : φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (Zh : φ × ζ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Free ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evalAt c' x Dh = (c' none * x (.inl none)) ^ K * evalAt c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Free ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evalAt c' x Ph =
          (c' none * x (.inl none)) ^ K * evalAt c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Free ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evalAt c' x (Bh f) =
          (c' none * x (.inl none)) ^ K * evalAt c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Free ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ fi : φ × ζ, evalAt c' x (Zh fi) =
          (c' none * x (.inl none)) ^ K * evalAt c t ((𝒜.z fi.1 fi.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Free ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evalAt c' x (Eh f) = (c' none * x (.inl none)) ^ K *
          evalAt c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    Presents 𝒜 A e (sysDen K A Dh Bh Eh) (sysCof K e Dh Ph Bh) (sysNum K A Dh Bh Eh Zh) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [sysDen, map_mul, map_pow, evalAt_X, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have hroot := evalRoot_eq_of_natDegree_eq_one 𝒜 hW c t Θ hΘ
    have hWS : ∀ j s, evalAt c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (Free.denominator f s)) ^ A * Eh f) =
        (c' none * x (.inl none)) ^ K *
          weightedSum A x (evalAt c t 𝒜.D)
            (fun f => evalAt c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, evalAt_X, Sum.elim_inr, hE R c' x c t hc hx, map_prod,
        weightedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [sysDen, sysCof, hroot, map_mul, map_pow, map_prod, evalAt_X, Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hWS]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [sysNum, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, evalAt_X, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZ R c' x c t hc hx, hWS] at h'
          exact (mul_eq_iff hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [sysNum, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, evalAt_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hWS] at h'
          exact (mul_eq_iff_of_mul_eq hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [sysNum, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, evalAt_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hWS]
          exact (mul_eq_iff_of_mul_eq hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [sysNum, Option.elim]
          simp only [map_mul, map_pow, map_prod, evalAt_X, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZ R c' x c t hc hx, hWS]
          exact (mul_eq_iff hu hD' (by ring)).mpr (hs f s i)

end System


section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem bounded_sys {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {Dh Ph : MvPolynomial (Option γ ⊕ Free ι φ) ℤ}
    {Bh Eh : φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ}
    {Zh : φ × ζ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ} (hD : Bounded H Dh) (hP : Bounded H Ph)
    (hB : ∀ f, Bounded H (Bh f)) (hE : ∀ f, Bounded H (Eh f)) (hZ : ∀ fi, Bounded H (Zh fi)) :
    Bounded (4 * (g + 2) * (H + 2)) (sysDen K A Dh Bh Eh) ∧
      Bounded (4 * (g + 2) * (H + 2)) (sysCof K e Dh Ph Bh) ∧
      ∀ l, Bounded (4 * (g + 2) * (H + 2)) (sysNum K A Dh Bh Eh Zh l) := by
  have hcH : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have hXX : ∀ u v : Option γ ⊕ Free ι φ, Bounded (1 + 1) (X u * X v : MvPolynomial _ ℤ) :=
    fun u v => size_mul (size_X u) (size_X v)
  have hProdB : Bounded (card φ * H) (∏ f, Bh f) := by
    simpa using size_prod Finset.univ Bh fun f _ => hB f
  have hProdX : Bounded (card φ * (1 + 1))
      (∏ f, (X (.inr (Free.denominator f true)) * X (.inr (Free.denominator f false)) :
        MvPolynomial (Option γ ⊕ Free ι φ) ℤ)) := by
    simpa using size_prod Finset.univ _ fun f _ => hXX _ _
  have hSum : ∀ (j : Fin 4) (s : Bool), Bounded (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (Free.denominator f s)) ^ A * Eh f :
        MvPolynomial (Option γ ⊕ Free ι φ) ℤ) := by
    intro j s
    simpa using size_sum Finset.univ _ fun f _ =>
      size_mul (size_mul (size_X _) (size_pow (size_X _) A)) (hE f)
  have hInner : Bounded (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * Dh * (∏ f, Bh f) *
        (∏ f, (X (.inr (Free.denominator f true)) * X (.inr (Free.denominator f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    size_mul (size_mul (size_mul (size_mul (size_mul (size_pow (size_X _) A) hD) hProdB) hProdX)
      (size_X _)) (size_X _)
  refine ⟨size_le_of_le ?_ (size_mul (size_pow (hXX _ _) (K + 1)) (size_mul hInner (hSum 2 true))),
    size_le_of_le ?_ (size_mul (size_mul (size_mul (size_mul (size_mul (size_mul (size_mul
      (hXX _ _) hP) hD) hProdB) hProdX) (size_X _)) (size_pow (hXX _ _) K))
      (size_pow (size_X _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := size_add (size_le_of_le (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (size_mul (size_X (.inr (.inr (.inr 1)))) (hSum 2 true)))
      (size_le_of_le (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (size_neg (size_mul (size_X (.inr (.inr (.inr 0)))) (hSum 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have hLeft := size_mul (size_mul (size_mul (size_mul
      (size_pow (size_X (.inr (.inl none))) A) hD) hProdB) hProdX) (size_X (.inr (.inr (.inr 1))))
    refine size_le_of_le ?_ (size_mul (size_mul (size_pow (hXX _ _) (K + 1)) hLeft) hsub)
    nlinarith
  · have hLeft := size_mul (size_mul (size_mul (size_mul
      (size_pow (size_X (.inr (.inl none))) A) hProdB) hProdX)
      (size_X (.inr (.inr (.inr 0))))) (size_X (.inr (.inr (.inr 1))))
    refine size_le_of_le ?_ (size_mul (size_mul (size_pow (hXX _ _) (K + 1))
      (size_mul hLeft (hSum 2 true))) (size_mul (size_X _) (hZ _)))
    nlinarith

private theorem step_leastDominatingBound_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) :
    fair a b ≤ G' b := by
  obtain ⟨⟨hmono, hfair⟩, hG'⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (hfair y)
  have hid : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hself _)
  calc fair a b ≤ G b := hfair b
    _ ≤ G (G^[8] b) := hmono (hid 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem sys_size_le (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ fair a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem exists_sys {γ ι ζ φ : Type} [Fintype φ] (𝒜 : Cover γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (hDK : Bounded K 𝒜.D) (hPK : Bounded K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZK : ∀ fi : φ × ζ, Bounded K ((𝒜.z fi.1 fi.2).eval (-𝒜.W.coeff 0)))
    (hEK : ∀ f, Bounded K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ Presents 𝒜 A e den cof num := by
  have hb := bounded_sys (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (bounded_homog (φ := φ) K hDK) (bounded_homog (φ := φ) K hPK)
    (fun f => bounded_homog (φ := φ) K (hBK f)) (fun f => bounded_homog (φ := φ) K (hEK f))
    (fun fi => bounded_homog (φ := φ) K (hZK fi))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, presents_sys 𝒜 hW K A e (homog φ K 𝒜.D)
    (homog φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => homog φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => homog φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun fi => homog φ K ((𝒜.z fi.1 fi.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => evalAt_homog K _ hDK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => evalAt_homog K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => evalAt_homog K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx fi => evalAt_homog K _ (hZK fi).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => evalAt_homog K _ (hEK f).1 c' x c t hc hx

public theorem PolynomialLeaves.system_holds : Leaf SystemExistsWith := by
  intro a G G' hstep γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hDg, hWg, hzg, hβg⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded g (-𝒜.W.coeff 0) := size_neg (hWg.2 0)
  have hβ : ∀ f, Bounded ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => bounded_eval (hβg f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hbK : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine size_le_of_le ?_ (size_prod Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hEK : ∀ f, Bounded ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine size_le_of_le ?_ (size_mul hDg (size_prod _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    exists_sys 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (size_le_of_le (hgb.trans hbK) hDg) hPK (fun f => size_le_of_le hbK (hβ f))
    (fun fi => size_le_of_le hbK (bounded_eval (hzg fi.1 fi.2) hr)) hEK
  have hT := (sys_size_le a g).trans (step_leastDominatingBound_le hstep g)
  exact ⟨den, cof, num, size_le_of_le hT h1, size_le_of_le hT h2,
    fun l => size_le_of_le hT (h3 l), hp⟩

end AbcNumberFields.V.Four
