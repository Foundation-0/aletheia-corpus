module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
public import AbcConjecture.NumberFields.Vojta.Cover.TrivialCover

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Cover AbcNumberFields.V.Cover.BaseCover
open Fintype (card)

section Size
variable {ι : Type}

private def coeffNorm (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffNorm_eq_sum {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : coeffNorm P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem coeffNorm_add_le (P Q : MvPolynomial ι ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeffNorm_eq_sum support_add,
    coeffNorm_eq_sum (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    coeffNorm_eq_sum (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeffNorm_sum_le {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffNorm_add_le _ _).trans (by omega)

private theorem coeffNorm_monomial (a : ι →₀ ℕ) (c : ℤ) : coeffNorm (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeffNorm_eq_sum support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeffNorm_mul_le (P Q : MvPolynomial ι ℤ) :
    coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (coeffNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (coeffNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => (coeffNorm_monomial _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [coeffNorm, coeffNorm, Finset.sum_mul_sum]

private theorem bounded_mono {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) (h : a ≤ b) :
    Bounded b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_zero (a : ℕ) : Bounded a (0 : MvPolynomial ι ℤ) := by
  simp [Bounded]

private theorem bounded_C {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    Bounded a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (coeffNorm_monomial (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem bounded_one : Bounded 0 (1 : MvPolynomial ι ℤ) := by
  simpa using bounded_C (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem bounded_X (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := coeffNorm_monomial (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem bounded_neg {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) : Bounded a (-P) := by
  simpa [Bounded, support_neg, totalDegree_neg] using hP

private theorem bounded_mul {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded a P)
    (hQ : Bounded b Q) : Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coeffNorm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_pow {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) (k : ℕ) :
    Bounded (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using bounded_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact bounded_mul ih hP

private theorem bounded_prod {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded (b i) (f i)) : Bounded (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact bounded_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem bounded_sum {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded a (f i)) (hs : s.card ≤ 2 ^ c) : Bounded (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := coeffNorm_sum_le _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem bounded_rename {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : Bounded a P) : Bounded a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem card_support_le {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem natAbs_coeff_le {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section Polynomials
variable {ι : Type}

private theorem boundedPoly_mono {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : BoundedPoly a q) (h : a ≤ b) : BoundedPoly b q :=
  ⟨hq.1.trans h, fun k => bounded_mono (hq.2 k) h⟩

private theorem boundedPoly_C {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded a P) :
    BoundedPoly a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, bounded_zero _]

private theorem boundedPoly_X {a : ℕ} (h : 1 ≤ a) :
    BoundedPoly a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [bounded_mono bounded_one (Nat.zero_le _), bounded_zero _]

private theorem boundedPoly_hasseDeriv {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : BoundedPoly a q) (j : ℕ) : BoundedPoly (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine bounded_mul (bounded_C ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact bounded_zero _

private theorem coeff_aeval_C_mul_X {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem sum_le_totalDegree {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem natDegree_aeval_C_mul_X_le {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_aeval_C_mul_X]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := sum_le_totalDegree hs.1
  omega

private theorem bounded_homogenised {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : Bounded g τ)
    (hc : ∀ j, Bounded b (c j)) (hw : Bounded e w) :
    Bounded (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (natDegree_aeval_C_mul_X_le τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact coeff_aeval_C_mul_X τ c k
  refine bounded_sum _ (fun k _ => bounded_mul ?_ (bounded_mono (bounded_pow hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine bounded_sum _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (card_support_le hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine bounded_mul (bounded_C (natAbs_coeff_le hτ hs')) (bounded_mono
    (bounded_prod _ fun j _ => bounded_pow (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sum_le_totalDegree hs').trans hτ.1)

end Polynomials

section Cover
variable {γ σ ν ζ φ : Type}

private theorem injective_map_some :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem bounded_incl {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded a P) :
    Bounded a (incl γ σ ν P) :=
  bounded_rename injective_map_some hP

private theorem bounded_atVar {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : BoundedPoly a q) : Bounded (3 * a) (atVar q) := by
  rw [atVar, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine bounded_mono (bounded_sum _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact bounded_mono (bounded_mul (bounded_incl (hq.2 k)) (bounded_pow (bounded_X _) k)) (by omega)

variable [Fintype φ]

private theorem coverSize_base (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : CoverSize g 𝒜) (hτ : Bounded g τ) : CoverSize (40 * (g + 1) ^ 3) (base 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), BoundedPoly g q →
      ∀ j, Bounded (6 * g) (atVar (Polynomial.hasseDeriv j q)) :=
    fun q hq j => bounded_mono (bounded_atVar (boundedPoly_hasseDeriv hq j)) (by omega)
  have hd : Bounded (6 * g) (derivAt 𝒜) := by
    rw [derivAt, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have hWv : Bounded (6 * g) (atVar 𝒜.W) := bounded_mono (bounded_atVar hW) (by omega)
  have hpow : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, Bounded (6 * g) P → k ≤ g →
      Bounded (6 * g * g) (P ^ k) := fun hP hk =>
    bounded_mono (bounded_pow hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, Bounded (6 * g + 6 * g * g) (coeffNum 𝒜 j) := fun j => by
    have h1 : Bounded 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      bounded_mono (bounded_pow (bounded_neg bounded_one) _) (by simp)
    unfold coeffNum
    exact bounded_mono (bounded_mul (bounded_mul h1 (hH _ hW _)) (hpow hWv (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      Bounded (12 * g * (g + 1)) (coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)) := fun j =>
    bounded_mono (bounded_mul (hnum j) (hpow hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : Bounded (6 * g * g) (derivAt 𝒜 ^ 𝒜.W.natDegree) := hpow hd hN
  have htau : Bounded (18 * (g + 1) ^ 3) (tauNum 𝒜 τ) := by
    rw [tauNum]
    exact bounded_mono (bounded_homogenised rfl hτ hc hw) (by nlinarith)
  have hm : (tauPoly 𝒜 τ).natDegree ≤ g :=
    (natDegree_aeval_C_mul_X_le τ fun j => coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)).trans hτ.1
  have hprod : ∀ s : Finset φ, Bounded (6 * g * g) (∏ f ∈ s, atVar (𝒜.β f)) := fun s => by
    refine bounded_mono (bounded_prod s fun f _ => bounded_atVar (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have hbeta : Bounded (6 * g * g) (betaProd 𝒜) := hprod _
  have hK : expo 𝒜 M ≤ 2 * g + 1 := by unfold expo; omega
  have hdK : ∀ k ≤ expo 𝒜 M, Bounded (6 * g * (2 * g + 1)) (derivAt 𝒜 ^ k) := fun k hk =>
    bounded_mono (bounded_pow hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have hDi : Bounded g (incl γ σ ν 𝒜.D) := bounded_incl hD
  refine ⟨?_, boundedPoly_X (by nlinarith), fun f w => boundedPoly_C ?_, fun f => boundedPoly_C ?_⟩
  · exact bounded_mono (bounded_mul (bounded_mul (bounded_mul hDi (hdK _ le_rfl)) hbeta) htau)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [num]
    · exact bounded_mono (bounded_mul (bounded_mul (bounded_mul (bounded_mul hDi
        (hdK _ (Nat.sub_le _ _))) hbeta) htau) (hnum j)) (by nlinarith)
    · exact bounded_mono (bounded_mul (bounded_mul (bounded_mul (bounded_mul (bounded_mul hDi
        (hdK _ (Nat.sub_le _ _))) (hprod _)) htau) (hH _ (hβ f) j))
        (hpow (bounded_neg hWv) (by have := j.isLt; omega))) (by nlinarith)
    · exact bounded_mono (bounded_mul (bounded_mul (bounded_mul (bounded_mul
        (hdK _ (Nat.sub_le _ _)) hbeta) htau) (hH _ (hz f i) j))
        (hpow (bounded_neg hWv) (by have := j.isLt; omega))) (by nlinarith)
    · exact bounded_mono (bounded_mul (bounded_mul (bounded_mul hDi (hdK _ le_rfl)) hbeta)
        (bounded_pow hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact bounded_mono (bounded_mul (bounded_mul (bounded_mul (hdK _ le_rfl) hbeta) htau)
      (bounded_atVar (hβ f))) (by nlinarith)

end Cover

private theorem cube_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have hid : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h9 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hid 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h9
    _ ≤ G' g := h.2 g

theorem PolynomialLeaves.base_holds : Leaf BaseExistsWith := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := coverSize_base 𝒜 M τ (by omega) h𝒜 hτ
  have hE := cube_le_of_step hG g
  exact ⟨BaseCover.base 𝒜 M τ, ⟨bounded_mono hD hE, boundedPoly_mono hW hE,
    fun f i => boundedPoly_mono (hz f i) hE, fun f => boundedPoly_mono (hβ f) hE⟩,
    BaseCover.isBase 𝒜 M τ⟩

end AbcNumberFields.V.Four
