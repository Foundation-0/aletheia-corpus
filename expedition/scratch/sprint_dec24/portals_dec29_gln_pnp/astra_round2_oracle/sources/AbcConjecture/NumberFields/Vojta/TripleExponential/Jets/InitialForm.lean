module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section

namespace AbcNumberFields.V.Four

open MvPolynomial AbcFoundations.WittJets.WittPolynomials
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def AboveW (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma aboveW_zero (n : ℕ) : AboveW wt n (0 : MvPolynomial σ S) := by
  simp [AboveW]

private lemma aboveW_add {n : ℕ} {P Q : MvPolynomial σ S} (hP : AboveW wt n P)
    (hQ : AboveW wt n Q) : AboveW wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma aboveW_mono {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : AboveW wt n' P) : AboveW wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma aboveW_mul {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : AboveW wt n P)
    (hQ : AboveW wt n' Q) : AboveW wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma aboveW_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, AboveW wt n (f i)) : AboveW wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aboveW_zero wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact aboveW_add wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma aboveW_of_isWeightedHomogeneous {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : AboveW wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma component_eq_zero {n : ℕ} {P : MvPolynomial σ S} (h : AboveW wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hne
      have := h d (mem_support_iff.2 hne)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def Close (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ AboveW wt (n + 1) (P - Q)

private lemma Close.above {n : ℕ} {P Q : MvPolynomial σ S} (h : Close wt n P Q) :
    AboveW wt n P := by
  have := aboveW_add wt (aboveW_of_isWeightedHomogeneous wt h.1) (aboveW_mono wt n.le_succ h.2)
  simpa using this

private lemma Close.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : Close wt n P Q)
    (h' : Close wt n' P' Q') : Close wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine aboveW_add wt ?_ ?_
  · exact aboveW_mono wt (by omega) (aboveW_mul wt h.2 (h'.above wt))
  · exact aboveW_mono wt (by omega) (aboveW_mul wt (aboveW_of_isWeightedHomogeneous wt h.1) h'.2)

private lemma Close.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : Close wt n P Q) (k : ℕ) :
    Close wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact aboveW_zero wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (wt' : τ → ℕ)

private lemma close_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, Close wt' (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    Close wt' (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C wt' c, by rw [sub_self]; exact aboveW_zero wt' _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow wt' k).mul wt' ih

private lemma component_map_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, Close wt' (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    AboveW wt' n (f (monomial a c)) ∧ weightedHomogeneousComponent wt' n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := close_monomial wt wt' f g hX a c
  refine ⟨aboveW_mono wt' ha (hc.above wt'), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, component_eq_zero wt' hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact component_eq_zero wt' (aboveW_mono wt' h (hc.above wt'))

private lemma map_aboveW (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, Close wt' (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : AboveW wt n P) :
    AboveW wt' n (f P) ∧
      weightedHomogeneousComponent wt' n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨aboveW_sum wt' _ _ fun a ha => (component_map_monomial wt wt' f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (component_map_monomial wt wt' f g hX a _ (hP a ha)).2⟩

end Weight

private lemma coeff_add_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma coeff_map_shift {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : Pt p ι S) (x' : Pt p ι (O S fun _ : κ => m + 1))
    (φ : O S (fun _ : ι => m + 1) →+* O S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hXv : ∀ v : Var (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + uni p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeff_add_congr (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, uni, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hXv ⟨(l, i), hi⟩

theorem initialForm_holds : InitialForm := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hlin
  let φ : O S (fun _ : ι => m + 1) →ₐ[S] O S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have hev : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, map_ev]
    unfold ev
    congr 2
    funext v
    exact (coeff_map_shift x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : Var (fun _ : ι => m + 1),
      Close (fun v : Var (fun _ : κ => m + 1) => levelWeight p m v.1.2) (levelWeight p m v.1.2)
        (φ (X v)) (lin p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [lin, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : Var (fun _ : κ => m + 1) => levelWeight p m v.1.2)
          _).C_mul _
    · change Above p m (levelWeight p m v.1.2 + 1) (φ (X v) - lin p m J (X v))
      simpa [φ, aeval_X] using hlin v
  rw [hev]
  exact map_aboveW (fun v : Var (fun _ : ι => m + 1) => levelWeight p m v.1.2) _ φ (lin p m J)
    hX hQ

end AbcNumberFields.V.Four
