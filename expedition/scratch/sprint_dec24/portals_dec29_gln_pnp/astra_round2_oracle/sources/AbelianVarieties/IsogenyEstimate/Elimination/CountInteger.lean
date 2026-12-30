import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.CountRational
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.SmallRelation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E.EliminationCoefficientCount

open MvPolynomial IsogenyEstimate.G

noncomputable section

theorem exists_small_int_relation_fintype {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, vecNorm (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, hv0, hv⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := IsogenyEstimate.G.exists_small_int_relation ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using hv0, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact hv x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def vecOf {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem vecOf_apply {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    vecOf T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold vecOf; rw [Finsupp.onFinset_apply]

theorem vecNorm_vecOf_le {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    vecNorm (vecOf T P) ≤ ∑ i ∈ Finset.range T, mvNorm (P.coeff i) := by
  classical
  unfold vecNorm mvNorm
  calc ∑ x ∈ (vecOf T P).support, ((vecOf T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((vecOf T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold vecOf; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [vecOf_apply, if_pos (Finset.mem_range.mp hi)]

theorem mvNorm_zero' {n : ℕ} : mvNorm (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [mvNorm]

theorem sum_range_le_support {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, mvNorm (P.coeff i) ≤ ∑ i ∈ P.support, mvNorm (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, mvNorm (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, mvNorm (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, mvNorm (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, mvNorm_zero']

theorem norm_col_C {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    vecNorm (vecOf T (Polynomial.C p)) ≤ mvNorm p := by
  refine le_trans (vecNorm_vecOf_le T _) (le_trans (sum_range_le_support T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem norm_col_mono {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    vecNorm (vecOf T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, mvNorm (P.coeff k) := by
  refine le_trans (vecNorm_vecOf_le T _) ?_
  have hterm : ∀ i, mvNorm ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then mvNorm (P.coeff (i - i')) else 0 := by
    intro i
    rw [coeff_monomial_mul_gen]
    split_ifs
    · refine le_trans (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _) ?_
      rw [PolynomialNormAndLatticeGenerators.mvNorm_monomial]; simp
    · simp [mvNorm_zero']
  refine le_trans (Finset.sum_le_sum fun i _ => hterm i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then mvNorm (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then mvNorm (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, mvNorm (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := sum_range_le_support T P

def CofactorUnknowns {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (upSet (n := n) z0 ×ˢ Finset.range T).sigma supp

def CofactorPoly {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem mono_coeff {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [coeff_monomial_mul_gen, coeff_monomial_mul_gen]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem cofactorPoly_identity {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ upSet (n := n) z0, CofactorPoly T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ CofactorUnknowns z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [CofactorUnknowns, Finset.sum_sigma, Finset.sum_product]
  simp only [CofactorPoly, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact mono_coeff _ _ _ _ _ _

theorem cofactorPoly_coeff {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (CofactorPoly T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [CofactorPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem coeff_sum_monomial {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem deg_sum_monomial_le {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem card_support_le {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := apply_le_totalDegree hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeff_mul_congr {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem C_sum_coeff {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem elimination_count_integer_aux (n z0 T' ω D0 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → Lead j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ D0)
    (hΨn : ∀ ι, mvNorm (Ψ ι) ≤ 2 ^ h)
    (hRn : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mvNorm ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ upSet (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (D0 + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ D0 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upSet (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hdegφ : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let Relq : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let Ψq : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have hLq : ∀ j : Fin n, z0 ≤ j.val → Lead j ((Relq j).coeff 0) := by
    intro j hj
    obtain ⟨⟨hv, hc⟩, hd⟩ := hL j hj
    simp only [Relq, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact hv
    · rw [hdegφ, coeff_map]; simpa using hc
    · rw [hdegφ]; exact hd
  have hωq : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Relq j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [Relq, Polynomial.coeff_map, hdegφ]; exact hω j hj i hi
  have hΨq : ∀ ι, (Ψq ι).totalDegree ≤ D0 := by intro ι; simp only [Ψq, hdegφ]; exact hΨ ι
  have hcardq : T' * (∏ j ∈ upSet (n := n) z0, ((Relq j).coeff 0).totalDegree) *
      (D0 + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [Relq, Polynomial.coeff_map, hdegφ]; exact hcard
  obtain ⟨vq, hvq0, Aq, hAqd, hAqe⟩ := elimination_count_field ℚ n z0 T' ω D0 Relq I Ψq hLq hωq hΨq hcardq
  obtain ⟨ι₀, hι₀⟩ := Function.ne_iff.mp hvq0
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((Aq p.1).coeff p.2).support
  let Tset := CofactorUnknowns z0 T' supp
  let col : I ⊕ Tset → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => vecOf T' (Polynomial.C (Ψ ι)))
      (fun t => vecOf T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have hmemT : ∀ t ∈ Tset, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [Tset, CofactorUnknowns, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, mem_upSet] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, vecNorm (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (norm_col_C T' _) (hΨn ι)
    · exact le_trans (norm_col_mono T' _ _ _) (hRn _ (hmemT t.1 t.2).1)
  let aq : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((Aq t.1.1).coeff t.1.2).coeff t.2
  let rq : I ⊕ Tset → ℚ := Sum.elim vq (fun t => -aq t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hmapm : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, rq k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [rq, col, Sum.elim_inl, Sum.elim_inr, vecOf_apply]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, hmapm, Polynomial.map_C]
      rw [Finset.sum_coe_sort Tset (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -aq t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ upSet (n := n) z0, CofactorPoly T' supp aq j * Relq j).coeff i) =
          ((∑ j ∈ upSet (n := n) z0, Aq j * Relq j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeff_mul_congr; intro k hk
        rw [cofactorPoly_coeff, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (hAqe i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', cofactorPoly_identity, C_sum_coeff] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [Ψq, Relq, Tset, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := exists_small_int_relation_fintype h col (Sum.inl ι₀) hn ⟨rq, by simpa [rq] using hι₀, hrel⟩
  let wext : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ Tset then w (Sum.inr ⟨x, hx⟩) else 0
  have hwext : ∀ t : Tset, wext t.1 = w (Sum.inr t) := fun t => by simp [wext, t.2]
  have hJ : Fintype.card (I ⊕ Tset) ≤ Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [Tset, CofactorUnknowns]
    rw [Finset.card_sigma]
    calc ∑ p ∈ upSet (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ upSet (n := n) z0 ×ˢ Finset.range T', (D0 + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply card_support_le
          exact le_trans (hAqd p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (upSet (n := n) z0).card * T' * (D0 + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (D0 + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (D0 + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hJ (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    CofactorPoly T' supp (fun x => -wext x), ?_, ?_, ?_⟩
  · intro hv; exact hw0 (by simpa using congrFun hv ι₀)
  · intro j i
    rw [cofactorPoly_coeff]
    split_ifs
    · exact deg_sum_monomial_le _ _ _ (fun s hs => le_trans (le_totalDegree hs) (hAqd j i))
    · simp
  · intro j i mon
    rw [cofactorPoly_coeff]
    split_ifs
    · rw [coeff_sum_monomial]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ Tset
        · simp only [wext, dif_pos hx]; exact hbound _
        · simp only [wext, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, vecOf_apply, if_pos hi, ← hwext] at hG
    rw [Finset.sum_coe_sort Tset (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => wext t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, C_sum_coeff, cofactorPoly_identity]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end IsogenyEstimate.E.EliminationCoefficientCount

namespace IsogenyEstimate.E

theorem elimination_count_integer : IsogenyEstimate.E.E4b := by
  intro n z0 T' ω D0 h Rel I _ Ψ hL hω hΨ hΨn hRn hcard
  exact IsogenyEstimate.E.EliminationCoefficientCount.elimination_count_integer_aux n z0 T' ω D0 h Rel I Ψ hL hω hΨ hΨn hRn hcard

end IsogenyEstimate.E
