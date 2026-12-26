/- Reading edition
Defines when a size-bounded kernel inclusion links two ring homomorphisms and shows this
transfers equalities, degree bounds, monic conditions, divisibilities and dual pairings,
with a universal example from bounded integer relations.
-/

module
public import P.Arithmetic.P.PolynomialDivisionSizeBounds
public import P.Arithmetic.B.BivariatePolynomialGrowthBounds
public import P.Arithmetic.I.IntegerPolynomialSizeBounds
public import P.Arithmetic.P.PolynomialDescentByJointDetection

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def BoundedKernelInclusion (ν : RingSize2 R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def monicTruncation (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem coeff_monicTruncation (n k : ℕ) (P : R[X]) :
    (monicTruncation n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [monicTruncation, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem monicOfDegree_monicTruncation (n : ℕ) (P : R[X]) : MonicOfDegree n (monicTruncation n P) := by
  refine ⟨by simp [coeff_monicTruncation], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [coeff_monicTruncation, show k ≠ n by omega, show ¬k < n by omega]

private theorem map_monicTruncation_eq {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : MonicOfDegree n (P.map f)) :
    (monicTruncation n P).map f = P.map f := by
  ext k
  rw [coeff_map, coeff_monicTruncation, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem map_sum_dualPairing {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : BivariateCoeffIndex d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * bivariateCoeff3 d (u.map (mapRingHom f)) q = f (∑ q, L q * bivariateCoeff3 d u q) := by
  simp [bivariateCoeff3, coeff_map, map_sum]

private theorem map_ite_one_zero2 {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace BoundedKernelInclusion

variable {ν : RingSize2 R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : BoundedKernelInclusion ν s π φ) (hs : s' ≤ s) : BoundedKernelInclusion ν s' π φ :=
    fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : Good G) {i j b n : ℕ}
include hG

theorem dropUnit (h : BoundedKernelInclusion ν (G^[j] b) π φ) (hij : i ≤ j) : BoundedKernelInclusion ν (G^[i] b) π φ :=
  h.mono (hG.iterate_growth_le_tower hij le_rfl)

theorem eq (h : BoundedKernelInclusion ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.scheme_sub_le_sum_pair hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem doubleCoverPoly (h : BoundedKernelInclusion ν (G^[i + 1] b) π φ) : BoundedKernelInclusion ν.doubleCoverPoly
    (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.size_coeff_le_iterate hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem map_eq_of_bounded_poly_map_eq (h : BoundedKernelInclusion ν (G^[i + 2] b) π φ) {p q : R[X]} (hp :
    ν.doubleCoverPoly.size p ≤ G^[i] b)
    (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.doubleCoverPoly hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem natDegree_le2 (h : BoundedKernelInclusion ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.doubleCoverPoly.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.size_coeff_le_iterate hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem monicOfDegree_map (h : BoundedKernelInclusion ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.doubleCoverPoly.size q ≤ G^[i] b)
    (hn : MonicOfDegree n (q.map φ)) : MonicOfDegree n (q.map π) := by
  refine ⟨?_, (h.dropUnit hG (i := i + 1) (by omega)).natDegree_le2 hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.size_coeff_le_iterate hG hq n) (ν.one_le_bound3 hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem coeffProduct_eq_one_map (h : BoundedKernelInclusion ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.doubleCoverPoly.size l ≤ G^[i] b)
    (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (hn : MulCoeffOne n (l.map φ) (q.map φ)) :
    MulCoeffOne n (l.map π) (q.map π) := by
  unfold MulCoeffOne at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.size_coeff_le_iterate hG (ν.doubleCoverPoly.val_prod_le_add hG hl hq) n)
      (ν.one_le_bound3 hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem dvd_map_of_monic (h : BoundedKernelInclusion ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP :
    ν.doubleCoverPoly.size P ≤ G^[i] b)
    (hE : ν.doubleCoverPoly.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.doubleCoverPoly hG (i := i + 8) (E %ₘ P) (ν.mod_by_monic_size_le hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem dvd_map_of_monicOfDegree (h : BoundedKernelInclusion ν (G^[i + 14] b) π φ) {P E : R[X]} (hm :
    MonicOfDegree n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.doubleCoverPoly.size P ≤ G^[i] b) (hE : ν.doubleCoverPoly.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : MonicOfDegree n (P.map π) := (h.dropUnit hG (i := i + 2) (by omega)).monicOfDegree_map hG hP hm
  have hP' : ν.doubleCoverPoly.size (monicTruncation n P) ≤ G^[i + 2] b := by
    refine ν.polySize_le_of_degree_coeff_bound hG (i := i + 1) ((monicOfDegree_monicTruncation n P).2.trans
        (hG.up hn (by omega))) fun k => ?_
    rw [coeff_monicTruncation]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.size_coeff_le_iterate hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.dropUnit hG (i := i + 11) (by omega)).dvd_map_of_monic hG (i := i + 2) (monicOfDegree_monicTruncation n P).monic3 hP'
    (hG.up hE (by omega)) (by rwa [map_monicTruncation_eq φ hm])
  rwa [map_monicTruncation_eq π hπ] at hd'

theorem bivariate_dvd_map_of_monic (h : BoundedKernelInclusion ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm :
    P.Monic) (hP : ν.bivariatePolySize.size P ≤ G^[i] b)
    (hE : ν.bivariatePolySize.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.doubleCoverPoly hG (i := i + 9)).dvd_map_of_monic hG hm hP hE hd

theorem coefficient_pairing (h : BoundedKernelInclusion ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α →
    BivariateCoeffIndex d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (hWitness : ∀ a, ν.bivariatePolySize.size (v a) ≤ G^[i] b)
    (hφ : IsCoefficientDual (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    IsCoefficientDual (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (BivariateCoeffIndex d)).card ≤ G^[i + 4] b :=
    hG.up (hG.card_univ_le_iterate (hG.card_bivariate_coeff_index_le hd)) (by omega)
  have hx : ν.size (∑ q, L a q * bivariateCoeff3 d (v c) q) ≤ G^[i + 5] b :=
    ν.val_sum_le_log_card hG (i := i + 4) hcard fun q _ => ν.val_prod_le_add hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.bivariate_coeff_size_le hG (hWitness c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.size_ite_le hG (ν.one_le_bound3 hG) (ν.size_zero_le_iterate hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← map_sum_dualPairing, map_ite_one_zero2]; exact hφ a c)
  show ∑ q, π (L a q) * bivariateCoeff3 d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [map_sum_dualPairing, hxy, map_ite_one_zero2]

end BoundedKernelInclusion

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def boundedRelations : Set (MvPolynomial ι ℤ) := {q | Bounded2 s q ∧ MvPolynomial.aeval t q = 0}

theorem aeval_eq_zero_of_mem_span2 : ∀ q ∈ Ideal.span (boundedRelations t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (boundedRelations t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem isStageIndex_quotient : BoundedKernelInclusion (mvPolynomialSizeStructure ι) s (Ideal.Quotient.mk
    (Ideal.span (boundedRelations t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨size_le_iff_bounded.1 hr, hφ⟩)

end Relations

end ArithmeticCore.FrobeniusProjectiveFiltration
