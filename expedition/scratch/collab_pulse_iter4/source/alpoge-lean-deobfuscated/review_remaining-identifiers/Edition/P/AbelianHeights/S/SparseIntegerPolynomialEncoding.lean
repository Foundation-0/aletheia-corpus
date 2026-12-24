/- Reading edition
Encodes integer multivariate polynomials as sparse exponent–coefficient lists, proves
decoding recovers the polynomial with exponents drawn from its support, and lifts ideal
membership to explicit list certificates of matching length.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private noncomputable def encodeSparse {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : SparsePoly :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem ofFn_getD_eq_apply {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem decode_encodeSparse {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (encodeSparse f).toMvPolynomial2 n = f := by
  unfold encodeSparse SparsePoly.toMvPolynomial2
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, ofFn_getD_eq_apply, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem encodeSparse_exponents_mem_support {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ encodeSparse f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, ofFn_getD_eq_apply m⟩

private theorem exists_coeffs_of_mem_ideal_ofList (hInput54 : interpretationLemmas) {n : ℕ} :
    ∀ (l : List SparsePoly) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (SparsePoly.toMvPolynomial2 n)) →
      ∃ cs : List SparsePoly, cs.length = l.length ∧ (SparsePoly.sumProducts (cs.zip l)).toMvPolynomial2 n = f
  | [], f, hf => by
    have hfZero : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [hfZero, SparsePoly.sumProducts, SparsePoly.toMvPolynomial2]⟩
  | a :: l, f, hf => by
    have hMapCons : {x | x ∈ (a :: l).map (SparsePoly.toMvPolynomial2 n)} =
        insert (a.toMvPolynomial2 n) {x | x ∈ l.map (SparsePoly.toMvPolynomial2 n)} := by
      ext x
      simp
    rw [Ideal.ofList, hMapCons, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := exists_coeffs_of_mem_ideal_ofList hInput54 l z hz
    refine ⟨encodeSparse b :: cs, by simp [hlen], ?_⟩
    have hsum := hInput54.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      decode_encodeSparse]

theorem sparse_encoding_complete : PolynomialEncodingCompleteness := fun hInput54 =>
  ⟨fun _ f => ⟨encodeSparse f, decode_encodeSparse f, encodeSparse_exponents_mem_support f⟩,
    fun _ l f hf => exists_coeffs_of_mem_ideal_ofList hInput54 l f hf⟩

end ArithmeticCore.AbelianHeights2
