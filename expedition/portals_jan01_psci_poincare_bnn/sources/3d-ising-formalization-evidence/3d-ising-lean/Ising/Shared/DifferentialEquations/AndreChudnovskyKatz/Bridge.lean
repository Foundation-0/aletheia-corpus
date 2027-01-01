import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.PrimeSums

/-!
# André–Chudnovsky–Katz over `ℚ`, stage F: bridges between the formats

The library format of an operator is `q : ℕ →₀ ℚ[X]` (as in `AckMinimalAnnihilator`), read at a
complex point; the arithmetic stages work with `c : ℕ → ℤ[X]` and an order `n`. This file links
the two:

* `ack_exists_int_operator` — clearing denominators;
* `ack_sum_range_eq_zero`, `ack_linearIndependent_of_minimal`, `ack_int_leading_ne_zero` — the
  hypotheses of `chudnovsky_galochkin` from `AckMinimalAnnihilator`;
* `ack_regularSingularAtK_iff`, `ackIndicialPolyK_eq` — Fuchs' criterion and the indicial
  polynomial are insensitive to the format and to scaling by a nonzero constant;
* `ack_map_complex` — the complex form of the normalisation;
* `ackIndicialPoly_natDegree` (L-F0) — the indicial polynomial has degree `ackOrd q`.
-/

open Polynomial

namespace Ising3D

/-- The support of an operator in library format lies below its order. -/
theorem ack_le_ackOrd (q : ℕ →₀ ℚ[X]) (i : ℕ) (hi : i ∈ q.support) : i ≤ ackOrd q :=
  Finset.le_sup (f := id) hi

/-- The order of a nonzero operator in library format belongs to its support. -/
theorem ackOrd_mem_support (q : ℕ →₀ ℚ[X]) (hq : q ≠ 0) : ackOrd q ∈ q.support := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup q.support (Finsupp.support_nonempty_iff.mpr hq) id
  rw [ackOrd, h]
  exact hi

/-- The support of an operator in library format lies in `range (ackOrd q + 1)`. -/
theorem ack_support_subset_range (q : ℕ →₀ ℚ[X]) :
    q.support ⊆ Finset.range (ackOrd q + 1) := fun i hi ↦
  Finset.mem_range.mpr (Nat.lt_succ_of_le (ack_le_ackOrd q i hi))

/-- **Clearing denominators.** Every operator in library format has a positive integer multiple
with coefficients in `ℤ[X]`. -/
theorem ack_exists_int_operator (q : ℕ →₀ ℚ[X]) :
    ∃ (c : ℕ → ℤ[X]) (D : ℕ), 0 < D ∧ ∀ i, (c i).map (Int.castRingHom ℚ) = (D : ℚ) • q i := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (q.support.biUnion fun i ↦ (q i).coeffs)
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have key : ∀ i, (((b : ℤ).natAbs : ℕ) : ℚ) • q i ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    intro i
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [smul_eq_C_mul, coeff_C_mul]
    by_cases h0 : (q i).coeff k = 0
    · exact ⟨0, by simp [h0]⟩
    · have hi : i ∈ q.support := by
        rw [Finsupp.mem_support_iff]
        intro h
        exact h0 (by simp [h])
      obtain ⟨z, hz⟩ := hb _ (Finset.mem_biUnion.mpr ⟨i, hi, coeff_mem_coeffs h0⟩)
      have hz' : (z : ℚ) = ((b : ℤ) : ℚ) * (q i).coeff k := by
        simpa [Algebra.smul_def] using hz
      have hD : (((b : ℤ).natAbs : ℕ) : ℚ) = |((b : ℤ) : ℚ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_choice ((b : ℤ) : ℚ) with h | h
      · exact ⟨z, by rw [eq_intCast, hz', hD, h]⟩
      · exact ⟨-z, by rw [eq_intCast, Int.cast_neg, hz', hD, h, neg_mul]⟩
  choose c hc using fun i ↦ (Polynomial.mem_lifts _).mp (key i)
  exact ⟨c, (b : ℤ).natAbs, Int.natAbs_pos.mpr hb0, hc⟩

/-- The integer normalisation still annihilates the series, in the summation format of
`chudnovsky_galochkin`. -/
theorem ack_sum_range_eq_zero (q : ℕ →₀ ℚ[X]) (P : PowerSeries ℚ) (hann : ackAnnihilates q P)
    (c : ℕ → ℤ[X]) (D : ℚ) (hc : ∀ i, (c i).map (Int.castRingHom ℚ) = D • q i) :
    ∑ i ∈ Finset.range (ackOrd q + 1), (c i).map (Int.castRingHom ℚ) •
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0 := by
  have h1 : ∑ i ∈ Finset.range (ackOrd q + 1),
      q i • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0 := by
    have h0 : (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0 :=
      hann
    rw [← h0, Finsupp.sum_of_support_subset q (ack_support_subset_range q)
      (fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P)
      fun i _ ↦ zero_smul _ _]
  calc ∑ i ∈ Finset.range (ackOrd q + 1), (c i).map (Int.castRingHom ℚ) •
        (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P
      = D • ∑ i ∈ Finset.range (ackOrd q + 1),
          q i • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i, smul_assoc]
    _ = 0 := by rw [h1, smul_zero]

/-- **Minimality gives linear independence.** If `q` is a minimal annihilator of `P`, then
`P, P', …, P^{(n-1)}` (`n = ackOrd q`) are linearly independent over `ℚ[X]`, in the format of
`chudnovsky_galochkin`. -/
theorem ack_linearIndependent_of_minimal (q : ℕ →₀ ℚ[X]) (P : PowerSeries ℚ)
    (hq : AckMinimalAnnihilator q P) (l : ℕ → ℚ[X])
    (hl : ∑ i ∈ Finset.range (ackOrd q), l i •
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0) :
    ∀ i < ackOrd q, l i = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀, hne⟩ := hcon
  have hsupp : ∀ i, (if i < ackOrd q then l i else 0) ≠ 0 → i ∈ Finset.range (ackOrd q) := by
    intro i hi
    by_contra h
    exact hi (by simp [Finset.mem_range.not.mp h])
  have hq'0 : Finsupp.onFinset (Finset.range (ackOrd q))
      (fun i ↦ if i < ackOrd q then l i else 0) hsupp ≠ 0 := by
    intro h
    have h1 := DFunLike.congr_fun h i₀
    simp only [Finsupp.onFinset_apply, hi₀, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact hne h1
  have hsub : (Finsupp.onFinset (Finset.range (ackOrd q))
      (fun i ↦ if i < ackOrd q then l i else 0) hsupp).support ⊆ Finset.range (ackOrd q) :=
    Finsupp.support_onFinset_subset
  have hann' : ackAnnihilates (Finsupp.onFinset (Finset.range (ackOrd q))
      (fun i ↦ if i < ackOrd q then l i else 0) hsupp) P := by
    show (Finsupp.sum _ fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0
    rw [Finsupp.sum_of_support_subset _ hsub
      (fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P)
      fun i _ ↦ zero_smul _ _, ← hl]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finsupp.onFinset_apply, Finset.mem_range.mp hi, ↓reduceIte]
  have hord : ackOrd (Finsupp.onFinset (Finset.range (ackOrd q))
      (fun i ↦ if i < ackOrd q then l i else 0) hsupp) < ackOrd q := by
    rw [ackOrd, Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) hi₀)]
    exact fun i hi ↦ Finset.mem_range.mp (hsub hi)
  exact absurd (hq.2.2 _ hq'0 hann') (not_le.mpr hord)

/-- The leading coefficient of the integer normalisation is nonzero. -/
theorem ack_int_leading_ne_zero (q : ℕ →₀ ℚ[X]) (hq : q ≠ 0) (c : ℕ → ℤ[X]) (D : ℕ)
    (hD : 0 < D) (hc : ∀ i, (c i).map (Int.castRingHom ℚ) = (D : ℚ) • q i) :
    c (ackOrd q) ≠ 0 := by
  intro h
  have h1 := hc (ackOrd q)
  rw [h, Polynomial.map_zero] at h1
  have h2 : q (ackOrd q) ≠ 0 := Finsupp.mem_support_iff.mp (ackOrd_mem_support q hq)
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') h2) h1.symm

/-- The integer normalisation read over `ℂ`: a nonzero constant times the library operator. -/
theorem ack_map_complex (q : ℕ →₀ ℚ[X]) (c : ℕ → ℤ[X]) (D : ℕ)
    (hc : ∀ i, (c i).map (Int.castRingHom ℚ) = (D : ℚ) • q i) (i : ℕ) :
    (c i).map (Int.castRingHom ℂ) = C (D : ℂ) * (q i).map (algebraMap ℚ ℂ) := by
  have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
    RingHom.ext_int _ _
  rw [hcomp, ← Polynomial.map_map, hc i, smul_eq_C_mul, Polynomial.map_mul, map_C]
  simp

section Translate

variable (q : ℕ →₀ ℚ[X]) (a : ℂ) (cK : ℕ → ℂ[X]) (d : ℂ)

/-- Orders at `a` are insensitive to a nonzero constant factor. -/
theorem ack_rootMultiplicity_eq_ackOrdAt (hd : d ≠ 0)
    (hc : ∀ i, cK i = C d * (q i).map (algebraMap ℚ ℂ)) (i : ℕ) :
    (cK i).rootMultiplicity a = ackOrdAt (q i) a := by
  rw [hc i, rootMultiplicity_C_mul hd, ackOrdAt]

/-- A scaled coefficient is nonzero iff the index lies in the support. -/
theorem ack_ne_zero_iff_mem_support (hd : d ≠ 0)
    (hc : ∀ i, cK i = C d * (q i).map (algebraMap ℚ ℂ)) (i : ℕ) :
    cK i ≠ 0 ↔ i ∈ q.support := by
  rw [hc i, Finsupp.mem_support_iff, Ne, mul_eq_zero, not_or]
  have h1 : (C d : ℂ[X]) ≠ 0 := C_ne_zero.mpr hd
  have h2 : (q i).map (algebraMap ℚ ℂ) = 0 ↔ q i = 0 :=
    Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective
  rw [h2]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h1, h⟩⟩

/-- **Fuchs' criterion is format-independent**: the library predicate at a complex point is the
field predicate for any nonzero constant multiple of the operator read over `ℂ`. -/
theorem ack_regularSingularAtK_iff (hd : d ≠ 0)
    (hc : ∀ i, cK i = C d * (q i).map (algebraMap ℚ ℂ)) :
    AckRegularSingularAtK cK (ackOrd q) a ↔ AckRegularSingularAt q a := by
  constructor
  · intro h i hi
    have h1 := h i (ack_le_ackOrd q i hi) ((ack_ne_zero_iff_mem_support q cK d hd hc i).mpr hi)
    rwa [ack_rootMultiplicity_eq_ackOrdAt q a cK d hd hc,
      ack_rootMultiplicity_eq_ackOrdAt q a cK d hd hc] at h1
  · intro h i _ hci
    have h1 := h i ((ack_ne_zero_iff_mem_support q cK d hd hc i).mp hci)
    rwa [ack_rootMultiplicity_eq_ackOrdAt q a cK d hd hc,
      ack_rootMultiplicity_eq_ackOrdAt q a cK d hd hc]

/-- **The indicial polynomial is format-independent up to the constant**: the field version for
a constant multiple `d ≠ 0` of the operator read over `ℂ` is `d` times the library version. -/
theorem ackIndicialPolyK_eq (hd : d ≠ 0)
    (hc : ∀ i, cK i = C d * (q i).map (algebraMap ℚ ℂ)) :
    ackIndicialPolyK cK (ackOrd q) a = C d * ackIndicialPoly q a := by
  classical
  rw [ackIndicialPolyK, ackIndicialPoly, Finset.mul_sum,
    ack_rootMultiplicity_eq_ackOrdAt q a cK d hd hc]
  symm
  refine (Finset.sum_subset (ack_support_subset_range q) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  · have h0 : q i = 0 := by simpa using hi
    simp [h0]
  · split_ifs
    · have hH : ∀ k : ℕ, hasseDeriv k (C d * (q i).map (algebraMap ℚ ℂ)) =
          C d * ((hasseDeriv k (q i)).map (algebraMap ℚ ℂ)) := fun k ↦ by
        rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul, hasseDeriv_map]
      rw [hc i, hH, eval_mul, eval_C, C_mul, mul_assoc]
    · rw [mul_zero]

end Translate

/-- **L-F0.** The indicial polynomial of a nonzero operator in library format has degree exactly
the order of the operator, at every complex point (in particular it is nonzero). -/
theorem ackIndicialPoly_natDegree (q : ℕ →₀ ℚ[X]) (hq : q ≠ 0) (a : ℂ) :
    (ackIndicialPoly q a).natDegree = ackOrd q := by
  have h := ackIndicialPolyK_eq q a (fun i ↦ (q i).map (algebraMap ℚ ℂ)) 1 one_ne_zero
    (fun i ↦ by rw [C_1, one_mul])
  rw [C_1, one_mul] at h
  rw [← h]
  refine ackIndicialPolyK_natDegree _ _ ?_ a
  exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr
    (Finsupp.mem_support_iff.mp (ackOrd_mem_support q hq))

end Ising3D
