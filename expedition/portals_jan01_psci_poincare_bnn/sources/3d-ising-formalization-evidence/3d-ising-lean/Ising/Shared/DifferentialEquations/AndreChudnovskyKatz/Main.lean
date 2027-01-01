import Ising.Shared.DifferentialEquations.Chudnovsky.Main
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Thin
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Reduction
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Kronecker
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Bridge

/-!
# The André–Chudnovsky–Katz theorem over `ℚ`

For a G-series `P ∈ ℚ⟦X⟧` with minimal annihilator `q` and every `a ∈ ℂ`:

* `ack_rat_regular` — `q` satisfies Fuchs' criterion at `a` (regular singularity);
* `ack_rat` — moreover every root of the indicial polynomial of `q` at `a` is rational.

Assembly (stage F): Chudnovsky's theorem (`chudnovsky_galochkin`) gives Galochkin's condition
for the integer normalisation of `q`; stage B (`ackGalochkin_thin`) makes the set of
non-nilpotent primes thin; stage D transfers irregularity to almost all primes
(`ack_nonNilp_of_irregular`) and produces the resultant `R` whose reductions split
(`ack_exists_res_splits`); stage E (`ack_natDegree_le_one_of_splits_off_thin`) concludes.
-/

open Polynomial

namespace Ising3D

/-- **Stage A applied.** The integer normalisation of a minimal annihilator of positive order
of a G-series satisfies Galochkin's condition (Chudnovsky's theorem). -/
theorem ack_galochkin_of_minimal (P : PowerSeries ℚ) (hP : AckGSeries P) (q : ℕ →₀ ℚ[X])
    (hq : AckMinimalAnnihilator q P) (hn : 0 < ackOrd q) (c : ℕ → ℤ[X]) (D : ℕ) (hD : 0 < D)
    (hc : ∀ i, (c i).map (Int.castRingHom ℚ) = (D : ℚ) • q i) :
    AckGalochkin c (ackOrd q) :=
  chudnovsky_galochkin P hP c (ackOrd q) hn (ack_int_leading_ne_zero q hq.1 c D hD hc)
    (ack_sum_range_eq_zero q P hq.2.1 c D hc) (ack_linearIndependent_of_minimal q P hq)

/-- **The André–Chudnovsky–Katz theorem over `ℚ`, Fuchsian half (L-F1).** The minimal
annihilator of a G-series over `ℚ` satisfies Fuchs' criterion at every complex point. -/
theorem ack_rat_regular (P : PowerSeries ℚ) (hP : AckGSeries P) (q : ℕ →₀ ℚ[X])
    (hq : AckMinimalAnnihilator q P) (a : ℂ) : AckRegularSingularAt q a := by
  obtain ⟨c, D, hD, hc⟩ := ack_exists_int_operator q
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [← ack_regularSingularAtK_iff q a (fun i ↦ (c i).map (Int.castRingHom ℂ)) (D : ℂ) hD0
    (ack_map_complex q c D hc)]
  rcases Nat.eq_zero_or_pos (ackOrd q) with hn | hn
  · rw [hn]
    exact ackRegularSingularAtK_zero _ a
  · by_contra hirr
    obtain ⟨B, hB, hBS⟩ := ack_nonNilp_of_irregular c (ackOrd q)
      (ack_int_leading_ne_zero q hq.1 c D hD hc) a hirr
    exact ack_not_summable_of_cofinite _ B hB hBS (ack_summable_one_div_of_log _
      (ackGalochkin_thin c (ackOrd q) (ack_galochkin_of_minimal P hP q hq hn c D hD hc)))

/-- A complex root of an irreducible integer polynomial of degree at most one is rational. -/
theorem ack_rat_of_natDegree_le_one (h : ℤ[X]) (hh : Irreducible h) (ρ : ℂ)
    (hρ : aeval ρ h = 0) (hdeg : h.natDegree ≤ 1) : ∃ r : ℚ, (r : ℂ) = ρ := by
  have h1 : h.coeff 1 ≠ 0 := by
    intro h0
    have hC : h = C (h.coeff 0) := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg, h0]
      simp
    rw [hC, aeval_C] at hρ
    have h00 : h.coeff 0 = 0 := by simpa using hρ
    exact hh.ne_zero (by rw [hC, h00, C_0])
  refine ⟨-(h.coeff 0 : ℚ) / (h.coeff 1 : ℚ), ?_⟩
  rw [eq_X_add_C_of_natDegree_le_one hdeg] at hρ
  simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at hρ
  have h1' : ((h.coeff 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h1
  push_cast
  field_simp
  linear_combination -hρ

/-- **The André–Chudnovsky–Katz theorem over `ℚ` (L-F2).** The minimal annihilator of a G-series
over `ℚ` is regular singular at every complex point, and all the roots of its indicial
polynomial there (the local exponents) are rational. -/
theorem ack_rat (P : PowerSeries ℚ) (hP : AckGSeries P) (q : ℕ →₀ ℚ[X])
    (hq : AckMinimalAnnihilator q P) (a : ℂ) :
    AckRegularSingularAt q a ∧ ∀ ρ ∈ (ackIndicialPoly q a).roots, ∃ r : ℚ, (r : ℂ) = ρ := by
  refine ⟨ack_rat_regular P hP q hq a, fun ρ hρ ↦ ?_⟩
  obtain ⟨c, D, hD, hc⟩ := ack_exists_int_operator q
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hcn : c (ackOrd q) ≠ 0 := ack_int_leading_ne_zero q hq.1 c D hD hc
  have hcnC : (c (ackOrd q)).map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr hcn
  have hρK : ρ ∈ (ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom ℂ)) (ackOrd q) a).roots := by
    rw [ackIndicialPolyK_eq q a _ (D : ℂ) hD0 (ack_map_complex q c D hc), roots_C_mul _ hD0]
    exact hρ
  rcases Nat.eq_zero_or_pos (ackOrd q) with hn | hn
  · -- order `0`: the indicial polynomial is a nonzero constant
    exfalso
    have hdeg := ackIndicialPolyK_natDegree (fun i ↦ (c i).map (Int.castRingHom ℂ)) (ackOrd q)
      hcnC a
    rw [hn] at hdeg hρK
    rw [eq_C_of_natDegree_eq_zero hdeg, roots_C] at hρK
    exact absurd hρK (Multiset.notMem_zero ρ)
  by_cases ha : aeval a (c (ackOrd q)) = 0
  swap
  · -- ordinary point: the exponents are `0, …, n - 1`
    have hev : ((c (ackOrd q)).map (Int.castRingHom ℂ)).eval a ≠ 0 := by
      rwa [ack_eval_map_intCast]
    rw [ackIndicialPolyK_of_eval_ne_zero (fun i ↦ (c i).map (Int.castRingHom ℂ)) (ackOrd q) a
      hev] at hρK
    have h0 := (mem_roots'.mp hρK).2
    rw [IsRoot.def, eval_mul, eval_C, mul_eq_zero] at h0
    obtain ⟨j, -, rfl⟩ := ack_eval_descPochhammer_eq_zero (ackOrd q) ρ (h0.resolve_left hev)
    exact ⟨(j : ℚ), by simp⟩
  -- singular point: resultant, reduction modulo primes, weak Chebotarev
  obtain ⟨R, B, hR, hB, hroot, hsplit⟩ := ack_exists_res_splits c (ackOrd q) hcn a ha
  have hρR : aeval ρ R = 0 := hroot ρ hρK
  obtain ⟨h, hh, hhρ⟩ := ack_exists_irreducible_int ρ R hR hρR
  have hdvd : h ∣ R := (ack_int_dvd_iff_aeval_eq_zero h hh ρ hhρ R).mpr hρR
  have hirrQ : Irreducible (h.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hh.isPrimitive (ack_natDegree_ne_zero_of_irreducible h hh ρ hhρ))).mp hh
  have hthin := ack_summable_one_div_of_log _
    (ackGalochkin_thin c (ackOrd q) (ack_galochkin_of_minimal P hP q hq hn c D hD hc))
  refine ack_rat_of_natDegree_le_one h hh ρ hhρ (ack_natDegree_le_one_of_splits_off_thin h hirrQ
    (ackNonNilpPrimes c (ackOrd q) ∪ {r : ℕ | (r : ℤ) ∣ B})
    (ack_summable_indicator_union_dvd _ B hB hthin) fun p hp ↦ ?_)
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  obtain ⟨hs, hne⟩ := hsplit p p.prop (fun hd ↦ hp (Set.mem_union_right _ hd))
    (fun hmem ↦ hp (Set.mem_union_left _ hmem))
  exact Splits.of_dvd hs hne (Polynomial.map_dvd _ hdvd)

end Ising3D
