import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FuchsField
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.OrderTransfer
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.ResProd

/-!
# André–Chudnovsky–Katz over `ℚ`, stage D: reduction at an algebraic point (assembly)

Assembled from L-B0, L-C1, the order transfer (L-D0, L-D1) and the product identity (L-D4):

* `ack_nonNilp_of_irregular` (L-D3): if the integer operator is irregular at a complex point,
  then all primes outside a finite set lie in `ackNonNilpPrimes c n`;
* `ack_exists_res_splits` (L-D2 + L-D5): at a root `a` of the leading coefficient there are a
  nonzero `R ∈ ℤ[X]` vanishing at all indicial roots at `a` and a nonzero integer `B` such that
  `R mod p` is nonzero and splits over `ZMod p` for every prime `p ∤ B` outside
  `ackNonNilpPrimes c n`.
-/

open Polynomial

namespace Ising3D

/-- **L-C2 (base change).** If a remainder vanishes modulo `p`, it vanishes over every field of
characteristic `p`. -/
theorem ackRemU_map_eq_zero_of_zmod (c : ℕ → ℤ[X]) (n N i p : ℕ) (K : Type*) [Field K]
    [Algebra (ZMod p) K] (h : (ackRemU c n N i).map (Int.castRingHom (ZMod p)) = 0) :
    ackRemU (fun j ↦ (c j).map (Int.castRingHom K)) n N i = 0 := by
  have hcomp : Int.castRingHom K = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) :=
    RingHom.ext_int _ _
  rw [← ackRemU_map, hcomp, ← Polynomial.map_map, h, Polynomial.map_zero]

/-- A nonzero integer polynomial stays nonzero in a field in which its leading coefficient is
nonzero. -/
theorem ack_map_ne_zero_of_leadingCoeff {K : Type*} [Field K] (g : ℤ[X])
    (h : ((g.leadingCoeff : ℤ) : K) ≠ 0) : g.map (Int.castRingHom K) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun q : K[X] ↦ q.coeff g.natDegree) h0
  simp only [coeff_map, coeff_natDegree, eq_intCast, coeff_zero] at h1
  exact h h1

/-- An irreducible integer polynomial with a complex root has a root in every algebraically
closed field in which its leading coefficient is nonzero. -/
theorem ack_exists_root_of_irreducible (m : ℤ[X]) (hm : Irreducible m) (a : ℂ)
    (hma : aeval a m = 0) {K : Type*} [Field K] [IsAlgClosed K]
    (h : ((m.leadingCoeff : ℤ) : K) ≠ 0) : ∃ α : K, eval α (m.map (Int.castRingHom K)) = 0 := by
  have hdeg : (m.map (Int.castRingHom K)).degree ≠ 0 := by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simpa using h)]
    intro h0
    exact ack_natDegree_ne_zero_of_irreducible m hm a hma (natDegree_eq_of_degree_eq_some h0)
  exact IsAlgClosed.exists_root _ hdeg

/-- **L-D3 (irregularity transfers to almost all primes).** If the operator `Σ_{i ≤ n} c i ∂ ^ i`
over `ℤ[X]` is NOT Fuchsian at a complex point `a`, then there is a nonzero integer `B` such
that every prime `p ∤ B` belongs to `ackNonNilpPrimes c n`. -/
theorem ack_nonNilp_of_irregular (c : ℕ → ℤ[X]) (n : ℕ) (hcn : c n ≠ 0) (a : ℂ)
    (hirr : ¬ AckRegularSingularAtK (fun i ↦ (c i).map (Int.castRingHom ℂ)) n a) :
    ∃ B : ℤ, B ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ B → p ∈ ackNonNilpPrimes c n := by
  classical
  simp only [AckRegularSingularAtK] at hirr
  push Not at hirr
  obtain ⟨i, hin, hci, hlt⟩ := hirr
  have hroot : aeval a (c n) = 0 := by
    by_contra h
    have h0 : ((c n).map (Int.castRingHom ℂ)).rootMultiplicity a = 0 :=
      rootMultiplicity_eq_zero (by rwa [IsRoot.def, ack_eval_map_intCast])
    rw [h0] at hlt
    have h1 : (0 : ℤ) ≤ (((c i).map (Int.castRingHom ℂ)).rootMultiplicity a : ℤ) :=
      Int.natCast_nonneg _
    have h2 : (i : ℤ) ≤ n := Int.ofNat_le.mpr hin
    simp only [Nat.cast_zero] at hlt
    linarith
  obtain ⟨m, hm, hma⟩ := ack_exists_irreducible_int a (c n) hcn hroot
  have hci' : c i ≠ 0 := fun h ↦ hci (by simp [h])
  refine ⟨m.leadingCoeff * (c n).leadingCoeff * ackOrdRes m (c i) a, ?_, fun p hp hpB ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hm.ne_zero)
      (leadingCoeff_ne_zero.mpr hcn)) (ackOrdRes_ne_zero m hm a hma (c i) hci')
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → ((z : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
    fun z hz h0 ↦ hz ((CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p z).mp h0)
  have h1 : ((m.leadingCoeff : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
    hcast _ fun h ↦ hpB ((h.mul_right _).mul_right _)
  have h2 : (((c n).leadingCoeff : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
    hcast _ fun h ↦ hpB ((h.mul_left _).mul_right _)
  have h3 : ((ackOrdRes m (c i) a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
    hcast _ fun h ↦ hpB (h.mul_left _)
  obtain ⟨α, hα⟩ := ack_exists_root_of_irreducible m hm a hma h1
  have hcnK := ack_map_ne_zero_of_leadingCoeff (c n) h2
  have hge := ack_le_rootMultiplicity_map m hm a hma (c n) α hα hcnK
  obtain ⟨hciK, heq⟩ := ack_rootMultiplicity_map_eq m hm a hma (c i) α hα h3
  refine ⟨hp, fun k _ ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hreg := (ack_regular_of_remU_eq_zero
    (fun j ↦ (c j).map (Int.castRingHom (AlgebraicClosure (ZMod p)))) n (k * p) hcnK
    (fun j hj ↦ ackRemU_map_eq_zero_of_zmod c n (k * p) j p _ (hcon j hj)) α).1 i hin hciK
  rw [heq] at hreg
  have hge' : (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a : ℤ) ≤
      (((c n).map (Int.castRingHom (AlgebraicClosure (ZMod p)))).rootMultiplicity α : ℤ) :=
    Int.ofNat_le.mpr hge
  linarith

/-- The resultant `R = ackIndicialRes m c n e` in an algebraically closed field of good
characteristic: the leading coefficient `c n` and `R` stay nonzero, and the roots of `R` are
exactly the indicial roots at the roots of `m`. -/
theorem ack_indicialRes_map (c : ℕ → ℤ[X]) (n : ℕ) (a : ℂ) (m : ℤ[X])
    (hm : Irreducible m) (hma : aeval a m = 0) {K : Type*} [Field K] [IsAlgClosed K]
    (hgood : ((m.leadingCoeff * ackOrdRes m (c n) a : ℤ) : K) ≠ 0) :
    (c n).map (Int.castRingHom K) ≠ 0 ∧
      (ackIndicialRes m c n (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a)).map
        (Int.castRingHom K) ≠ 0 ∧
      ∀ β : K, eval β ((ackIndicialRes m c n
          (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a)).map (Int.castRingHom K)) = 0 ↔
        ∃ α : K, eval α (m.map (Int.castRingHom K)) = 0 ∧
          eval β (ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom K)) n α) = 0 := by
  classical
  rw [Int.cast_mul, mul_ne_zero_iff] at hgood
  obtain ⟨h1, h3⟩ := hgood
  have hmK : m.map (Int.castRingHom K) ≠ 0 := ack_map_ne_zero_of_leadingCoeff m h1
  obtain ⟨α₀, hα₀⟩ := ack_exists_root_of_irreducible m hm a hma h1
  have hcnK : (c n).map (Int.castRingHom K) ≠ 0 :=
    (ack_rootMultiplicity_map_eq m hm a hma (c n) α₀ hα₀ h3).1
  have he : ∀ α ∈ (m.map (Int.castRingHom K)).roots,
      ((c n).map (Int.castRingHom K)).rootMultiplicity α =
        ((c n).map (Int.castRingHom ℂ)).rootMultiplicity a := fun α hα ↦
    (ack_rootMultiplicity_map_eq m hm a hma (c n) α ((mem_roots hmK).mp hα) h3).2
  have hprod := ack_eval_indicialRes_eq_prod m c n
    (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a) h1 (IsAlgClosed.splits _) he
  have hiff : ∀ β : K, eval β ((ackIndicialRes m c n
      (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a)).map (Int.castRingHom K)) = 0 ↔
      ∃ α : K, eval α (m.map (Int.castRingHom K)) = 0 ∧
        eval β (ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom K)) n α) = 0 := by
    intro β
    rw [hprod β, mul_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    constructor
    · rintro (h | ⟨α, hα, h⟩)
      · exact absurd h (pow_ne_zero _ h1)
      · exact ⟨α, (mem_roots hmK).mp hα, h⟩
    · rintro ⟨α, hα, h⟩
      exact Or.inr ⟨α, (mem_roots hmK).mpr hα, h⟩
  refine ⟨hcnK, fun hR ↦ ?_, hiff⟩
  have hall : ∀ β : K, eval β (((m.map (Int.castRingHom K)).roots.map fun α ↦
      ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom K)) n α).prod) = 0 := by
    intro β
    obtain ⟨α, hα, h⟩ := (hiff β).mp (by rw [hR, eval_zero])
    rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map]
    exact ⟨α, (mem_roots hmK).mpr hα, h⟩
  have hzero : ((m.map (Int.castRingHom K)).roots.map fun α ↦
      ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom K)) n α).prod = 0 :=
    Polynomial.funext fun β ↦ by rw [hall β, eval_zero]
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hzero
  obtain ⟨α, -, h⟩ := hzero
  exact ackIndicialPolyK_ne_zero _ n hcnK α h

/-- **L-D2 + L-D5.** Let `a` be a complex root of the leading coefficient `c n ≠ 0` of the
operator `Σ_{i ≤ n} c i ∂ ^ i` over `ℤ[X]`. There are a nonzero `R ∈ ℤ[X]` and a nonzero integer
`B` such that every root of the indicial polynomial at `a` is a root of `R`, and for every prime
`p ∤ B` outside `ackNonNilpPrimes c n` the reduction `R mod p` is nonzero and splits over
`ZMod p`. -/
theorem ack_exists_res_splits (c : ℕ → ℤ[X]) (n : ℕ) (hcn : c n ≠ 0) (a : ℂ)
    (ha : aeval a (c n) = 0) :
    ∃ (R : ℤ[X]) (B : ℤ), R ≠ 0 ∧ B ≠ 0 ∧
      (∀ ρ ∈ (ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom ℂ)) n a).roots,
        aeval ρ R = 0) ∧
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ B → p ∉ ackNonNilpPrimes c n →
        (R.map (Int.castRingHom (ZMod p))).Splits ∧ R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  classical
  obtain ⟨m, hm, hma⟩ := ack_exists_irreducible_int a (c n) hcn ha
  have hB : m.leadingCoeff * ackOrdRes m (c n) a ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hm.ne_zero) (ackOrdRes_ne_zero m hm a hma (c n) hcn)
  refine ⟨ackIndicialRes m c n (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a),
    m.leadingCoeff * ackOrdRes m (c n) a, ?_, hB, ?_, ?_⟩
  · obtain ⟨-, hR, -⟩ := ack_indicialRes_map c n a m hm hma (K := ℂ)
      (Int.cast_ne_zero.mpr hB)
    exact fun h ↦ hR (by rw [h, Polynomial.map_zero])
  · intro ρ hρ
    obtain ⟨-, -, hroots⟩ := ack_indicialRes_map c n a m hm hma (K := ℂ)
      (Int.cast_ne_zero.mpr hB)
    have h1 := (hroots ρ).mpr ⟨a, by rwa [ack_eval_map_intCast], (mem_roots'.mp hρ).2⟩
    rwa [ack_eval_map_intCast] at h1
  · intro p hp hpB hpS
    have : Fact p.Prime := ⟨hp⟩
    have hgood : ((m.leadingCoeff * ackOrdRes m (c n) a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0 :=
      fun h0 ↦ hpB ((CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p _).mp h0)
    obtain ⟨hcnK, hRK, hroots⟩ := ack_indicialRes_map c n a m hm hma hgood
    obtain ⟨k, -, hk⟩ := ack_exists_remU_map_eq_zero_of_notMem c n p hp hpS
    have hC1 := fun α ↦ (ack_regular_of_remU_eq_zero
      (fun j ↦ (c j).map (Int.castRingHom (AlgebraicClosure (ZMod p)))) n (k * p) hcnK
      (fun j hj ↦ ackRemU_map_eq_zero_of_zmod c n (k * p) j p _ (hk j hj)) α).2
    have hcomp : Int.castRingHom (AlgebraicClosure (ZMod p)) =
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (Int.castRingHom (ZMod p)) :=
      RingHom.ext_int _ _
    have hmap : ((ackIndicialRes m c n (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a)).map
        (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) =
        (ackIndicialRes m c n (((c n).map (Int.castRingHom ℂ)).rootMultiplicity a)).map
          (Int.castRingHom (AlgebraicClosure (ZMod p))) := by
      rw [Polynomial.map_map, ← hcomp]
    refine ⟨Splits.of_splits_map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
      (IsAlgClosed.splits _) fun β hβ ↦ ?_, fun h0 ↦ hRK ?_⟩
    · rw [hmap] at hβ
      obtain ⟨α, -, hαβ⟩ := (hroots β).mp (mem_roots'.mp hβ).2
      obtain ⟨j, -, rfl⟩ := hC1 α β
        (mem_roots'.mpr ⟨ackIndicialPolyK_ne_zero _ n hcnK α, hαβ⟩)
      exact ⟨(j : ZMod p), map_natCast _ j⟩
    · rw [← hmap, h0, Polynomial.map_zero]

end Ising3D
