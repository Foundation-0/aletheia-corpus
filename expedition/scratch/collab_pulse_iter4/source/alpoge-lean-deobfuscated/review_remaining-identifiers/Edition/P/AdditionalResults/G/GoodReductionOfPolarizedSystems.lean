/- Reading edition
Develops polynomial reduction, valuation estimates and algebraic criteria for preserving
primality, normality and dynamical conditions outside finitely many residue
characteristics.
-/

import P.AdditionalResults.S.SchemeReductionIdealUnfolding
import P.AdditionalResults.R.ResidueFramesAndDerivationBounds
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
import P.AdditionalResults.O.OrbitTowerRelativeDegrees
import P.AdditionalResults.D.DirectionalDerivativesAndLocalCoordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground IntermediateField
noncomputable section

def ForAlmostAllResiduePrimes (q : ValuationSubring Qbar → Prop) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
  ∀ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 → q V
def HasIntegralCoeffs4 {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) : Prop := ∀ m, P.coeff m ∈ V
theorem prime_dvd_of_valuation_lt_one (V : ValuationSubring Qbar) (p n : ℕ) (hp : p.Prime)
    (hWitness : V.valuation (p : Qbar) < 1) (hn : ¬ p ∣ n) : V.valuation (n : Qbar) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h1 : ((p : ℤ) * Nat.gcdA p n + n * Nat.gcdB p n) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc]; simp
  have hle : ∀ z : ℤ, V.valuation (z : Qbar) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hn1 : V.valuation (n : Qbar) ≤ 1 := by exact_mod_cast hle n
  by_contra hNonzero
  have hlt : V.valuation (n : Qbar) < 1 := lt_of_le_of_ne hn1 hNonzero
  have h2 : (1 : Qbar) = p * (Nat.gcdA p n : Qbar) + n * (Nat.gcdB p n : Qbar) := by
    exact_mod_cast h1.symm
  have key : V.valuation ((p : Qbar) * (Nat.gcdA p n : Qbar) + n * (Nat.gcdB p n : Qbar)) < 1 := by
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hWitness
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  rw [← h2, map_one] at key
  exact lt_irrefl _ key

theorem eq_of_primes_valuation_lt_one (V : ValuationSubring Qbar) (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (hWitness : V.valuation (p : Qbar) < 1) (hlLt2 : V.valuation (l : Qbar) < 1) : l = p := by
  by_contra h
  have hnd : ¬ p ∣ l := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have := prime_dvd_of_valuation_lt_one V p l hp hWitness hnd
  rw [this] at hlLt2
  exact lt_irrefl _ hlLt2

theorem exists_integrality_denominator (c : Qbar) : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring Qbar) (p : ℕ),
    p.Prime → ¬ p ∣ d → V.valuation (p : Qbar) < 1 → c ∈ V := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun V p hp hpd hWitness => ?_⟩
  have hint : IsIntegral V (y • c) := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hmem : (y : Qbar) * c ∈ V := by
    rw [← zsmul_eq_mul, ← hz]; exact z.2
  have hy1 : V.valuation (y : Qbar) = 1 := by
    have hu := prime_dvd_of_valuation_lt_one V p y.natAbs hp hWitness hpd
    rcases Int.natAbs_eq y with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact hu
  have := (V.valuation_le_one_iff _).2 hmem
  rw [map_mul, hy1, one_mul] at this
  exact (V.valuation_le_one_iff _).1 this
theorem ForAlmostAllResiduePrimes.and10 {q q'} (h : ForAlmostAllResiduePrimes q) (h' : ForAlmostAllResiduePrimes q') : ForAlmostAllResiduePrimes fun V => q V ∧ q' V := by
  obtain ⟨m, hm0, hm⟩ := h
  obtain ⟨m', hmPos, hm'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm0 hmPos, fun p hp hd V hWitness => ⟨?_, ?_⟩⟩
  · exact hm p hp (fun h => hd (dvd_mul_of_dvd_left h _)) V hWitness
  · exact hm' p hp (fun h => hd (dvd_mul_of_dvd_right h _)) V hWitness
theorem ForAlmostAllResiduePrimes.all {ι : Type} [Finite ι] {q : ι → _} (h : ∀ i, ForAlmostAllResiduePrimes (q i)) : ForAlmostAllResiduePrimes fun V => ∀ i, q i V := by
  cases nonempty_fintype ι
  choose m hm0 hm using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun p hp hd V hWitness i => ?_⟩
  exact hm i p hp (fun h => hd (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V hWitness
theorem ForAlmostAllResiduePrimes.has_integral_coeffs {σ : Type} (P : MvPolynomial σ Qbar) : ForAlmostAllResiduePrimes fun V => HasIntegralCoeffs4 V P := by
  choose d hDPos14 hd using exists_integrality_denominator
  refine ⟨∏ m ∈ P.support, d (P.coeff m), Finset.prod_pos (fun m _ => hDPos14 _), fun p hp hpd V hWitness m => ?_⟩
  by_cases hm : m ∈ P.support
  · exact hd _ V p hp (fun h => hpd (h.trans (Finset.dvd_prod_of_mem _ hm))) hWitness
  · rw [MvPolynomial.notMem_support_iff.1 hm]; exact V.zero_mem
theorem ForAlmostAllResiduePrimes.hundred_le_lam (N : ℕ) : ForAlmostAllResiduePrimes fun V => ∀ p : ℕ, p.Prime → (p : ResidueField6 V) = 0 → N < p := by
  refine ⟨N.factorial, Nat.factorial_pos N, fun p hp hd V hWitness l hl hLeadNe6 => ?_⟩
  have h1 : IsLocalRing.residue V (l : V) = 0 := by rw [map_natCast]; exact hLeadNe6
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 : V.valuation (l : Qbar) < 1 := by simpa using h1
  rw [eq_of_primes_valuation_lt_one V p l hp hl hWitness h2]
  exact not_le.1 (fun h => hd ((hp.dvd_factorial).2 h))
theorem valuation_eq_one_of_inv_mem2 (V : ValuationSubring Qbar) (x : Qbar) (hx : x ≠ 0) (h : V.valuation x < 1) :
    V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring Qbar).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring Qbar).valuation (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul] at h2
  have : (⊤ : ValuationSubring Qbar).valuation x * (⊤ : ValuationSubring Qbar).valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

theorem exists_bad_valuation_sequence {q} (h : ¬ ForAlmostAllResiduePrimes q) : ∃ V : ℕ → ValuationSubring Qbar, (∀ i, V i ≠ ⊤ ∧ ¬ q (V i)) ∧
    ∀ q', ForAlmostAllResiduePrimes q' → ∀ᶠ i in Filter.atTop, q' (V i) := by
  have key : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∃ V : ValuationSubring Qbar,
      V.valuation (p : Qbar) < 1 ∧ ¬ q V := by
    intro i
    have hi : ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ i.factorial →
        ∀ V : ValuationSubring Qbar, V.valuation (p : Qbar) < 1 → q V :=
      fun H => h ⟨i.factorial, Nat.factorial_pos i, H⟩
    push Not at hi
    obtain ⟨p, hp, hpd, V, hV, hq⟩ := hi
    refine ⟨p, hp, ?_, V, hV, hq⟩
    by_contra hle
    push Not at hle
    exact hpd (Nat.dvd_factorial hp.pos hle)
  choose p hp hip V hV hq using key
  refine ⟨V, fun i => ⟨valuation_eq_one_of_inv_mem2 (V i) (p i)
    (Nat.cast_ne_zero.2 (hp i).ne_zero) (hV i), hq i⟩, ?_⟩
  rintro q' ⟨m, hm, H⟩
  rw [Filter.eventually_atTop]
  refine ⟨m, fun i hi => H (p i) (hp i) ?_ (V i) (hV i)⟩
  intro hd
  have := Nat.le_of_dvd hm hd
  have := hip i
  omega

section
variable {σ : Type} [Fintype σ]
theorem coeff_integral_of_mem {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (m : σ →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp only [coeff_monomial, ↓reduceIte]
  · intro b _ hb
    simp only [coeff_monomial, hb, ↓reduceIte]
  · intro h
    simp only [coeff_monomial, ↓reduceIte]
    rw [notMem_support_iff.mp h]
    unfold residueOf
    split_ifs with h0
    · exact map_zero (IsLocalRing.residue V)
    · rfl

theorem exists_integral_polynomial_lift {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar)
    (h : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.toSubring.subtype P' = P := by
  have : P ∈ Set.range (map (σ := σ) V.toSubring.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem reduce_map_subtype {σ : Type} (V : ValuationSubring Qbar) (P' : MvPolynomial σ V) :
    reducePoly V (map V.toSubring.subtype P') = map (IsLocalRing.residue V) P' := by
  ext m
  rw [coeff_integral_of_mem, coeff_map, coeff_map]
  unfold residueOf
  split_ifs with h
  · rfl
  · exact absurd (P'.coeff m).2 h

theorem reduced_ideal_eq_map_comap {σ : Type} (V : ValuationSubring Qbar) (J : Ideal (MvPolynomial σ Qbar)) :
    reducedIdeal V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (σ := σ) V.toSubring.subtype) J) := by
  apply le_antisymm
  · rw [reducedIdeal, Ideal.span_le]
    rintro _ ⟨P, ⟨hIndexJ, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := exists_integral_polynomial_lift V P hV
    rw [reduce_map_subtype]
    exact Ideal.mem_map_of_mem _ hIndexJ
  · rw [Ideal.map_le_iff_le_comap]
    intro P' hP'
    rw [Ideal.mem_comap, ← reduce_map_subtype]
    apply Ideal.subset_span
    refine ⟨_, ⟨hP', fun m => ?_⟩, rfl⟩
    rw [coeff_map]
    exact (P'.coeff m).2

theorem mem_reduced_ideal_iff {V} {J : Ideal (MvPolynomial σ Qbar)} {Q} : Q ∈ reducedIdeal V J ↔ ∃ P ∈ J, HasIntegralCoeffs4 V P ∧ reducePoly V P = Q := by
  rw [reduced_ideal_eq_map_comap, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  constructor
  · rintro ⟨P', hP', rfl⟩
    refine ⟨_, hP', fun m => ?_, reduce_map_subtype V P'⟩
    rw [coeff_map]
    exact (P'.coeff m).2
  · rintro ⟨P, hIndexJ, hV, rfl⟩
    obtain ⟨P', rfl⟩ := exists_integral_polynomial_lift V P hV
    exact ⟨P', hIndexJ, (reduce_map_subtype V P').symm⟩
theorem reduce_eq_map_of_integral {τ : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial τ Qbar)
    (h : ∀ m, Q.coeff m ∈ V) : ∃ liftPoly9 : MvPolynomial τ V, map (algebraMap V Qbar) liftPoly9 = Q := by
  classical
  refine ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact Q.support_sum_monomial_coeff

theorem leading_coeff_map_of_ne_zero {τ R S : Type} [CommRing R] [CommRing S] (m : MonomialOrder τ) (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial τ R) : m.degree (map f p) = m.degree p := by
  classical
  simp only [MonomialOrder.degree, support_map_of_injective p hf]

theorem exists_finite_groebner_basis {τ : Type} [Finite τ] (m : MonomialOrder τ) (I : Ideal (MvPolynomial τ Qbar)) :
    ∃ (D : Finset (τ →₀ ℕ)) (G : (τ →₀ ℕ) → MvPolynomial τ Qbar),
      (∀ d ∈ D, G d ∈ I ∧ m.degree (G d) = d ∧ m.leadingCoeff (G d) = 1) ∧
      ∀ P ∈ I, P ≠ 0 → ∃ d ∈ D, d ≤ m.degree P := by
  classical
  let M : Set (τ →₀ ℕ) := {d | ∃ P ∈ I, P ≠ 0 ∧ m.degree P = d}
  let monomials : Set (MvPolynomial τ Qbar) := (fun s => monomial s (1 : Qbar)) '' M
  have hfg : (Submodule.span (MvPolynomial τ Qbar) monomials).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', hSpan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  let ch : MvPolynomial τ Qbar → (τ →₀ ℕ) := fun x => if h : x ∈ monomials then h.choose else 0
  have hch : ∀ x ∈ monomials, ch x ∈ M ∧ monomial (ch x) (1 : Qbar) = x := by
    intro x hx
    simp only [ch, hx, ↓reduceDIte]
    exact hx.choose_spec
  let pick : (τ →₀ ℕ) → MvPolynomial τ Qbar := fun d => if h : d ∈ M then h.choose else 0
  have hPick : ∀ d ∈ M, pick d ∈ I ∧ pick d ≠ 0 ∧ m.degree (pick d) = d := by
    intro d hd
    simp only [pick, hd, ↓reduceDIte]
    exact hd.choose_spec
  refine ⟨s'.image ch, fun d => (m.leadingCoeff (pick d))⁻¹ • pick d, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h3⟩ := hPick _ (hch x (hs' hx)).1
    have hl : m.leadingCoeff (pick (ch x)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 h2
    have hreg : IsRegular (m.leadingCoeff (pick (ch x)))⁻¹ := IsRegular.of_ne_zero (inv_ne_zero hl)
    have hIndexWeightEq := m.degree_smul_of_isRegular hreg (f := pick (ch x))
    refine ⟨Submodule.smul_of_tower_mem _ _ h1, hIndexWeightEq.trans h3, ?_⟩
    rw [MonomialOrder.leadingCoeff, hIndexWeightEq, coeff_smul, ← MonomialOrder.leadingCoeff, smul_eq_mul,
      inv_mul_cancel₀ hl]
  · intro P hP hP0
    have hM : m.degree P ∈ M := ⟨P, hP, hP0, rfl⟩
    have hmem : monomial (m.degree P) (1 : Qbar) ∈ Submodule.span (MvPolynomial τ Qbar) monomials :=
      Submodule.subset_span ⟨_, hM, rfl⟩
    rw [hSpan] at hmem
    have hle : Submodule.span (MvPolynomial τ Qbar) (s' : Set (MvPolynomial τ Qbar)) ≤
        Ideal.span ((fun s => monomial s (1 : Qbar)) '' ((s'.image ch : Finset (τ →₀ ℕ)) : Set (τ →₀ ℕ))) := by
      refine Submodule.span_le.2 fun x hx => Ideal.subset_span ?_
      refine ⟨ch x, ?_, (hch x (hs' hx)).2⟩
      simp only [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx
    have h2 := mem_ideal_span_monomial_image.1 (hle hmem) (m.degree P) (by
      simp)
    obtain ⟨d, hd, hdProp⟩ := h2
    exact ⟨d, by simpa using hd, hdProp⟩

theorem almost_all_integral_family {ι : Type} [Fintype ι] (g : ι → MvPolynomial σ Qbar) : ForAlmostAllResiduePrimes fun V => ∀ P ∈ Ideal.span (Set.range g), HasIntegralCoeffs4 V P →
    ∃ c : ι → MvPolynomial σ Qbar, (∀ i, HasIntegralCoeffs4 V (c i)) ∧ P = ∑ i, c i * g i := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨D, G, hG, hBelowFind⟩ := exists_finite_groebner_basis m (Ideal.span (Set.range g))
  have ha : ∀ d : D, ∃ a : ι → MvPolynomial σ Qbar, ∑ i, a i * g i = G d := fun d =>
    Ideal.mem_span_range_iff_exists_fun.1 (hG d d.2).1
  choose a ha using ha
  obtain ⟨N, hN, hq⟩ := ForAlmostAllResiduePrimes.all (ι := D) (q := fun d V => HasIntegralCoeffs4 V (G d) ∧ ∀ i, HasIntegralCoeffs4 V (a d i))
    (fun d => ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs _) (ForAlmostAllResiduePrimes.all fun i => ForAlmostAllResiduePrimes.has_integral_coeffs _))
  refine ⟨N, hN, fun p hp hNatDeg11 V hV => ?_⟩
  have hV' := hq p hp hNatDeg11 V hV
  intro P hP hIntegral82
  have hf : Function.Injective (algebraMap V Qbar) := FaithfulSMul.algebraMap_injective _ _
  choose basisPoly hGAux5 using fun d : D => reduce_eq_map_of_integral V (G d) (hV' d).1
  choose liftCoeffs2 hav using fun (d : D) (i : ι) => reduce_eq_map_of_integral V (a d i) ((hV' d).2 i)
  obtain ⟨reduction, hReduce⟩ := reduce_eq_map_of_integral V P hIntegral82
  have hDeg8 : ∀ d : D, m.degree (basisPoly d) = d := fun d => by
    rw [← leading_coeff_map_of_ne_zero m _ hf, hGAux5 d]; exact (hG d d.2).2.1
  have hunit : ∀ d : D, IsUnit (m.leadingCoeff (basisPoly d)) := by
    intro d
    have h1 : m.leadingCoeff (basisPoly d) = 1 := by
      apply hf
      rw [map_one, ← (hG d d.2).2.2, MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, ← coeff_map,
        hGAux5 d, hDeg8 d, (hG d d.2).2.1]
    rw [h1]; exact isUnit_one
  obtain ⟨q, r, hqr, -, hr⟩ := m.div hunit reduction
  have hsum : map (algebraMap V Qbar) (Finsupp.linearCombination (MvPolynomial σ V) basisPoly q) =
      ∑ d : D, map (algebraMap V Qbar) (q d) * G d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, map_mul, hGAux5 d]
  have hPrime6 : P = ∑ d : D, map (algebraMap V Qbar) (q d) * G d + map (algebraMap V Qbar) r := by
    rw [← hReduce, hqr, map_add, hsum]
  have hr0 : map (algebraMap V Qbar) r = 0 := by
    by_contra hNonzero
    have hI : map (algebraMap V Qbar) r ∈ Ideal.span (Set.range g) := by
      have : map (algebraMap V Qbar) r = P - ∑ d : D, map (algebraMap V Qbar) (q d) * G d := by
        rw [hPrime6]; ring
      rw [this]
      refine Ideal.sub_mem _ hP (Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hG d d.2).1)
    obtain ⟨d, hd, hle⟩ := hBelowFind _ hI hNonzero
    have hrNe : r ≠ 0 := fun h => hNonzero (by rw [h, map_zero])
    rw [leading_coeff_map_of_ne_zero m _ hf] at hle
    exact hr _ (m.degree_mem_support hrNe) ⟨d, hd⟩ (by rw [hDeg8]; exact hle)
  refine ⟨fun i => map (algebraMap V Qbar) (∑ d : D, q d * liftCoeffs2 d i), fun i n => ?_, ?_⟩
  · rw [coeff_map]; exact Subtype.prop _
  · rw [hPrime6, hr0, add_zero]
    simp only [map_sum, map_mul, hav, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem reduce_scalar_of_mem (V : ValuationSubring Qbar) (a : Qbar) (h : a ∈ V) :
    residueOf V a = IsLocalRing.residue V ⟨a, h⟩ := by
  unfold residueOf
  split_ifs
  rfl

theorem reduce_scalar_zero (V : ValuationSubring Qbar) : residueOf V 0 = 0 := by
  rw [reduce_scalar_of_mem V 0 V.zero_mem]; exact map_zero (IsLocalRing.residue V)

theorem reduce_scalar_one (V : ValuationSubring Qbar) : residueOf V 1 = 1 := by
  rw [reduce_scalar_of_mem V 1 V.one_mem]; exact map_one (IsLocalRing.residue V)

theorem reduce_scalar_sub_mul (V : ValuationSubring Qbar) (x c y : Qbar) (hx : x ∈ V) (hc : c ∈ V) (hy : y ∈ V)
    (h : residueOf V c = 0) : residueOf V (x - c * y) = residueOf V x := by
  have hm : x - c * y ∈ V := sub_mem hx (mul_mem hc hy)
  rw [reduce_scalar_of_mem V _ hm, reduce_scalar_of_mem V _ hx]
  rw [reduce_scalar_of_mem V _ hc] at h
  have e : (⟨x - c * y, hm⟩ : V) = ⟨x, hx⟩ - ⟨c, hc⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_mul, h, zero_mul, sub_zero]

theorem coeff_reduce_polynomial (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (μ : σ →₀ ℕ) :
    (reducePoly V P).coeff μ = residueOf V (P.coeff μ) := by
  classical
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, reduce_scalar_zero]

theorem exists_normalized_remainder (V : ValuationSubring Qbar) (r : MvPolynomial σ Qbar) (hr : r ≠ 0) :
    ∃ (c : Qbar) (μ : σ →₀ ℕ), HasIntegralCoeffs4 V (c • r) ∧ (c • r).coeff μ = 1 := by
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image r.support (fun ν => V.valuation (r.coeff ν))
    (support_nonempty.2 hr)
  have h0 : r.coeff μ ≠ 0 := mem_support_iff.1 hμ
  refine ⟨(r.coeff μ)⁻¹, μ, fun ν => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    by_cases hν : ν ∈ r.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have hWitness : V.valuation (r.coeff μ) ≠ 0 := by simpa using h0
      have := hmax ν hν
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hWitness), mul_one]; exact this
    · rw [notMem_support_iff.1 hν, mul_zero]; exact V.zero_mem
  · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]

theorem reduced_ideal_leading_term (V : ValuationSubring Qbar) (toExponent2 : MonomialOrder σ) (J : Ideal (MvPolynomial σ Qbar))
    (ι : Type) (g : ι → MvPolynomial σ Qbar) (hgMem13 : ∀ i, g i ∈ J) (hg1 : ∀ i, toExponent2.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, toExponent2.degree (g i) ≤ toExponent2.degree f) (hgV : ∀ i, HasIntegralCoeffs4 V (g i))
    (P : MvPolynomial σ Qbar) (hPJ : P ∈ J) (hIntegral82 : HasIntegralCoeffs4 V P) (hP : reducePoly V P ≠ 0) :
    ∃ P' ∈ J, HasIntegralCoeffs4 V P' ∧ reducePoly V P' = reducePoly V P ∧ residueOf V (toExponent2.leadingCoeff P') ≠ 0 := by
  classical
  suffices H : ∀ s : toExponent2.syn, ∀ P0 : MvPolynomial σ Qbar, toExponent2.toSyn (toExponent2.degree P0) = s → P0 ∈ J → HasIntegralCoeffs4 V P0 →
      reducePoly V P0 = reducePoly V P → ∃ P' ∈ J, HasIntegralCoeffs4 V P' ∧ reducePoly V P' = reducePoly V P ∧ residueOf V (toExponent2.leadingCoeff P') ≠ 0 from
    H _ P rfl hPJ hIntegral82 rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro P0 hs hP0Mem2 hP0Deg hP0Extra
  by_cases hlc : residueOf V (toExponent2.leadingCoeff P0) = 0
  · have hP0Ne : P0 ≠ 0 := by
      rintro rfl
      apply hP
      rw [← hP0Extra]
      simp [reducePoly]
    obtain ⟨i, hi⟩ := hgb P0 hP0Mem2 hP0Ne
    obtain ⟨c, hc⟩ : ∃ c, c = toExponent2.leadingCoeff P0 := ⟨_, rfl⟩
    rw [← hc] at hlc
    obtain ⟨d, hd⟩ : ∃ d, d = toExponent2.degree P0 - toExponent2.degree (g i) := ⟨_, rfl⟩
    obtain ⟨reduced, hP1⟩ : ∃ reduced, reduced = P0 - monomial d c * g i := ⟨_, rfl⟩
    have hcMem11 : c ∈ V := hc ▸ hP0Deg _
    have hCoeffEq : ∀ μ, reduced.coeff μ = P0.coeff μ - c * (if d ≤ μ then (g i).coeff (μ - d) else 0) := by
      intro μ
      rw [hP1, coeff_sub, coeff_monomial_mul']
      split_ifs <;> simp
    have hVanish19 : HasIntegralCoeffs4 V reduced := by
      intro μ
      rw [hCoeffEq]
      refine sub_mem (hP0Deg μ) (mul_mem hcMem11 ?_)
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have hEvalEqP : reducePoly V reduced = reducePoly V P := by
      rw [← hP0Extra]
      ext μ
      rw [coeff_reduce_polynomial, coeff_reduce_polynomial, hCoeffEq]
      refine reduce_scalar_sub_mul V _ _ _ (hP0Deg μ) hcMem11 ?_ hlc
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have hDecayMem : reduced ∈ J := hP1 ▸ J.sub_mem hP0Mem2 (J.mul_mem_left _ (hgMem13 i))
    have hReducedNe : reduced ≠ 0 := by
      intro h0
      apply hP
      rw [← hEvalEqP, h0]
      simp [reducePoly]
    have htop : reduced.coeff (toExponent2.degree P0) = 0 := by
      rw [hCoeffEq, hd, if_pos (tsub_le_self), tsub_tsub_cancel_of_le hi]
      have : (g i).coeff (toExponent2.degree (g i)) = 1 := hg1 i
      rw [this, mul_one, hc, MonomialOrder.leadingCoeff, sub_self]
    have hle : toExponent2.toSyn (toExponent2.degree reduced) ≤ toExponent2.toSyn (toExponent2.degree P0) := by
      rw [hP1]
      apply le_trans MonomialOrder.degree_sub_le
      simp only [sup_le_iff, le_refl, true_and]
      apply le_trans MonomialOrder.degree_mul_le
      have h1 : toExponent2.toSyn (toExponent2.degree (monomial d c)) ≤ toExponent2.toSyn d := MonomialOrder.degree_monomial_le c
      calc toExponent2.toSyn (toExponent2.degree (monomial d c) + toExponent2.degree (g i))
          = toExponent2.toSyn (toExponent2.degree (monomial d c)) + toExponent2.toSyn (toExponent2.degree (g i)) := map_add _ _ _
        _ ≤ toExponent2.toSyn d + toExponent2.toSyn (toExponent2.degree (g i)) := add_le_add h1 le_rfl
        _ = toExponent2.toSyn (toExponent2.degree P0) := by rw [← map_add, hd, tsub_add_cancel_of_le hi]
    have hlt : toExponent2.toSyn (toExponent2.degree reduced) < s := by
      rw [← hs]
      refine lt_of_le_of_ne hle fun e => ?_
      have e' : toExponent2.degree reduced = toExponent2.degree P0 := toExponent2.toSyn.injective e
      exact (toExponent2.coeff_degree_ne_zero_iff.2 hReducedNe) (e' ▸ htop)
    exact ih _ hlt reduced rfl hDecayMem hVanish19 hEvalEqP
  · exact ⟨P0, hP0Mem2, hP0Deg, hP0Extra, hlc⟩

theorem exists_finite_monic_basis (toExponent2 : MonomialOrder σ) (J : Ideal (MvPolynomial σ Qbar)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → MvPolynomial σ Qbar), (∀ i, g i ∈ J) ∧
      (∀ i, toExponent2.leadingCoeff (g i) = 1) ∧ ∀ f ∈ J, f ≠ 0 → ∃ i, toExponent2.degree (g i) ≤ toExponent2.degree f := by
  classical
  let S : Set (σ →₀ ℕ) := {μ | ∃ f ∈ J, f ≠ 0 ∧ toExponent2.degree f = μ}
  let M : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ S) μ}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hch : ∀ μ : M, ∃ f ∈ J, f ≠ 0 ∧ toExponent2.degree f = μ.1 := fun μ => μ.2.prop
  choose f hFRel hFormNe hfd using hch
  have hreg : ∀ μ : M, IsRegular (toExponent2.leadingCoeff (f μ))⁻¹ := fun μ =>
    IsRegular.of_ne_zero (inv_ne_zero (toExponent2.leadingCoeff_ne_zero_iff.2 (hFormNe μ)))
  refine ⟨M, hM.to_subtype, fun μ => (toExponent2.leadingCoeff (f μ))⁻¹ • f μ, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem J _ (hFRel μ)
  · rw [MonomialOrder.leadingCoeff, MonomialOrder.degree_smul_of_isRegular (hreg μ), coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (toExponent2.leadingCoeff_ne_zero_iff.2 (hFormNe μ))
  · intro F hFMem hF0
    have hS : toExponent2.degree F ∈ S := ⟨F, hFMem, hF0, rfl⟩
    obtain ⟨b, hb, hMinimal⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hS
    refine ⟨⟨b, hMinimal⟩, ?_⟩
    simp only
    rw [MonomialOrder.degree_smul_of_isRegular (hreg _), hfd]
    exact hb

theorem normalized_remainder_not_mem (V : ValuationSubring Qbar) (toExponent2 : MonomialOrder σ) (J : Ideal (MvPolynomial σ Qbar))
    (ι : Type) (g : ι → MvPolynomial σ Qbar) (hgMem13 : ∀ i, g i ∈ J) (hg1 : ∀ i, toExponent2.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, toExponent2.degree (g i) ≤ toExponent2.degree f) (hgV : ∀ i, HasIntegralCoeffs4 V (g i))
    (a : MvPolynomial σ Qbar) (ha : a ∉ J) :
    ∃ (c : Qbar) (P : MvPolynomial σ Qbar), HasIntegralCoeffs4 V P ∧ c • a - P ∈ J ∧ reducePoly V P ∉ reducedIdeal V J := by
  classical
  obtain ⟨q, r, log_house_one_div_le, -, hr⟩ := MonomialOrder.div (m := toExponent2) (b := g)
    (fun i => by rw [hg1 i]; exact isUnit_one) a
  have hCombMem : Finsupp.linearCombination (MvPolynomial σ Qbar) g q ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun i _ => J.smul_mem _ (hgMem13 i)
  have hDiffMem2 : a - r ∈ J := by
    have : a - r = Finsupp.linearCombination (MvPolynomial σ Qbar) g q := by
      rw [log_house_one_div_le]; ring
    rw [this]; exact hCombMem
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ha
    simpa using hDiffMem2
  obtain ⟨c, μ, hcMem11, hc1⟩ := exists_normalized_remainder V r hr0
  refine ⟨c, c • r, hcMem11, ?_, ?_⟩
  · rw [← smul_sub]
    exact Submodule.smul_of_tower_mem J c hDiffMem2
  · intro hmem
    have hNonzero : reducePoly V (c • r) ≠ 0 := by
      intro h
      have := congrArg (fun Q : MvPolynomial σ (ResidueField6 V) => Q.coeff μ) h
      rw [coeff_reduce_polynomial, hc1, reduce_scalar_one] at this
      exact one_ne_zero (this.trans (by simp))
    obtain ⟨P0, hP0Mem2, hP0Deg, hPolySpec⟩ := mem_reduced_ideal_iff.1 hmem
    obtain ⟨P', hPMem, hPSpec14, hPProp, hlc⟩ :=
      reduced_ideal_leading_term V toExponent2 J ι g hgMem13 hg1 hgb hgV P0 hP0Mem2 hP0Deg (by rw [hPolySpec]; exact hNonzero)
    have hPNeZero : P' ≠ 0 := by
      rintro rfl
      apply hlc
      rw [MonomialOrder.leadingCoeff_zero, reduce_scalar_zero]
    obtain ⟨i, hi⟩ := hgb P' hPMem hPNeZero
    have h1 : (reducePoly V (c • r)).coeff (toExponent2.degree P') ≠ 0 := by
      rw [← hPolySpec, ← hPProp, coeff_reduce_polynomial]
      exact hlc
    rw [coeff_reduce_polynomial] at h1
    have h2 : (c • r).coeff (toExponent2.degree P') ≠ 0 := by
      intro h
      rw [h, reduce_scalar_zero] at h1
      exact h1 rfl
    rw [coeff_smul, smul_eq_mul] at h2
    exact hr _ (mem_support_iff.2 (right_ne_zero_of_mul h2)) i hi

theorem almost_all_exists_separating_scale (J : Ideal (MvPolynomial σ Qbar)) : ForAlmostAllResiduePrimes fun V => ∀ a ∉ J, ∃ (c : Qbar) (P : MvPolynomial σ Qbar), HasIntegralCoeffs4 V P ∧ c • a - P ∈ J ∧
    reducePoly V P ∉ reducedIdeal V J := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨ι, hι, g, hgMem13, hg1, hgb⟩ := exists_finite_monic_basis (MonomialOrder.lex (σ := σ)) J
  obtain ⟨m, hm, hMem3⟩ := ForAlmostAllResiduePrimes.all (q := fun i V => HasIntegralCoeffs4 V (g i)) fun i => ForAlmostAllResiduePrimes.has_integral_coeffs (g i)
  exact ⟨m, hm, fun p hp hMapMonic4 V hV a ha =>
    normalized_remainder_not_mem V _ J ι g hgMem13 hg1 hgb (hMem3 p hp hMapMonic4 V hV) a ha⟩
theorem coeff_reduce_eq_reduce_coeff (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (m : σ →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp only [residueOf, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm
theorem valuation_sub_lt_one_of_residueOf_eq (V : ValuationSubring Qbar) {x y : Qbar} (hx : x ∈ V) (hy : y ∈ V)
    (h : residueOf V x = residueOf V y) : V.valuation (x - y) < 1 := by
  simp only [residueOf, hx, hy, ↓reduceDIte] at h
  have h' := sub_eq_zero.mpr h
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h'
  simpa using h'
theorem reduce_ne_zero_of_unit_coeff (V : ValuationSubring Qbar) (c : MvPolynomial σ Qbar) (hc : HasIntegralCoeffs4 V c) (z : σ → Qbar)
    (hz : ∀ i, z i ∈ V) : MvPolynomial.eval z c ∈ V := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hz i) _)
theorem exists_remainder_not_mem (J : Ideal (MvPolynomial σ Qbar)) (a : MvPolynomial σ Qbar) (ha : a ∉ J) :
    ∃ z : σ → Qbar, ∀ u, u * a ∈ J → MvPolynomial.eval z u = 0 := by
  have hL : J.colon {a} ≠ ⊤ := by
    intro htop
    apply ha
    have h1 : (1 : MvPolynomial σ Qbar) ∈ J.colon {a} := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨M, hM, hLeM⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨z, fun u hu => ?_⟩
  have hu' : u ∈ M := hLeM (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hu))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hu'
  simpa [MvPolynomial.coe_aeval_eq_eval] using hu'
theorem almost_all_reduce_not_mem {J : Ideal (MvPolynomial σ Qbar)} {a} (h : a ∉ J) : ForAlmostAllResiduePrimes fun V => HasIntegralCoeffs4 V a ∧ reducePoly V a ∉ reducedIdeal V J := by
  classical
  obtain ⟨z, hz⟩ := exists_remainder_not_mem J a h
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ Qbar := fun o => Option.elim o a (fun x => x.1)
  have hJLe : J ≤ Ideal.span (Set.range g) := by
    rw [← hs]
    exact Ideal.span_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  obtain ⟨m, hm, H⟩ := ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs a)
    (ForAlmostAllResiduePrimes.and10 (almost_all_integral_family g) (exists_modulus_integral_coeffs fun i : σ => (MvPolynomial.C (z i) : MvPolynomial σ Qbar)))
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨ha, hf, hzV⟩ := H p hp hMapMonic4 V hV
  have hzMem : ∀ i, z i ∈ V := fun i => by simpa using hzV i 0
  refine ⟨ha, fun hmem => ?_⟩
  obtain ⟨Q, hRel27, hQ, hQa⟩ := mem_reduced_ideal_iff.mp hmem
  have hCoeffLt : ∀ m', V.valuation ((a - Q).coeff m') < 1 := by
    intro m'
    have h1 := congrArg (fun R => R.coeff m') hQa
    simp only [coeff_reduce_eq_reduce_coeff] at h1
    have h2 := valuation_sub_lt_one_of_residueOf_eq V (ha m') (hQ m') h1.symm
    simpa [MvPolynomial.coeff_sub] using h2
  have hNonzero46 : a - Q ≠ 0 := by
    intro h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact hRel27
  obtain ⟨m0, hm0, hmax⟩ := (a - Q).support.exists_max_image (fun m' => V.valuation ((a - Q).coeff m'))
    (MvPolynomial.support_nonempty.mpr hNonzero46)
  have hCoeffNe16 : (a - Q).coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have he : HasIntegralCoeffs4 V (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
    intro m'
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm' : m' ∈ (a - Q).support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have hWitness : 0 < V.valuation ((a - Q).coeff m0) := (Valuation.pos_iff _).mpr hCoeffNe16
      rw [inv_mul_le_one₀ hWitness]
      exact hmax m' hm'
    · rw [MvPolynomial.notMem_support_iff.mp hm', mul_zero]
      exact V.zero_mem
  have hNormMem : MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q) ∈ Ideal.span (Set.range g) :=
    Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨none, rfl⟩) (hJLe hRel27))
  obtain ⟨c, hc, hce⟩ := hf _ hNormMem he
  have hu : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a ∈ J := by
    have hbe : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hCoeffNe16, MvPolynomial.C_1, one_mul]
    rw [hce, Fintype.sum_option] at hbe
    have hDiffEq : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (c none * a + ∑ x : s, c (some x) * x.1) := hbe
    have hSumOne4 : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a
        = Q + MvPolynomial.C ((a - Q).coeff m0) * ∑ x : s, c (some x) * x.1 := by
      linear_combination hDiffEq
    rw [hSumOne4]
    refine J.add_mem hRel27 (J.mul_mem_left _ (J.sum_mem fun x _ => J.mul_mem_left _ ?_))
    rw [← hs]
    exact Ideal.subset_span x.2
  have h0 := hz _ hu
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C] at h0
  have hcz := reduce_ne_zero_of_unit_coeff V (c none) (hc none) z hzMem
  have hlt : V.valuation ((a - Q).coeff m0 * MvPolynomial.eval z (c none)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff V _).mpr hcz)) (hCoeffLt m0)
  rw [← sub_eq_zero.mp h0] at hlt
  simp at hlt
theorem reduce_map_valuation_subring (V : ValuationSubring Qbar) (Q : MvPolynomial σ V) :
    reducePoly V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  rw [coeff_map]
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [coeff_map]
    simp [residueOf, (Q.coeff m).2]
  · rw [MvPolynomial.notMem_support_iff, coeff_map] at h
    have h0 : Q.coeff m = 0 := by
      apply Subtype.ext
      simpa using h
    rw [h0, map_zero]

theorem reduce_mem_of_integral (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (hP : HasIntegralCoeffs4 V P) :
    ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum P).symm

theorem eventually_reduced_ideal_sup_span_singleton (J : Ideal (MvPolynomial σ Qbar)) (f) :
    ForAlmostAllResiduePrimes fun V => reducedIdeal V (J ⊔ Ideal.span {f}) = reducedIdeal V J ⊔ Ideal.span {reducePoly V f} := by
  classical
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ Qbar := fun o => Option.elim o f (fun i => (i : MvPolynomial σ Qbar))
  have hsSub : ∀ i : s, (i : MvPolynomial σ Qbar) ∈ J := fun i => by
    rw [← hs]
    exact Ideal.subset_span i.2
  have hSpan : Ideal.span (Set.range g) = J ⊔ Ideal.span {f} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
      | some i => exact Ideal.mem_sup_left (hsSub i)
    · apply sup_le
      · rw [← hs]
        apply Ideal.span_le.mpr
        intro x hx
        exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨none, rfl⟩
  obtain ⟨m, hm, imported_bound_spec⟩ := (almost_all_integral_family g).and10 (ForAlmostAllResiduePrimes.has_integral_coeffs f)
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨hfl, hf⟩ := imported_bound_spec p hp hMapMonic4 V hV
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨P, ⟨hPJ, hIntegral82⟩, rfl⟩
    rw [← hSpan] at hPJ
    obtain ⟨c, hcMem11, hPc⟩ := hfl P hPJ hIntegral82
    obtain ⟨P', hP'⟩ := reduce_mem_of_integral V P hIntegral82
    obtain ⟨c', hc'⟩ := reduce_mem_of_integral V (c none) (hcMem11 none)
    obtain ⟨f', hf'⟩ := reduce_mem_of_integral V f hf
    have hA : P - c none * f ∈ J := by
      have : P - c none * f = ∑ i : s, c (some i) * (i : MvPolynomial σ Qbar) := by
        rw [hPc, Fintype.sum_option]
        simp [g]
      rw [this]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (hsSub i)
    have hMapEq3 : map V.subtype (P' - c' * f') = P - c none * f := by
      rw [map_sub, map_mul, hP', hc', hf']
    have hCoeffMem4 : HasIntegralCoeffs4 V (P - c none * f) := fun n => by
      rw [← hMapEq3, coeff_map]
      exact ((P' - c' * f').coeff n).2
    have hR : reducePoly V P = reducePoly V (P - c none * f) + map (IsLocalRing.residue V) c' * reducePoly V f := by
      rw [← hMapEq3, ← hf', reduce_map_valuation_subring, reduce_map_valuation_subring, ← hP', reduce_map_valuation_subring, map_sub, map_mul]
      ring
    rw [hR]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨hA, hCoeffMem4⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le
    · apply Ideal.span_mono
      rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
      exact ⟨P, ⟨Ideal.mem_sup_left h1, h2⟩, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨f, ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), hf⟩, rfl⟩
theorem reduce_coeff_formula {τ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial τ Qbar) (m : τ →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    unfold residueOf
    rw [dif_pos V.zero_mem]
    show IsLocalRing.residue V 0 = 0
    exact map_zero _

theorem reduce_coe_polynomial {τ : Type} (V : ValuationSubring Qbar) (x : MvPolynomial τ V) :
    reducePoly V (MvPolynomial.map (algebraMap V Qbar) x) = MvPolynomial.map (IsLocalRing.residue V) x := by
  ext m
  rw [reduce_coeff_formula, coeff_map, coeff_map]
  unfold residueOf
  rw [dif_pos (show (algebraMap V Qbar) (x.coeff m) ∈ V from (x.coeff m).2)]
  rfl

theorem integral_polynomial_lift {τ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial τ Qbar) (h : HasIntegralCoeffs4 V P) :
    ∃ x : MvPolynomial τ V, MvPolynomial.map (algebraMap V Qbar) x = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum P).symm

theorem integral_coeffs_map_subtype {τ : Type} (V : ValuationSubring Qbar) (x : MvPolynomial τ V) :
    HasIntegralCoeffs4 V (MvPolynomial.map (algebraMap V Qbar) x) := fun m => by
  rw [coeff_map]
  exact (x.coeff m).2

theorem lift_reduced_polynomial_eq {τ : Type} (V : ValuationSubring Qbar) (x : MvPolynomial τ V)
    (hx : MvPolynomial.map (IsLocalRing.residue V) x = 0) :
    ∃ w ∈ IsLocalRing.maximalIdeal V, ∃ b : MvPolynomial τ V, x = C w * b := by
  have hc : ∀ m, x.coeff m ∈ IsLocalRing.maximalIdeal V := fun m => by
    have := congrArg (fun y : MvPolynomial τ (ResidueField6 V) => y.coeff m) hx
    have h1 : IsLocalRing.residue V (x.coeff m) = 0 := by
      rw [coeff_map] at this
      exact this
    exact (IsLocalRing.residue_eq_zero_iff _).mp h1
  let I : Ideal V := Ideal.span ((fun m => x.coeff m) '' (x.support : Set (τ →₀ ℕ)))
  have hI : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.Finite.image _ x.support.finite_toSet))
  let w := Submodule.IsPrincipal.generator I
  have hIPrincipal : I = Ideal.span {w} := (Ideal.span_singleton_generator I).symm
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨m, -, rfl⟩ := hy
    exact hc m
  refine ⟨w, hle (Submodule.IsPrincipal.generator_mem I), ?_⟩
  have hdvd : C w ∣ x := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : x.coeff m = 0
    · rw [hm]; exact dvd_zero w
    · have hmem : x.coeff m ∈ I := Ideal.subset_span (Set.mem_image_of_mem _ (mem_support_iff.mpr hm))
      rw [hIPrincipal] at hmem
      exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, hb⟩

theorem almost_all_mul_cancel_mod_ideal {J : Ideal (MvPolynomial σ Qbar)} {g} (h : ∀ a, g * a ∈ J → a ∈ J) :
    ForAlmostAllResiduePrimes fun V => ∀ a, reducePoly V g * a ∈ reducedIdeal V J → a ∈ reducedIdeal V J := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  have hsSub : ∀ x ∈ s, x ∈ J := fun x hx => hs ▸ Submodule.subset_span hx
  let G : Option s → MvPolynomial σ Qbar := fun o => Option.elim o g Subtype.val
  have hJLe2 : J ≤ Ideal.span (Set.range G) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
  have hSpanLe : Ideal.span {g} ≤ Ideal.span (Set.range G) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨none, rfl⟩))
  obtain ⟨m, hm, hP⟩ := ForAlmostAllResiduePrimes.and10 (almost_all_integral_family G) (ForAlmostAllResiduePrimes.has_integral_coeffs g)
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨hp0_2, hg⟩ := hP p hp hMapMonic4 V hV
  intro Q hQ
  obtain ⟨g', hg'⟩ := integral_polynomial_lift V g hg
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := V)) Q
  have hLocProduct : reducePoly V g * MvPolynomial.map (IsLocalRing.residue V) q' =
      reducePoly V (g * MvPolynomial.map (algebraMap V Qbar) q') := by
    rw [← hg', ← map_mul, reduce_coe_polynomial, reduce_coe_polynomial, map_mul]
  rw [hLocProduct, mem_reduced_ideal_iff] at hQ
  obtain ⟨P, hPJ, hIntegral82, hPrime6⟩ := hQ
  obtain ⟨p', hp'⟩ := integral_polynomial_lift V P hIntegral82
  have hd : MvPolynomial.map (IsLocalRing.residue V) (g' * q' - p') = 0 := by
    rw [← hg', ← hp', ← map_mul, reduce_coe_polynomial, reduce_coe_polynomial] at hPrime6
    rw [map_sub, hPrime6, sub_self]
  obtain ⟨w, hw, b', hb'⟩ := lift_reduced_polynomial_eq V _ hd
  have key : g * MvPolynomial.map (algebraMap V Qbar) q' - P =
      C (algebraMap V Qbar w) * MvPolynomial.map (algebraMap V Qbar) b' := by
    rw [← hg', ← hp', ← map_mul, ← map_sub, hb', map_mul, map_C]
  have hres : IsLocalRing.residue V w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  by_cases h0 : algebraMap V Qbar w = 0
  · rw [h0, C_0, zero_mul, sub_eq_zero] at key
    have ha : MvPolynomial.map (algebraMap V Qbar) q' ∈ J := h _ (by rw [key]; exact hPJ)
    exact mem_reduced_ideal_iff.mpr ⟨_, ha, integral_coeffs_map_subtype V q', reduce_coe_polynomial V q'⟩
  · have hu : IsUnit (C (algebraMap V Qbar w) : MvPolynomial σ Qbar) := (Ne.isUnit h0).map C
    have hb1 : C (algebraMap V Qbar w) * MvPolynomial.map (algebraMap V Qbar) b' ∈ J ⊔ Ideal.span {g} := by
      rw [← key]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))
        (Ideal.mem_sup_left hPJ)
    have hb2 : MvPolynomial.map (algebraMap V Qbar) b' ∈ Ideal.span (Set.range G) :=
      sup_le hJLe2 hSpanLe ((Ideal.unit_mul_mem_iff_mem _ hu).mp hb1)
    obtain ⟨c, hcMem11, hc⟩ := hp0_2 _ hb2 (integral_coeffs_map_subtype V b')
    rw [Fintype.sum_option] at hc
    obtain ⟨c0, hc0⟩ := integral_polynomial_lift V (c none) (hcMem11 none)
    have hSumMem : ∑ i : s, c (some i) * G (some i) ∈ J :=
      Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (hsSub i.1 i.2))
    have hGNone : G none = g := rfl
    rw [hGNone] at hc
    have hmem : MvPolynomial.map (algebraMap V Qbar) q' - C (algebraMap V Qbar w) * c none ∈ J := by
      refine h _ ?_
      have e : g * (MvPolynomial.map (algebraMap V Qbar) q' - C (algebraMap V Qbar w) * c none) =
          P + C (algebraMap V Qbar w) * ∑ i : s, c (some i) * G (some i) := by
        linear_combination key + C (algebraMap V Qbar w) * hc
      rw [e]
      exact add_mem hPJ (J.mul_mem_left _ hSumMem)
    have e2 : MvPolynomial.map (algebraMap V Qbar) q' - C (algebraMap V Qbar w) * c none =
        MvPolynomial.map (algebraMap V Qbar) (q' - C w * c0) := by
      rw [map_sub, map_mul, map_C, hc0]
    refine mem_reduced_ideal_iff.mpr ⟨_, hmem, ?_, ?_⟩
    · rw [e2]; exact integral_coeffs_map_subtype V _
    · rw [e2, reduce_coe_polynomial, map_sub, map_mul, map_C, hres, C_0, zero_mul, sub_zero]
theorem reduce_scalar_coe (V : ValuationSubring Qbar) (a : V) : residueOf V (a : Qbar) = IsLocalRing.residue V a := by
  simp [residueOf, a.2]

theorem reduce_integral_polynomial_eq {ι : Type} (V : ValuationSubring Qbar) (P : MvPolynomial ι Qbar)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = reducePoly V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold reducePoly
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← reduce_scalar_coe V ⟨P.coeff m, hP m⟩]

theorem map_factor_equations {τ R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (S T : Finset (τ →₀ ℕ))
    (f : MvPolynomial τ R) :
    map (map φ) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R')) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R')) - map C (map φ f) := by
  simp only [map_sub, map_mul, map_sum, map_monomial, map_X, MvPolynomial.map_map, map_comp_C]

theorem map_eval_factor_equations {τ R : Type} [CommRing R] (S T : Finset (τ →₀ ℕ)) (f : MvPolynomial τ R)
    (z : S ⊕ T → R) :
    map (eval z) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (z (Sum.inl m))) * (∑ m : T, monomial (m : τ →₀ ℕ) (z (Sum.inr m))) - f := by
  have h : (eval z).comp C = RingHom.id R := RingHom.ext fun r => eval_C r
  simp only [map_sub, map_mul, map_sum, map_monomial, eval_X, MvPolynomial.map_map, h, MvPolynomial.map_id]

theorem factor_total_degree_le {τ K : Type} [Field K] {g h f : MvPolynomial τ K} (hgh : g * h = f) (hf : f ≠ 0)
    {a d : ℕ} (hd : f.totalDegree = d) (ha : 1 ≤ a) (hALt2 : a < d) (hg : g.totalDegree ≤ a)
    (hh : h.totalDegree ≤ d - a) : ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, zero_mul])
  have hhNe : h ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, mul_zero])
  have hs := totalDegree_mul_of_isDomain hg0 hhNe
  rw [hgh, hd] at hs
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

theorem one_le_total_degree_of_not_is_unit {τ K : Type} [Field K] {g : MvPolynomial τ K} (h0 : g ≠ 0) (hu : ¬ IsUnit g) :
    1 ≤ g.totalDegree := by
  by_contra hlt
  have hz : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz
  apply hu
  rw [hz]
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hz, hc, C_0])).map C

theorem sum_monomials_eq_of_support_subset {τ R : Type} [CommSemiring R] (S : Finset (τ →₀ ℕ)) (g : MvPolynomial τ R)
    (hS : g.support ⊆ S) : ∑ m : S, monomial (m : τ →₀ ℕ) (g.coeff m) = g := by
  rw [Finset.sum_coe_sort S (fun m => monomial m (g.coeff m))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

theorem total_degree_sum_monomials_le {τ R : Type} [CommSemiring R] (a : ℕ) (S : Finset (τ →₀ ℕ))
    (hS : ∀ m ∈ S, m.degree ≤ a) (c : S → R) :
    (∑ m : S, monomial (m : τ →₀ ℕ) (c m)).totalDegree ≤ a := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_)
  exact hS m.1 m.2

theorem degree_le_total_degree_of_mem_support4 {τ R : Type} [CommSemiring R] (g : MvPolynomial τ R) (m : τ →₀ ℕ)
    (hm : m ∈ g.support) : m.degree ≤ g.totalDegree :=
  le_totalDegree hm

theorem almost_all_no_common_zero {τ : Type} [Finite τ] (J : Ideal (MvPolynomial τ Qbar))
    (h : ∀ x : τ → Qbar, ∃ p ∈ J, eval x p ≠ 0) : (1 : MvPolynomial τ Qbar) ∈ J := by
  have h1 : (1 : MvPolynomial τ Qbar) ∈ vanishingIdeal Qbar (zeroLocus Qbar J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨p, hp, hNonzero⟩ := h x
    exact absurd (by simpa using hx p hp) hNonzero
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  simpa using hn

theorem almost_all_no_bounded_factorization (χ : MvPolynomial σ Qbar) (hχ : Irreducible χ) (a : ℕ) :
    ForAlmostAllResiduePrimes fun V => 1 ≤ a → a < χ.totalDegree → ∀ g h : MvPolynomial σ (ResidueField6 V), g.totalDegree ≤ a →
      h.totalDegree ≤ χ.totalDegree - a → g * h ≠ reducePoly V χ := by
  by_cases hA : 1 ≤ a ∧ a < χ.totalDegree
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hA⟩
  obtain ⟨haMax, hBound⟩ := hA
  set S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) a).toFinset with hS
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) (χ.totalDegree - a)).toFinset with hT
  have hSd : ∀ m ∈ S, m.degree ≤ a := fun m hm => by simpa [hS] using hm
  have hDegLe : ∀ m ∈ T, m.degree ≤ χ.totalDegree - a := fun m hm => by simpa [hT] using hm
  set E : MvPolynomial σ (MvPolynomial (S ⊕ T) Qbar) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) Qbar)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) Qbar)) - map C χ with hE
  have h1 : (1 : MvPolynomial (S ⊕ T) Qbar) ∈ Ideal.span (Set.range fun m : E.support => E.coeff m) := by
    apply almost_all_no_common_zero
    intro x
    by_contra hNonzero
    simp only [not_exists, not_and, not_not] at hNonzero
    have h0 : map (eval x) E = 0 := by
      ext m
      rw [coeff_map, show (0 : MvPolynomial σ Qbar).coeff m = 0 by simp]
      by_cases hm : m ∈ E.support
      · exact hNonzero (E.coeff m) (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
      · rw [notMem_support_iff.1 hm, map_zero]
    rw [hE, map_eval_factor_equations] at h0
    have hgh := sub_eq_zero.1 h0
    have hAux := factor_total_degree_le hgh hχ.ne_zero rfl haMax hBound (total_degree_sum_monomials_le a S hSd _)
      (total_degree_sum_monomials_le _ T hDegLe _)
    rcases hχ.isUnit_or_isUnit hgh.symm with hu | hu
    · exact hAux.1 hu
    · exact hAux.2 hu
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  obtain ⟨M, hM, hMp⟩ := ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs χ) (ForAlmostAllResiduePrimes.all (fun i : E.support => ForAlmostAllResiduePrimes.has_integral_coeffs (c i)))
  refine ⟨M, hM, fun p hp hNotDvd23 V hV _ _ g h hg hh hgh => ?_⟩
  obtain ⟨hSpanMem5, hcMem11⟩ := hMp p hp hNotDvd23 V hV
  obtain ⟨normPoly, hMapEq60, hSecondCont⟩ := reduce_integral_polynomial_eq V χ hSpanMem5
  choose coeffWeights hc1 hRepr10 using fun i => reduce_integral_polynomial_eq V (c i) (hcMem11 i)
  set genericPoly : MvPolynomial σ (MvPolynomial (S ⊕ T) V) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) V)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) V)) - map C normPoly with hExtra
  have hMapEq : map (map V.subtype) genericPoly = E := by
    rw [hExtra, map_factor_equations, hMapEq60]
  have hSumOne4 : ∑ i, coeffWeights i * genericPoly.coeff i = 1 := by
    apply MvPolynomial.map_injective (f := V.subtype) Subtype.val_injective
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc1, ← coeff_map, hMapEq]
  set z : S ⊕ T → ResidueField6 V := Sum.elim (fun m => g.coeff m) (fun m => h.coeff m) with hz
  have hRepZero : ∀ i, eval z (map (IsLocalRing.residue V) (genericPoly.coeff i)) = 0 := by
    intro i
    rw [← coeff_map, ← coeff_map, hExtra, map_factor_equations, hSecondCont, map_eval_factor_equations]
    have hg' : ∑ m : S, monomial (m : σ →₀ ℕ) (z (Sum.inl m)) = g :=
      sum_monomials_eq_of_support_subset S g fun m hm => by
        simpa [hS] using (degree_le_total_degree_of_mem_support4 g m hm).trans hg
    have hh' : ∑ m : T, monomial (m : σ →₀ ℕ) (z (Sum.inr m)) = h :=
      sum_monomials_eq_of_support_subset T h fun m hm => by
        simpa [hT] using (degree_le_total_degree_of_mem_support4 h m hm).trans hh
    rw [hg', hh', hgh, sub_self]
    simp
  have hfin := congrArg (fun P => eval z (map (IsLocalRing.residue V) P)) hSumOne4
  simp only [map_sum, map_mul, map_one, hRepZero, mul_zero, Finset.sum_const_zero] at hfin
  exact zero_ne_one hfin

theorem almost_all_irreducible_reduction {χ : MvPolynomial σ Qbar} (h : Irreducible χ) : ForAlmostAllResiduePrimes fun V => Irreducible (reducePoly V χ) := by
  have hChiNe : χ ≠ 0 := h.ne_zero
  have hDegPos : 1 ≤ χ.totalDegree := one_le_total_degree_of_not_is_unit hChiNe h.not_isUnit
  obtain ⟨m0, hm0, hm0Deg⟩ : ∃ m0 ∈ χ.support, m0.degree = χ.totalDegree := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt : ∀ m ∈ χ.support, m.degree ≤ χ.totalDegree - 1 := fun m hm => by
      have h1 := degree_le_total_degree_of_mem_support4 χ m hm
      have h2 := hno m hm
      omega
    have h3 : χ.totalDegree ≤ χ.totalDegree - 1 := by
      unfold totalDegree
      exact Finset.sup_le fun m hm => hlt m hm
    omega
  obtain ⟨M, hM, hMp⟩ := ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs χ) (ForAlmostAllResiduePrimes.has_integral_coeffs (C (χ.coeff m0)⁻¹ : MvPolynomial σ Qbar)))
    (ForAlmostAllResiduePrimes.all (fun a : Fin χ.totalDegree => almost_all_no_bounded_factorization χ h a))
  refine ⟨M, hM, fun p hp hNotDvd23 V hV => ?_⟩
  obtain ⟨⟨hSpanMem5, hinv⟩, hSpec⟩ := hMp p hp hNotDvd23 V hV
  obtain ⟨normPoly, hMapEq60, hSecondCont⟩ := reduce_integral_polynomial_eq V χ hSpanMem5
  have hValEq14 : ((normPoly.coeff m0 : V) : Qbar) = χ.coeff m0 := by rw [← hMapEq60, coeff_map]; rfl
  have hnz : χ.coeff m0 ≠ 0 := mem_support_iff.1 hm0
  have hi : (χ.coeff m0)⁻¹ ∈ V := by simpa using hinv 0
  have hu : IsUnit (normPoly.coeff m0) :=
    IsUnit.of_mul_eq_one (⟨(χ.coeff m0)⁻¹, hi⟩ : V) (Subtype.ext (by simp [hValEq14, hnz]))
  have hc0 : (reducePoly V χ).coeff m0 ≠ 0 := by
    rw [← hSecondCont, coeff_map]
    exact (hu.map (IsLocalRing.residue V)).ne_zero
  have hNonzero : reducePoly V χ ≠ 0 := fun h0 => hc0 (by rw [h0]; simp)
  have hNegOne2 : χ.totalDegree ≤ (reducePoly V χ).totalDegree := hm0Deg ▸ le_totalDegree (mem_support_iff.2 hc0)
  have hle : (reducePoly V χ).totalDegree ≤ χ.totalDegree := by
    unfold reducePoly
    exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  refine ⟨fun hu' => ?_, fun g k hgk => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu').2
    omega
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by rintro rfl; exact hNonzero (by rw [hgk, zero_mul])
    have hkNe : k ≠ 0 := by rintro rfl; exact hNonzero (by rw [hgk, mul_zero])
    have hg1 := one_le_total_degree_of_not_is_unit hg0 hcon.1
    have hDegPos2 := one_le_total_degree_of_not_is_unit hkNe hcon.2
    have hs := totalDegree_mul_of_isDomain hg0 hkNe
    rw [← hgk] at hs
    exact hSpec ⟨g.totalDegree, by omega⟩ hg1 (show g.totalDegree < χ.totalDegree by omega) g k le_rfl
      (show k.totalDegree ≤ χ.totalDegree - g.totalDegree by omega) hgk.symm

variable {k : Type} [Field k] {n : ℕ}
structure GaussianRayAgreement (I : Ideal (MvPolynomial σ k)) (u : Fin n → MvPolynomial σ k) (θ Δ : MvPolynomial σ k) (N : ℕ) : Prop where
  out : ∃ χ : MvPolynomial (Option (Fin n)) k, Irreducible χ ∧ (optionEquivLeft k _ χ).Monic ∧ χ.degreeOf none = N ∧
    (∀ P, aeval (fun o => Option.elim o θ u) P ∈ I ↔ χ ∣ P) ∧ Δ - aeval (fun o => Option.elim o θ u) (pderiv none χ) ∈ I
  ne : Δ ∉ I
  int : ∀ i, ∃ ψ : MvPolynomial (Option (Fin n)) k, (optionEquivLeft k _ ψ).Monic ∧ aeval (fun o => Option.elim o (X i) u) ψ ∈ I
  rescaleUnit : ∀ i, ∃ Q : MvPolynomial (Option (Fin n)) k, Δ * X i - aeval (fun o => Option.elim o θ u) Q ∈ I
variable {I : Ideal (MvPolynomial σ k)} {u : Fin n → MvPolynomial σ k} {θ Δ : MvPolynomial σ k} {N : ℕ}
theorem pow_mul_mem_cancel (hr : ∀ a, Δ * a ∈ I → a ∈ I) (d : ℕ) (a : MvPolynomial σ k)
    (ha : Δ ^ d * a ∈ I) : a ∈ I := by
  induction d generalizing a with
  | zero => simpa using ha
  | succ d ih => exact hr a (ih (Δ * a) (by rwa [pow_succ, mul_assoc] at ha))
theorem exists_power_cleared_expression (h : GaussianRayAgreement I u θ Δ N) (f : MvPolynomial σ k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Option (Fin n)) k,
      Ideal.Quotient.mk I (Δ ^ d * f) = Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) Q) := by
  obtain ⟨χ, -, -, -, -, hD⟩ := h.out
  have hD' : Ideal.Quotient.mk I Δ =
      Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) (pderiv none χ)) :=
    Ideal.Quotient.eq.mpr hD
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨dp, P, hP⟩ := hp
    obtain ⟨dq, Q, hQ⟩ := hq
    refine ⟨dp + dq, pderiv none χ ^ dq * P + pderiv none χ ^ dp * Q, ?_⟩
    simp only [map_mul, map_pow, map_add] at hP hQ ⊢
    rw [← hD', ← hP, ← hQ]
    ring
  | mul_X p i hp =>
    obtain ⟨d, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := h.rescaleUnit i
    have hQ' := Ideal.Quotient.eq.mpr hQ
    refine ⟨d + 1, P * Q, ?_⟩
    simp only [map_mul, map_pow] at hP hQ' ⊢
    rw [← hP, ← hQ']
    ring
theorem GaussianRayAgreement.is_prime (h : GaussianRayAgreement I u θ Δ N) (hr : ∀ a, Δ * a ∈ I → a ∈ I) : I.IsPrime := by
  obtain ⟨χ, hirr, -, -, log_house_one_div_le, -⟩ := h.out
  have hp : Prime χ := irreducible_iff_prime.mp hirr
  refine Ideal.isPrime_iff.mpr ⟨fun htop => h.ne (by rw [htop]; exact Submodule.mem_top), ?_⟩
  intro x y hxy
  obtain ⟨d, P, hP⟩ := exists_power_cleared_expression h x
  obtain ⟨e, Q, hQ⟩ := exists_power_cleared_expression h y
  have hPQ : aeval (fun o => Option.elim o θ u) (P * Q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, ← hP, ← hQ,
      ← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    have hxy' : Δ ^ d * x * (Δ ^ e * y) = Δ ^ d * Δ ^ e * (x * y) := by ring
    rw [hxy']
    exact I.mul_mem_left _ hxy
  rcases hp.dvd_or_dvd ((log_house_one_div_le _).mp hPQ) with h1 | h1
  · left
    refine pow_mul_mem_cancel hr d x ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.Quotient.eq_zero_iff_mem]
    exact (log_house_one_div_le _).mpr h1
  · right
    refine pow_mul_mem_cancel hr e y ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hQ, Ideal.Quotient.eq_zero_iff_mem]
    exact (log_house_one_div_le _).mpr h1
theorem minpoly_over_integrally_closed {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (t : L) (ht : Algebra.adjoin K {t} = ⊤)
    (hInt11 : IsIntegral A t) (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : L)
    (hc : IsIntegral A c) : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hK : minpoly K t = (minpoly A t).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hInt11
  have hd : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) = Polynomial.aeval t (Polynomial.derivative (minpoly A t)) := by
    rw [hK, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hIntK : IsIntegral K t := hInt11.tower_top
  have htSep : IsSeparable K t := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hIntK)]
    intro h0
    apply hsep
    rw [← hd, h0, map_zero]
  have htop : IntermediateField.adjoin K {t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K {t} := by rw [ht]; exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin K {t} hx
  have h1 : Algebra.IsSeparable K (IntermediateField.adjoin K {t}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 htSep
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {t})
      (((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  have hmem : c ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {t})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hai : IsIntegral A a := adjoin_le_integralClosure hInt11 ha
    rw [Algebra.traceForm_apply]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) (hc.mul hai))
    exact Submodule.mem_one.2 ⟨r, hr⟩
  rw [traceForm_dualSubmodule_adjoin A K ht hInt11, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  have hNonzero : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) ≠ 0 := hd ▸ hsep
  rw [← hd, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNonzero, one_mul]
  exact hb

theorem option_equiv_left_apply {ι R : Type} [CommRing R] (P : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    cases i with
    | none =>
      simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.pderiv_X_self]
      ring
    | some j =>
      simp [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.pderiv_X_of_ne]
      ring

theorem aeval_injective_of_independent {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (s : Ω) (P : MvPolynomial (Option ι) k) :
    Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      MvPolynomial.aeval (fun o => Option.elim o s x) P := by
  have : ((Polynomial.aeval s : Polynomial (Algebra.adjoin k (Set.range x)) →ₐ[_] Ω).restrictScalars k).comp
      hx.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom =
      MvPolynomial.aeval (fun o => Option.elim o s x) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_none]
    | some i =>
      simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some,
        hx.algebraMap_aevalEquiv]
  exact DFunLike.congr_fun this P

theorem minpoly_map_of_integral {A K Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] (t : Ω) (hInt11 : IsIntegral A t)
    (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : Ω)
    (hcMem12 : c ∈ IntermediateField.adjoin K {t}) (hc : IsIntegral A c) :
    Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hIntK : IsIntegral K t := hInt11.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
    IntermediateField.adjoin.finiteDimensional hIntK
  have : IsScalarTower A (IntermediateField.adjoin K {t}) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : IntermediateField.adjoin K {t} →ₐ[A] Ω :=
    IsScalarTower.toAlgHom A (IntermediateField.adjoin K {t}) Ω
  have hf : Function.Injective f := fun a b h => (algebraMap (IntermediateField.adjoin K {t}) Ω).injective h
  let tg : IntermediateField.adjoin K {t} := IntermediateField.AdjoinSimple.gen K t
  have hfTg : f tg = t := rfl
  have hBelowFind : minpoly A tg = minpoly A t :=
    (minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K {t}) Ω).injective tg).symm
  have hIntTg : IsIntegral A tg := (isIntegral_algHom_iff f hf).1 hInt11
  have htop : Algebra.adjoin K {tg} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis hIntK).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  have hc' : IsIntegral A (⟨c, hcMem12⟩ : IntermediateField.adjoin K {t}) :=
    (isIntegral_algHom_iff f hf).1 hc
  have hSep14 : Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) ≠ 0 := by
    rw [hBelowFind]
    intro h0
    apply hsep
    have h1 := congrArg f h0
    rw [← Polynomial.aeval_algHom_apply, hfTg, map_zero] at h1
    exact h1
  have key := minpoly_over_integrally_closed tg htop hIntTg hSep14 ⟨c, hcMem12⟩ hc'
  have hMem4 : f (Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) * ⟨c, hcMem12⟩) ∈
      (Algebra.adjoin A {tg}).map f := Subalgebra.mem_map.2 ⟨_, key, rfl⟩
  rw [AlgHom.map_adjoin_singleton, map_mul, ← Polynomial.aeval_algHom_apply, hfTg, hBelowFind] at hMem4
  exact hMem4

theorem aeval_option_substitution {ι τ Ω : Type} [Field Ω] [Algebra k Ω] (y : τ → Ω)
    (θ : MvPolynomial τ k) (u : ι → MvPolynomial τ k) (P : MvPolynomial (Option ι) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun o : Option ι => aeval y (Option.elim o θ u)) =
      fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a)) := by
    funext o
    cases o <;> rfl
  rw [hf]

theorem option_equiv_left_rename_some7 {ι : Type} (P : MvPolynomial ι k) :
    optionEquivLeft k ι (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

open IntermediateField.algebraAdjoinAdjoin in
theorem relation_aeval_eq_zero (h : GaussianRayAgreement I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω]
    {y : σ → Ω} (hy : defectIdeal k y = I) (t : Ω) (ht : aeval y θ = t) (ub : Fin n → Ω)
    (hUpperBound7 : ∀ a, aeval y (u a) = ub a) :
    (IntermediateField.adjoin k (Set.range ub)).relfinrank
        (IntermediateField.adjoin k (Set.range y)) = N ∧
      ∀ c ∈ IntermediateField.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range y)) c →
        aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) := by
  obtain ⟨χ, hirr, hMonic54, hIndexWeightEq, log_house_one_div_le, hΔ⟩ := h.out
  have hI : ∀ P, P ∈ I ↔ aeval y P = 0 := fun P => by rw [← hy]; exact RingHom.mem_ker
  have hFunEq9 : (fun o : Option (Fin n) => Option.elim o (aeval y θ) (fun a => aeval y (u a))) =
      fun o => Option.elim o t ub := by
    funext o
    cases o with
    | none => exact ht
    | some a => exact hUpperBound7 a
  have hcomp : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o t ub) P := fun P => by
    rw [aeval_option_substitution, hFunEq9]
  have hRepZero : ∀ P, χ ∣ P → aeval (fun o => Option.elim o t ub) P = 0 := fun P hP => by
    rw [← hcomp]; exact (hI _).1 ((log_house_one_div_le P).2 hP)
  have hDeltaEq : aeval y Δ = aeval (fun o => Option.elim o t ub) (pderiv none χ) := by
    have := (hI _).1 hΔ
    rw [map_sub, sub_eq_zero, hcomp] at this
    exact this
  have hDeltaNe : aeval y Δ ≠ 0 := fun h0 => h.ne ((hI Δ).2 h0)
  have hNatDeg : (optionEquivLeft k (Fin n) χ).natDegree = N := by
    rw [natDegree_optionEquivLeft, hIndexWeightEq]
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have h1 : optionEquivLeft k (Fin n) χ = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hMonic54 (hNatDeg.trans h0)
      have h2 : χ = 1 := (optionEquivLeft k (Fin n)).injective (by rw [h1, map_one])
      exact hirr.not_isUnit (h2 ▸ isUnit_one)
    · exact h0
  have hx : AlgebraicIndependent k ub := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hQ : aeval (fun o => Option.elim o t ub) (rename some P) = 0 := by
      rw [aeval_rename]; exact hP
    have hdvd : χ ∣ rename some P := (log_house_one_div_le _).1 ((hI _).2 (by rw [hcomp]; exact hQ))
    have h3 := map_dvd (optionEquivLeft k (Fin n)) hdvd
    rw [option_equiv_left_rename_some7] at h3
    have h4 := Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 hP0)
    rw [Polynomial.natDegree_C, hNatDeg] at h4
    omega
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range ub)) :=
    IsIntegrallyClosed.of_equiv hx.aevalEquiv.toRingEquiv
  have heqv : ∀ P, hx.mvPolynomialOptionEquivPolynomialAdjoin P =
      (optionEquivLeft k (Fin n) P).map
        (hx.aevalEquiv : MvPolynomial (Fin n) k →+* Algebra.adjoin k (Set.range ub)) :=
    fun P => rfl
  have homogeneousEvaluation : ∀ (s : Ω) P, Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      aeval (fun o => Option.elim o s ub) P := aeval_injective_of_independent ub hx
  have hMonic : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).Monic := by
    rw [heqv]; exact hMonic54.map _
  have hIrred : Irreducible (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) :=
    (MulEquiv.irreducible_iff hx.mvPolynomialOptionEquivPolynomialAdjoin.toMulEquiv).2 hirr
  have hAevalZero : Polynomial.aeval t (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) = 0 := by
    rw [homogeneousEvaluation]; exact hRepZero χ dvd_rfl
  have hInt11 : IsIntegral (Algebra.adjoin k (Set.range ub)) t :=
    ⟨_, hMonic, by rw [← Polynomial.aeval_def]; exact hAevalZero⟩
  have hNatDegEq2 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).natDegree = N := by
    rw [heqv, Polynomial.natDegree_map_eq_of_injective hx.aevalEquiv.injective, hNatDeg]
  have hMinpoly : minpoly (IntermediateField.adjoin k (Set.range ub)) t =
      (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).map
        (algebraMap (Algebra.adjoin k (Set.range ub)) (IntermediateField.adjoin k (Set.range ub))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (hMonic.map _)).symm
    · exact (hMonic.irreducible_iff_irreducible_map_fraction_map).1 hIrred
    · rw [Polynomial.aeval_map_algebraMap]; exact hAevalZero
  have hMinpoly2 : minpoly (Algebra.adjoin k (Set.range ub)) t =
      hx.mvPolynomialOptionEquivPolynomialAdjoin χ := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin k (Set.range ub)) hInt11
    rw [hMinpoly] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective (Algebra.adjoin k (Set.range ub))
      (IntermediateField.adjoin k (Set.range ub))) this).symm
  have hDeriv33 : Polynomial.aeval t (Polynomial.derivative
      (minpoly (Algebra.adjoin k (Set.range ub)) t)) = aeval y Δ := by
    rw [hMinpoly2, heqv, Polynomial.derivative_map, ← option_equiv_left_apply, ← heqv, homogeneousEvaluation, hDeltaEq]
  have hAlgMem : ∀ P, aeval y P ∈ Algebra.adjoin k (Set.range y) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have hFieldMem : ∀ P, aeval y P ∈ IntermediateField.adjoin k (Set.range y) := fun P =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (hAlgMem P)
  have hAdjoinLe : IntermediateField.adjoin k (Set.range ub) ≤ IntermediateField.adjoin k (Set.range y) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; rw [← hUpperBound7]; exact hFieldMem (u a))
  have hAevalMem3 : ∀ P : MvPolynomial (Option (Fin n)) k, aeval (fun o => Option.elim o t ub) P ∈
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    intro P
    have hle : Algebra.adjoin k (Set.range (fun o : Option (Fin n) => Option.elim o t ub)) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars
          k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.mem_adjoin_simple_self _ t
      | some a =>
        exact IntermediateField.algebraMap_mem _
          (⟨ub a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : IntermediateField.adjoin k (Set.range ub))
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have hAdjoinLe2 : IntermediateField.adjoin k (Set.range y) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, hQ⟩ := h.rescaleUnit i
    have hQ' := (hI _).1 hQ
    rw [map_sub, map_mul, aeval_X, sub_eq_zero, hcomp] at hQ'
    have hyi : y i = aeval (fun o => Option.elim o t ub) Q / aeval y Δ := by
      rw [← hQ', mul_div_cancel_left₀ _ hDeltaNe]
    show y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}
    rw [hyi]
    exact div_mem (hAevalMem3 Q) (by rw [hDeltaEq]; exact hAevalMem3 _)
  have hExtendEq : IntermediateField.extendScalars hAdjoinLe =
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    apply le_antisymm
    · intro x hx'
      exact hAdjoinLe2 ((IntermediateField.mem_extendScalars hAdjoinLe).1 hx')
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← ht]
      exact hFieldMem θ
  constructor
  · rw [IntermediateField.relfinrank_eq_finrank_of_le hAdjoinLe, hExtendEq,
      IntermediateField.adjoin.finrank hInt11.tower_top, hMinpoly, hMonic.natDegree_map, hNatDegEq2]
  · intro c hc hint
    have hcMem4 : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} :=
      hAdjoinLe2 hc
    have hyi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range ub)) (y i) := by
      intro i
      obtain ⟨ψ, hPsiMem19, hψ⟩ := h.int i
      refine ⟨hx.mvPolynomialOptionEquivPolynomialAdjoin ψ, ?_, ?_⟩
      · rw [heqv]; exact hPsiMem19.map _
      · rw [← Polynomial.aeval_def, homogeneousEvaluation]
        have h5 := (hI _).1 hψ
        rw [aeval_option_substitution, aeval_X] at h5
        have hFunEq : (fun o : Option (Fin n) => Option.elim o (y i) (fun a => aeval y (u a))) =
            fun o => Option.elim o (y i) ub := by
          funext o
          cases o with
          | none => rfl
          | some a => exact hUpperBound7 a
        rw [hFunEq] at h5
        exact h5
    have hBint : ∀ b ∈ Algebra.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range ub)) b := by
      intro b hb
      have hle : Algebra.adjoin k (Set.range y) ≤
          (integralClosure (Algebra.adjoin k (Set.range ub)) Ω).restrictScalars k := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyi i
      exact hle hb
    have hAB : Algebra.adjoin k (Set.range ub) ≤ Algebra.adjoin k (Set.range y) :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; rw [← hUpperBound7]; exact hAlgMem (u a))
    let _ : Algebra (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      (Subalgebra.inclusion hAB).toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      ⟨fun b => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range ub))
        (Algebra.adjoin k (Set.range y)) Ω) (fun a b h => Subtype.val_injective h)).1
          (hBint b b.2)⟩
    have hIntC2 : IsIntegral (Algebra.adjoin k (Set.range ub)) c := isIntegral_trans c hint
    have key := minpoly_map_of_integral (K := IntermediateField.adjoin k (Set.range ub)) t hInt11
      (by rw [hDeriv33]; exact hDeltaNe) c hcMem4 hIntC2
    rw [hDeriv33] at key
    have hAdjoinLe3 : (Algebra.adjoin (Algebra.adjoin k (Set.range ub)) {t}).restrictScalars k ≤
        Algebra.adjoin k (Set.range y) := by
      rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | rfl)
      · rw [← hUpperBound7]; exact hAlgMem (u a)
      · rw [← ht]; exact hAlgMem θ
    exact hAdjoinLe3 key

theorem GaussianRayAgreement.discriminantBound5 (h : GaussianRayAgreement I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y : σ → Ω} (hy : defectIdeal k y = I) :
    (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) = N ∧
    ∀ c ∈ adjoin k (Set.range y), IsIntegral (Algebra.adjoin k (Set.range y)) c →
      aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) :=
  relation_aeval_eq_zero h hy _ rfl _ (fun _ => rfl)
theorem aeval_mem_valuation_subring26 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x : ι → Ω) (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on
  next a => simpa using hk a
  next p q hp hq => simpa using add_mem hp hq
  next p i hp => simpa using mul_mem hp (hx i)

theorem valuation_aeval_sub_le5 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x x' : ι → Ω) (hx : ∀ i, x i ∈ O) (hx' : ∀ i, x' i ∈ O)
    (hd : ∀ i, O.valuation (x' i - x i) < 1) (P : MvPolynomial ι k) :
    O.valuation (aeval x' P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq =>
    have e : aeval x' (p + q) - aeval x (p + q) = (aeval x' p - aeval x p) + (aeval x' q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  next p i hp =>
    have e : aeval x' (p * X i) - aeval x (p * X i) =
        (aeval x' p - aeval x p) * x' i + aeval x p * (x' i - x i) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    have h1 : O.valuation ((aeval x' p - aeval x p) * x' i) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hx' i))) hp
    have h2 : O.valuation (aeval x p * (x' i - x i)) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (aeval_mem_valuation_subring26 O hk x hx p))) (hd i)
    exact Valuation.map_add_lt _ h1 h2

theorem valuation_aeval_difference_bound {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (U : ι → Ω) (hU : ∀ i, U i ∈ O) (s s' : Ω) (hs : s ∈ O)
    (hs' : s' ∈ O) (P : MvPolynomial (Option ι) k) : ∃ e ∈ O,
    aeval (fun o => Option.elim o s' U) P - aeval (fun o => Option.elim o s U) P -
      (s' - s) * aeval (fun o => Option.elim o s U) (pderiv none P) = (s' - s) ^ 2 * e := by
  have hW : ∀ o : Option ι, Option.elim o s U ∈ O := fun o => by cases o <;> simp [hs, hU]
  induction P using MvPolynomial.induction_on
  next a =>
    exact ⟨0, zero_mem O, by simp⟩
  next p q hp hq =>
    obtain ⟨e1, he1, h1⟩ := hp
    obtain ⟨e2, he2Mem, h2⟩ := hq
    refine ⟨e1 + e2, add_mem he1 he2Mem, ?_⟩
    simp only [map_add]
    linear_combination h1 + h2
  next p j hp =>
    obtain ⟨e, he, h⟩ := hp
    cases j with
    | none =>
      refine ⟨aeval (fun o => Option.elim o s U) (pderiv none p) + e * s',
        add_mem (aeval_mem_valuation_subring26 O hk _ hW _) (mul_mem he hs'), ?_⟩
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, aeval_X, map_one,
        Option.elim_none]
      linear_combination s' * h
    | some i =>
      refine ⟨e * U i, mul_mem he (hU i), ?_⟩
      have h0 : pderiv (none : Option ι) (X (some i) : MvPolynomial (Option ι) k) = 0 :=
        pderiv_X_of_ne (Option.some_ne_none i)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h0, map_zero, Option.elim_some, Option.elim_none]
      linear_combination U i * h
theorem GaussianRayAgreement.eq_of_valuation_sub_lt_one (h : GaussianRayAgreement I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y y' : σ → Ω} (hy : I ≤ defectIdeal k y)
    (hy' : I ≤ defectIdeal k y') (hu : ∀ a, aeval y' (u a) = aeval y (u a)) {O : ValuationSubring Ω} {D} (hc : IsValuationCenter O y D) (hD : Δ ∉ D)
    (hn : ∀ i, O.valuation (y' i - y i) < 1) : y' = y := by
  obtain ⟨hk, hMemO15, hD'⟩ := hc
  obtain ⟨χ, -, -, -, hχ, hΔ⟩ := h.out
  have hyMem : ∀ i, y' i ∈ O := fun i => by
    have := add_mem (hMemO15 i) ((O.valuation_le_one_iff _).mp (hn i).le)
    simpa using this
  have comp : ∀ (x : σ → Ω) (P : MvPolynomial (Option (Fin n)) k),
      aeval x (aeval (fun o => Option.elim o θ u) P) =
        aeval (fun o => Option.elim o (aeval x θ) (fun a => aeval x (u a))) P := by
    intro x P
    rw [show (fun o : Option (Fin n) => Option.elim o (aeval x θ) (fun a => aeval x (u a))) =
      fun o => aeval x (Option.elim o θ u) from by funext o; cases o <;> rfl]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ker : ∀ x : σ → Ω, I ≤ defectIdeal k x → ∀ P ∈ I, aeval x P = 0 := fun x hx P hP => RingHom.mem_ker.mp (hx hP)
  have h0 : aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) χ = 0 := by
    rw [← comp]; exact ker y hy _ ((hχ χ).mpr dvd_rfl)
  have hAevalZero2 : aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) χ = 0 := by
    have := comp y' χ
    simp only [hu] at this
    rw [← this]; exact ker y' hy' _ ((hχ χ).mpr dvd_rfl)
  have hd : aeval y Δ = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    rw [← comp]; have := ker y hy _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hd' : aeval y' Δ = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    have e := comp y' (pderiv none χ)
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hv1 : O.valuation (aeval y Δ) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (aeval_mem_valuation_subring26 O hk y hMemO15 Δ))
      (not_lt.mp fun hlt => hD ((hD' Δ).mpr hlt))
  have hδ : O.valuation (aeval y' θ - aeval y θ) < 1 := valuation_aeval_sub_le5 O hk y y' hMemO15 hyMem hn θ
  obtain ⟨e, heMem, he⟩ := valuation_aeval_difference_bound O hk (fun a => aeval y (u a))
    (fun a => aeval_mem_valuation_subring26 O hk y hMemO15 (u a)) (aeval y θ) (aeval y' θ)
    (aeval_mem_valuation_subring26 O hk y hMemO15 θ) (aeval_mem_valuation_subring26 O hk y' hyMem θ) χ
  rw [h0, hAevalZero2, ← hd] at he
  have hThetaEq : aeval y' θ = aeval y θ := by
    by_contra hNonzero
    have hne' : aeval y' θ - aeval y θ ≠ 0 := sub_ne_zero.mpr hNonzero
    have hb : aeval y Δ = -((aeval y' θ - aeval y θ) * e) := by
      apply mul_left_cancel₀ hne'
      linear_combination -he
    rw [hb, Valuation.map_neg, Valuation.map_mul] at hv1
    have : O.valuation (aeval y' θ - aeval y θ) * O.valuation e < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr heMem)) hδ
    rw [hv1] at this
    exact lt_irrefl _ this
  have hDeltaEq2 : aeval y' Δ = aeval y Δ := by rw [hd', hd, hThetaEq]
  have hDeltaNe3 : aeval y Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  funext i
  obtain ⟨Q, hQ⟩ := h.rescaleUnit i
  have e1 : aeval y Δ * y i = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) Q := by
    rw [← comp]; have := ker y hy _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  have e2 : aeval y' Δ * y' i = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) Q := by
    have e := comp y' Q
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  rw [hDeltaEq2, hThetaEq, ← e1] at e2
  exact mul_left_cancel₀ hDeltaNe3 e2
theorem option_equiv_left_map3 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (map f P) = Polynomial.map (map f) (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem option_equiv_left_coeff2 {R τ : Type} [CommRing R] (P : MvPolynomial (Option τ) R) :
    optionEquivLeft R τ (pderiv none P) = Polynomial.derivative (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    cases o <;> simp [pderiv_X] <;> ring

theorem scalar_reduction_zero (V : ValuationSubring Qbar) : residueOf V 0 = 0 := by
  unfold residueOf; rw [dif_pos V.zero_mem]; exact map_zero _

theorem polynomial_reduction_coeff (V : ValuationSubring Qbar) {ι : Type} (P : MvPolynomial ι Qbar) (m : ι →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, scalar_reduction_zero]

theorem reduction_map_subtype_eq (V : ValuationSubring Qbar) {ι : Type} (P : MvPolynomial ι V) :
    reducePoly V (map (algebraMap V Qbar) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [polynomial_reduction_coeff, coeff_map, coeff_map]
  unfold residueOf
  have hm : (algebraMap V Qbar) (P.coeff m) ∈ V := (P.coeff m).2
  rw [dif_pos hm]
  rfl

theorem exists_lift_of_integral_coeffs2 (V : ValuationSubring Qbar) {ι : Type} {P : MvPolynomial ι Qbar} (h : HasIntegralCoeffs4 V P) :
    ∃ P' : MvPolynomial ι V, map (algebraMap V Qbar) P' = P := by
  have : P ∈ Set.range (map (algebraMap V Qbar) : MvPolynomial ι V →+* _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩
  exact this

theorem map_residue_algebra_injective (V : ValuationSubring Qbar) (ι : Type) :
    Function.Injective (map (algebraMap V Qbar) : MvPolynomial ι V →+* MvPolynomial ι Qbar) :=
  map_injective _ Subtype.val_injective

theorem reduced_ideal_mem_of_lift (V : ValuationSubring Qbar) {ι : Type} (J : Ideal (MvPolynomial ι Qbar)) :
    reducedIdeal V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (algebraMap V Qbar)) J) := by
  unfold reducedIdeal
  rw [Ideal.map]
  congr 1
  ext x
  constructor
  · rintro ⟨P, ⟨hI, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := exists_lift_of_integral_coeffs2 V hV
    exact ⟨P', hI, (reduction_map_subtype_eq V P').symm⟩
  · rintro ⟨P', hP', rfl⟩
    exact ⟨map (algebraMap V Qbar) P', ⟨hP', fun m => by rw [coeff_map]; exact (P'.coeff m).2⟩,
      reduction_map_subtype_eq V P'⟩

theorem reduced_ideal_map_le (V : ValuationSubring Qbar) {ι : Type} (J : Ideal (MvPolynomial ι Qbar))
    (x : MvPolynomial ι (ResidueField6 V)) :
    x ∈ reducedIdeal V J ↔ ∃ j : MvPolynomial ι V, map (algebraMap V Qbar) j ∈ J ∧ map (IsLocalRing.residue V) j = x := by
  rw [reduced_ideal_mem_of_lift, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  rfl

theorem map_injective_of_injective3 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {c P : MvPolynomial (Option τ) R} (hc : (optionEquivLeft R τ c).Monic) (h : map f c ∣ map f P) : c ∣ P := by
  rw [← map_dvd_iff (optionEquivLeft R τ), ← Polynomial.modByMonic_eq_zero_iff_dvd hc]
  apply Polynomial.map_injective (map f) (map_injective f hf)
  rw [Polynomial.map_modByMonic _ hc, Polynomial.map_zero, ← option_equiv_left_map3, ← option_equiv_left_map3,
    Polynomial.modByMonic_eq_zero_iff_dvd, map_dvd_iff]
  · exact h
  · rw [option_equiv_left_map3]; exact hc.map _

theorem reduced_ideal_map_eq (V : ValuationSubring Qbar) {ι : Type} (J : Ideal (MvPolynomial ι Qbar))
    (j : MvPolynomial ι V) (h : map (algebraMap V Qbar) j ∈ J) : map (IsLocalRing.residue V) j ∈ reducedIdeal V J :=
  (reduced_ideal_map_le V J _).mpr ⟨j, h, rfl⟩

theorem map_polynomial_substitution {R S τ : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (t : MvPolynomial τ R) (w : Fin n → MvPolynomial τ R) (P : MvPolynomial (Option (Fin n)) R) :
    aeval (fun o => Option.elim o (map f t) fun a => map f (w a)) (map f P) =
      map f (aeval (fun o => Option.elim o t w) P) := by
  have hFunEq9 : (fun o : Option (Fin n) => Option.elim o (map f t) fun a => map f (w a)) =
      fun o => map f (Option.elim o t w) := by
    funext o; cases o <;> rfl
  rw [hFunEq9, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem option_degree_map_of_injective {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {P : MvPolynomial (Option τ) R} (h : (optionEquivLeft S τ (map f P)).Monic) : (optionEquivLeft R τ P).Monic := by
  rw [option_equiv_left_map3] at h
  exact Polynomial.monic_of_injective (map_injective f hf) h

theorem substitution_mem_ideal {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (e : ι → MvPolynomial τ R)
    (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J) (k : ℕ) : D ^ k - aeval e (d ^ k) ∈ J := by
  rw [map_pow]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow D (aeval e d) k
  rw [hc]
  exact J.mul_mem_right _ hD

theorem substitution_mem_of_comap {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (C0 : Ideal (MvPolynomial ι R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (b1 b2 : MvPolynomial τ R) (h1 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * b1 - aeval e q ∈ J)
    (h2 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * b2 - aeval e q ∈ J) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * (b1 + b2) - aeval e q ∈ J := by
  obtain ⟨correctionMatrix, hBounded, hqLower, h1⟩ := h1
  obtain ⟨M2, hScalars, hTwoLe, h2⟩ := h2
  have p1 := substitution_mem_ideal J e D d hD correctionMatrix
  have p2 := substitution_mem_ideal J e D d hD M2
  refine ⟨correctionMatrix + M2, d ^ M2 * hBounded + d ^ correctionMatrix * hScalars, C0.add_mem (C0.mul_mem_left _ hqLower) (C0.mul_mem_left _ hTwoLe), ?_⟩
  have hx : D ^ (correctionMatrix + M2) * (b1 + b2) - aeval e (d ^ M2 * hBounded + d ^ correctionMatrix * hScalars) =
      D ^ M2 * (D ^ correctionMatrix * b1 - aeval e hBounded) + (D ^ M2 - aeval e (d ^ M2)) * aeval e hBounded +
        (D ^ correctionMatrix * (D ^ M2 * b2 - aeval e hScalars) + (D ^ correctionMatrix - aeval e (d ^ correctionMatrix)) * aeval e hScalars) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hx]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_right _ p2))
    (J.add_mem (J.mul_mem_left _ h2) (J.mul_mem_right _ p1))

theorem substitution_ideal_le {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (b : MvPolynomial τ R) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ (⊤ : Ideal (MvPolynomial ι R)) ∧ D ^ M * b - aeval e q ∈ J := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, trivial, by simp [algebraMap_eq]⟩
  | add p q hp hq => exact substitution_mem_of_comap J ⊤ e D d hD p q hp hq
  | mul_X p i hp =>
    obtain ⟨M, q, -, h⟩ := hp
    refine ⟨M + 1, q * Q i, trivial, ?_⟩
    have hx : D ^ (M + 1) * (p * X i) - aeval e (q * Q i) =
        (D ^ M * p) * (D * X i - aeval e (Q i)) + aeval e (Q i) * (D ^ M * p - aeval e q) := by
      rw [map_mul]; ring
    rw [hx]
    exact J.add_mem (J.mul_mem_left _ (hQ i)) (J.mul_mem_left _ h)

theorem substitution_ideal_eq {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (a : Ideal R) (b : MvPolynomial τ R)
    (hb : b ∈ Ideal.map (C : R →+* MvPolynomial τ R) a) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J := by
  have hc := mem_map_C_iff.mp hb
  rw [as_sum b]
  refine Finset.sum_induction _ (fun b => ∃ (M : ℕ) (q : MvPolynomial ι R),
      q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J)
    (fun x y hx hy => substitution_mem_of_comap J _ e D d hD x y hx hy) ⟨0, 0, Ideal.zero_mem _, by simp⟩ ?_
  intro m _
  obtain ⟨M, r, -, h⟩ := substitution_ideal_le J e D d hD Q hQ (monomial m 1)
  refine ⟨M, C (b.coeff m) * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc m)), ?_⟩
  have hx : D ^ M * monomial m (b.coeff m) - aeval e (C (b.coeff m) * r) =
      C (b.coeff m) * (D ^ M * monomial m 1 - aeval e r) := by
    rw [map_mul, aeval_C, algebraMap_eq, ← mul_one (b.coeff m), ← C_mul_monomial, mul_one]; ring
  rw [hx]
  exact J.mul_mem_left _ h

theorem option_polynomial_monic_criterion {K τ : Type} [Field K] (c : MvPolynomial (Option τ) K) (hc : (optionEquivLeft K τ c).Monic)
    (hu : ¬ IsUnit c) (hN : ∀ p : ℕ, p.Prime → (p : K) = 0 → c.degreeOf none < p) : ¬ c ∣ pderiv none c := by
  intro hd
  rw [← map_dvd_iff (optionEquivLeft K τ), option_equiv_left_coeff2] at hd
  set F := optionEquivLeft K τ c with hF
  have hIndexWeightEq : F.natDegree = c.degreeOf none := natDegree_optionEquivLeft _ _
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · apply hu
    have h1 : F = 1 := hc.natDegree_eq_zero.mp h0
    have : c = 1 := (optionEquivLeft K τ).injective (by rw [← hF, h1, map_one])
    rw [this]; exact isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.natDegree = k + 1 := ⟨F.natDegree - 1, by omega⟩
  have hK : ((k + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      have h2 := hN _ hp (ringChar.Nat.cast_ringChar)
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      rw [hp] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
  have hDeriv33 : Polynomial.derivative F ≠ 0 := by
    intro h0
    have := congrArg (fun g => Polynomial.coeff g k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [← hk, hc.coeff_natDegree, one_mul] at this
    apply hK
    have h2 : ((k : MvPolynomial τ K) + 1) = C (((k + 1 : ℕ) : K)) := by simp
    rw [h2] at this
    exact (C_eq_zero).mp this
  have h1 := Polynomial.natDegree_le_of_dvd hd hDeriv33
  have h2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
  omega

theorem GaussianRayAgreement.reduce2 {I : Ideal (MvPolynomial σ Qbar)} {u : Fin n → _} {θ Δ} (h : GaussianRayAgreement I u θ Δ N) :
    ForAlmostAllResiduePrimes fun V => GaussianRayAgreement (reducedIdeal V I) (fun a => reducePoly V (u a)) (reducePoly V θ) (reducePoly V Δ) N := by
  obtain ⟨χ, hirr, hMonic54, hIndexWeightEq, hiff, hΔ⟩ := h.out
  choose ψ hPsiMem19 hψ using h.int
  choose Q hQ using h.rescaleUnit
  have key := ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs χ) (ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs θ) (ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.has_integral_coeffs Δ)
    (ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.all (q := fun a V => HasIntegralCoeffs4 V (u a)) fun a => ForAlmostAllResiduePrimes.has_integral_coeffs (u a))
    (ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.all (q := fun i V => HasIntegralCoeffs4 V (ψ i)) fun i => ForAlmostAllResiduePrimes.has_integral_coeffs (ψ i))
    (ForAlmostAllResiduePrimes.and10 (ForAlmostAllResiduePrimes.all (q := fun i V => HasIntegralCoeffs4 V (Q i)) fun i => ForAlmostAllResiduePrimes.has_integral_coeffs (Q i))
    (ForAlmostAllResiduePrimes.and10 (almost_all_irreducible_reduction hirr) (ForAlmostAllResiduePrimes.and10 (almost_all_reduce_not_mem h.ne) (ForAlmostAllResiduePrimes.hundred_le_lam N))))))))
  obtain ⟨m, hm, hk⟩ := key
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨hSpanMem5, hBound2, hDeltaNe2, huV, hMemV, hImageLe2, hIrreducible, ⟨-, hNonzero⟩, hBackOrbit⟩ := hk p hp hMapMonic4 V hV
  obtain ⟨χ', rfl⟩ := exists_lift_of_integral_coeffs2 V hSpanMem5
  obtain ⟨θ', rfl⟩ := exists_lift_of_integral_coeffs2 V hBound2
  obtain ⟨Δ', rfl⟩ := exists_lift_of_integral_coeffs2 V hDeltaNe2
  choose u' hu' using fun a => exists_lift_of_integral_coeffs2 V (huV a)
  choose ψ' hψ' using fun i => exists_lift_of_integral_coeffs2 V (hMemV i)
  choose Q' hQ' using fun i => exists_lift_of_integral_coeffs2 V (hImageLe2 i)
  obtain rfl : u = fun a => map (algebraMap V Qbar) (u' a) := funext fun a => (hu' a).symm
  obtain rfl : ψ = fun i => map (algebraMap V Qbar) (ψ' i) := funext fun i => (hψ' i).symm
  obtain rfl : Q = fun i => map (algebraMap V Qbar) (Q' i) := funext fun i => (hQ' i).symm
  simp only [reduction_map_subtype_eq] at hIrreducible hNonzero ⊢
  have hinj := map_residue_algebra_injective V
  have hMonMap := option_degree_map_of_injective _ Subtype.val_injective hMonic54
  have hResMonic : (optionEquivLeft (ResidueField6 V) (Fin n) (map (IsLocalRing.residue V) χ')).Monic := by
    rw [option_equiv_left_map3]; exact hMonMap.map _
  have hResDegree : degreeOf none (map (IsLocalRing.residue V) χ') = N := by
    rw [← natDegree_optionEquivLeft, option_equiv_left_map3, hMonMap.natDegree_map, natDegree_optionEquivLeft]
    rw [← natDegree_optionEquivLeft, option_equiv_left_map3, hMonMap.natDegree_map, natDegree_optionEquivLeft] at hIndexWeightEq
    exact hIndexWeightEq
  set J' := Ideal.comap (map (algebraMap V Qbar) : MvPolynomial σ V →+* _) I with hJ'
  set e' : Option (Fin n) → MvPolynomial σ V := fun o => Option.elim o θ' u' with hOneLeE4
  have hD : Δ' - aeval e' (pderiv none χ') ∈ J' := by
    rw [Ideal.mem_comap, map_sub, ← map_polynomial_substitution, ← pderiv_map]; exact hΔ
  have hRel27 : ∀ i, Δ' * X i - aeval e' (Q' i) ∈ J' := by
    intro i
    rw [Ideal.mem_comap, map_sub, map_mul, map_X, ← map_polynomial_substitution]; exact hQ i
  refine ⟨⟨map (IsLocalRing.residue V) χ', hIrreducible, hResMonic, hResDegree, ?_, ?_⟩, hNonzero, ?_, ?_⟩
  · intro hHyp
    constructor
    · intro hmem
      obtain ⟨P', rfl⟩ := map_surjective _ IsLocalRing.residue_surjective hHyp
      rw [map_polynomial_substitution, reduced_ideal_map_le] at hmem
      obtain ⟨j, hjMem, hj⟩ := hmem
      have hE : aeval e' P' - j ∈ Ideal.map (C : V →+* MvPolynomial σ V) (RingHom.ker (IsLocalRing.residue V)) := by
        rw [← ker_map, RingHom.mem_ker, map_sub, hj, sub_self]
      obtain ⟨M, q, hq, hMq⟩ := substitution_ideal_eq J' e' Δ' (pderiv none χ') hD Q' hRel27 _ _ hE
      have hDerivPow := substitution_mem_ideal J' e' Δ' (pderiv none χ') hD M
      have hjMemJ : j ∈ J' := hjMem
      have hDiffMem : aeval e' (pderiv none χ' ^ M * P' - q) ∈ J' := by
        have hx : aeval e' (pderiv none χ' ^ M * P' - q) =
            -((Δ' ^ M - aeval e' (pderiv none χ' ^ M)) * aeval e' P') + (Δ' ^ M * (aeval e' P' - j) - aeval e' q)
              + Δ' ^ M * j := by
          rw [map_sub, map_mul]; ring
        rw [hx]
        exact J'.add_mem (J'.add_mem (J'.neg_mem (J'.mul_mem_right _ hDerivPow)) hMq) (J'.mul_mem_left _ hjMemJ)
      have hDvd32 : map (algebraMap V Qbar) χ' ∣ map (algebraMap V Qbar) (pderiv none χ' ^ M * P' - q) := by
        rw [← hiff, map_polynomial_substitution]; exact hDiffMem
      have hResDvd := map_dvd (map (IsLocalRing.residue V))
        (map_injective_of_injective3 _ Subtype.val_injective hMonMap hDvd32)
      have hNeBot9 : map (IsLocalRing.residue V) q = 0 := by
        rw [← RingHom.mem_ker, ker_map]; exact hq
      rw [map_sub, hNeBot9, sub_zero, map_mul, map_pow, ← pderiv_map] at hResDvd
      have hpr := hIrreducible.prime
      rcases hpr.dvd_or_dvd hResDvd with h1 | h1
      · exfalso
        refine option_polynomial_monic_criterion _ hResMonic hIrreducible.not_isUnit ?_ (hpr.dvd_of_dvd_pow h1)
        rw [hResDegree]; exact hBackOrbit
      · exact h1
    · rintro ⟨G, rfl⟩
      rw [map_mul]
      apply Ideal.mul_mem_right
      rw [map_polynomial_substitution]
      apply reduced_ideal_map_eq
      rw [← map_polynomial_substitution]
      exact (hiff _).mpr dvd_rfl
  · rw [pderiv_map, map_polynomial_substitution, ← map_sub]
    apply reduced_ideal_map_eq
    rw [map_sub, ← map_polynomial_substitution, ← pderiv_map]; exact hΔ
  · intro i
    refine ⟨map (IsLocalRing.residue V) (ψ' i), ?_, ?_⟩
    · rw [option_equiv_left_map3]; exact (option_degree_map_of_injective _ Subtype.val_injective (hPsiMem19 i)).map _
    · rw [← map_X (IsLocalRing.residue V) i, map_polynomial_substitution]
      apply reduced_ideal_map_eq
      rw [← map_polynomial_substitution, map_X]; exact hψ i
  · intro i
    refine ⟨map (IsLocalRing.residue V) (Q' i), ?_⟩
    rw [map_polynomial_substitution, ← map_X (IsLocalRing.residue V) i, ← map_mul, ← map_sub]
    apply reduced_ideal_map_eq
    rw [map_sub, map_mul, map_X, ← map_polynomial_substitution]; exact hQ i

theorem fraction_ring_adjoin_eq {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K] {f g : B} (h0 : f ≠ 0)
    (hf : ∀ c : K, IsIntegral B c → f • c ∈ (algebraMap B K).range ∧ g • c ∈ (algebraMap B K).range)
    (h : ∀ a, f ∣ g * a → f ∣ a) : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := hf c hc
  rw [Algebra.smul_def] at hb1 hb2
  have hinj := IsFractionRing.injective B K
  have key : g * b1 = f * b2 := by
    apply hinj
    rw [map_mul, map_mul, hb1, hb2]
    ring
  obtain ⟨a, ha⟩ := h b1 ⟨b2, key⟩
  refine ⟨a, ?_⟩
  have hFormNe : algebraMap B K f ≠ 0 := by
    intro h1
    exact h0 (hinj (by rw [h1, map_zero]))
  apply mul_left_cancel₀ hFormNe
  rw [← map_mul, ← ha, hb1]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω]
theorem general_position_integral_extension (S : PolarizedDynamicalSystem k) (y : S.ι → Ω) (hy : S.GeneralPosition2 y) (u : Fin S.n → S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) :
    AlgebraicIndependent k (fun a => aeval y (u a)) := by
  classical
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  let D' : Subalgebra A' Ω := Algebra.adjoin A' (Set.range y)
  have hIntegral33 : Algebra.IsIntegral A' D' := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hi i)
  let baseGens : Fin S.n → D' := fun j => ⟨y (.inl j), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hIndepInl : AlgebraicIndependent k (fun j => y (.inl j)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply S.indep
    rw [← hy]
    show aeval y (rename Sum.inl p) = 0
    rw [aeval_rename]; exact hp
  have hIndepB5 : AlgebraicIndependent k baseGens := by
    apply AlgebraicIndependent.of_comp ((D'.val).restrictScalars k)
    exact hIndepInl
  have h1 : Cardinal.mk (Fin S.n) ≤ Algebra.trdeg k D' := hIndepB5.cardinalMk_le_trdeg
  have hFaithful : FaithfulSMul A' D' := (faithfulSMul_iff_algebraMap_injective A' D').mpr
    (fun a b h => by
      have h' := congrArg (fun z : D' => (z : Ω)) h
      exact Subtype.ext h')
  have h2 : Algebra.trdeg k A' + Algebra.trdeg A' D' = Algebra.trdeg k D' := trdeg_add_eq k A' (A := D')
  have h3 : Algebra.trdeg A' D' = 0 := by
    have : Algebra.IsAlgebraic A' D' := inferInstance
    exact _root_.trdeg_eq_zero
  rw [h3, add_zero] at h2
  let uGens : Fin S.n → A' := fun a => ⟨aeval y (u a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range uGens) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := Set.range fun a => aeval y (u a))]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_preimage, uGens]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range uGens)) A' := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range uGens) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range uGens))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k uGens (h2 ▸ h1)
  exact hb.1.map' (f := A'.val) Subtype.val_injective

theorem integral_minpoly_coeffs (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (x : L) (hx : Algebra.adjoin K {x} = ⊤) (hAx : IsIntegral A x) (c : L)
    (hc : IsIntegral A c) :
    Polynomial.aeval x (Polynomial.derivative (minpoly A x)) * c ∈ Algebra.adjoin A {x} := by
  have hD := traceForm_dualSubmodule_adjoin A K hx hAx
  have hBelowFind : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  have hDeriv33 : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) := by
    rw [hBelowFind, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have hNonzero : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have hDualMem : c ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have hbIntegral : IsIntegral A b := by
      have h1 := Algebra.IsIntegral.adjoin (R := A) (S := ({x} : Set L)) (by simpa using hAx)
      exact (h1.isIntegral (⟨b, hb⟩ : Algebra.adjoin A {x})).map (Algebra.adjoin A {x}).val
    have hint : IsIntegral A (Algebra.trace K L (c * b)) := Algebra.isIntegral_trace (hc.mul hbIntegral)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [Algebra.traceForm_apply, ← ha]
    exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  rw [hD] at hDualMem
  obtain ⟨b, hb, hbc⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hDualMem
  rw [← hDeriv33, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNonzero, one_mul]
  exact hb
theorem aeval_derivative_minpoly_mul_mem_adjoin [CharZero k] (s : Set Ω) (hA : IsIntegrallyClosed (Algebra.adjoin k s)) (t c : Ω)
    (ht : IsIntegral (Algebra.adjoin k s) t) (hc : IsIntegral (Algebra.adjoin k s) c)
    (hmem : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k s) {t}) :
    Polynomial.aeval t (Polynomial.derivative (minpoly (Algebra.adjoin k s) t)) * c ∈
      Algebra.adjoin (Algebra.adjoin k s) {t} := by
  have hAdjLe := IntermediateField.algebra_adjoin_le_adjoin k s
  have log_house_one_div_le : ∀ z ∈ IntermediateField.adjoin k s, ∃ r ∈ Algebra.adjoin k s, ∃ q ∈ Algebra.adjoin k s, z = r / q :=
    fun z hz => IntermediateField.mem_adjoin_iff_div.1 hz
  generalize Algebra.adjoin k s = A at *
  generalize IntermediateField.adjoin k s = K at *
  have := hA
  let φ : A →+* K :=
    { toFun := fun a => ⟨a.1, hAdjLe a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra A K := φ.toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
  have : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨r, hr, q, hq, hz⟩ := log_house_one_div_le z.1 z.2
    refine ⟨⟨r, hr⟩, ⟨q, hq⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div]
    exact hz)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have htIntegral : IsIntegral K t := ht.tower_top
  let L := IntermediateField.adjoin K {t}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional htIntegral
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K L := inferInstance
  let f : L →ₐ[A] Ω := IsScalarTower.toAlgHom A L Ω
  have hf : Function.Injective f := Subtype.val_injective
  let x : L := IntermediateField.AdjoinSimple.gen K t
  have hfx : f x = t := rfl
  have hx : Algebra.adjoin K {x} = ⊤ := (IntermediateField.adjoin.powerBasis htIntegral).adjoin_gen_eq_top
  have hAx : IsIntegral A x := (isIntegral_algHom_iff f hf).1 ht
  let c' : L := ⟨c, hmem⟩
  have hfc : f c' = c := rfl
  have hc' : IsIntegral A c' := (isIntegral_algHom_iff f hf).1 hc
  have key := integral_minpoly_coeffs A K L x hx hAx c' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  change Polynomial.aeval x q = _ at hq
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, ?_⟩
  change Polynomial.aeval t q = _
  have h2 := congrArg f hq
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← minpoly.algHom_eq f hf x,
    hfx, hfc] at h2
  exact h2

theorem polynomial_algebra_map_injective (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial.mapAlgEquiv f p = p.map (f : MvPolynomial (Fin m) k →+* B) := by
  simp [Polynomial.mapAlgEquiv]
theorem polynomial_algebra_range_eq (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (P : MvPolynomial (Option (Fin m)) k) :
    ((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) (pderiv none P) =
      Polynomial.derivative (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    rcases o with _ | i
    · simp [optionEquivLeft_X_none, pderiv_X, mul_comm, add_comm]
    · simp [optionEquivLeft_X_some, pderiv_X, mul_comm]
theorem polynomial_algebra_integrally_closed (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial B) (hp : p.Monic) :
    (optionEquivLeft k (Fin m) (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)).symm p)).Monic := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
  have : (Polynomial.mapAlgEquiv f).symm p = p.map (f.symm : B →+* MvPolynomial (Fin m) k) := by
    simp [Polynomial.mapAlgEquiv]
  rw [this]
  exact hp.map _
theorem independent_adjoin_integrally_closed (S : PolarizedDynamicalSystem k) (y : S.ι → Ω) (u : Fin S.n → S.R)
    (hind : AlgebraicIndependent k (fun a => aeval y (u a))) (θ : S.R) (P : MvPolynomial (Option (Fin S.n)) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      Polynomial.aeval (aeval y θ) (((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) P) := by
  have h : (aeval y).comp (aeval (fun o => Option.elim o θ u)) =
      ((Polynomial.aeval (aeval y θ)).restrictScalars k).comp
        ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · have e1 : ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) (X (some a)) =
          Polynomial.C (hind.aevalEquiv (X a)) := by
        rw [AlgEquiv.trans_apply, optionEquivLeft_X_some, polynomial_algebra_map_injective, Polynomial.map_C]
        rfl
      have e2 := hind.algebraMap_aevalEquiv (X a)
      rw [aeval_X] at e2
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
      rw [e1, Polynomial.aeval_C, e2]
  exact congrArg (fun g => g P) h
theorem exists_primitive_element_chart [CharZero k] (S : PolarizedDynamicalSystem k) {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (u : Fin S.n → S.R) (θ : S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i))
    (hθ : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.kerFixedField y) : ∃ Δ N, GaussianRayAgreement S.I u θ Δ N := by
  classical
  have hind := general_position_integral_extension S y hy u hi
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  have hic : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set e := (optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv) with he
  set t := aeval y θ with htDef
  have hI : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := by
    intro P; rw [← hy]; exact RingHom.mem_ker
  have hint : ∀ P : S.R, IsIntegral A' (aeval y P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A' Ω]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hi i)
  have ht : IsIntegral A' t := hint θ
  set m := minpoly A' t with hm
  have hApplySymm : e (e.symm m) = m := e.apply_symm_apply m
  refine ⟨aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m)), (e.symm m).degreeOf none,
    ⟨⟨e.symm m, ?_, polynomial_algebra_integrally_closed S.n A' hind.aevalEquiv m (minpoly.monic ht), rfl, ?_, by simp⟩, ?_, ?_, ?_⟩⟩
  · rw [← MulEquiv.irreducible_iff e, hApplySymm]
    exact minpoly.irreducible ht
  · intro P
    rw [hI, independent_adjoin_integrally_closed S y u hind θ P, minpoly.isIntegrallyClosed_dvd_iff ht]
    have hDvd32 := map_dvd_iff e (a := e.symm m) (b := P)
    rw [hApplySymm] at hDvd32
    exact hDvd32
  · have hΔ : aeval y (aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m))) =
        Polynomial.aeval t (Polynomial.derivative m) := by
      rw [independent_adjoin_integrally_closed S y u hind θ, polynomial_algebra_range_eq S.n A' hind.aevalEquiv, ← he, hApplySymm]
    rw [hI, hΔ]
    intro h0
    have hdvd : m ∣ Polynomial.derivative m := minpoly.isIntegrallyClosed_dvd ht h0
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos ht
    have hz : Polynomial.derivative m = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (Polynomial.natDegree_derivative_lt hpos.ne')
    have : CharZero A' := charZero_of_injective_algebraMap (algebraMap k A').injective
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  · intro i
    refine ⟨e.symm (minpoly A' (y i)), polynomial_algebra_integrally_closed S.n A' hind.aevalEquiv _ (minpoly.monic (hi i)), ?_⟩
    rw [hI, independent_adjoin_integrally_closed S y u hind (X i), ← he, e.apply_symm_apply, aeval_X]
    exact minpoly.aeval _ _
  · intro i
    have hmem : y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t} := by
      have h1 : y i ∈ S.kerFixedField y := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [← hθ] at h1
      have h2 : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮t⟯ ≤
          (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).restrictScalars k := by
        refine sup_le ?_ ?_
        · intro x hx
          exact (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).algebraMap_mem
            (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)))
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.mem_adjoin_simple_self _ t
      exact h2 h1
    have hd := aeval_derivative_minpoly_mul_mem_adjoin (Set.range fun a => aeval y (u a)) hic t (y i) ht (hi i) hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨e.symm q, ?_⟩
    rw [hI, map_sub, map_mul, aeval_X, independent_adjoin_integrally_closed S y u hind θ, independent_adjoin_integrally_closed S y u hind θ,
      polynomial_algebra_range_eq S.n A' hind.aevalEquiv, ← he, hApplySymm, e.apply_symm_apply]
    rw [sub_eq_zero]
    exact hq.symm
theorem coeff_weighted_scale {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R)
    (m : τ →₀ ℕ) : (aeval (fun i => C (c ^ w i) * X i) P).coeff m = c ^ Finsupp.weight w m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    have hLocProduct : (n.prod fun i e => (C (c ^ w i) * X i : MvPolynomial τ R) ^ e) =
        C (c ^ Finsupp.weight w n) * monomial n 1 := by
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [monomial_eq, C_1, one_mul, ← map_finsuppProd]
      congr 2
      rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, smul_eq_mul, mul_comm]
    rw [aeval_monomial, hLocProduct, coeff_monomial, algebraMap_eq, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem weighted_scale_eq_of_homogeneous {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R) (e : ℕ)
    (h : IsWeightedHomogeneous w P e) : aeval (fun i => C (c ^ w i) * X i) P = C (c ^ e) * P := by
  ext m
  rw [coeff_weighted_scale, coeff_C_mul]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [h hm]

theorem weighted_homogeneous_of_scale_eq {τ R : Type} [Field R] [CharZero R] (w : τ → ℕ) (P : MvPolynomial τ R) (e : ℕ)
    (h : aeval (fun i => C ((2 : R) ^ w i) * X i) P = C (2 ^ e) * P) : IsWeightedHomogeneous w P e := by
  intro m hm
  have h1 := congrArg (fun Q : MvPolynomial τ R => Q.coeff m) h
  rw [coeff_weighted_scale, coeff_C_mul] at h1
  have h2 : (2 : R) ^ Finsupp.weight w m = 2 ^ e := mul_right_cancel₀ hm h1
  have h3 : ((2 ^ Finsupp.weight w m : ℕ) : R) = ((2 ^ e : ℕ) : R) := by push_cast; exact h2
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)

theorem aeval_iterate_substitution (S : PolarizedDynamicalSystem k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (P : S.R)
    (y : S.ι → L) : aeval y ((bind₁ S.F)^[l] P) = aeval (S.map_mem2^[l] y) P := by
  induction l generalizing P y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, aeval_bind₁, Function.iterate_succ_apply']
    rfl

theorem iterate_preserves_homogeneity (S : Scheme2 k) (l : ℕ) (P : S.R) (e : ℕ) (hP : P.IsHomogeneous e) :
    ((bind₁ S.F)^[l] P).IsHomogeneous (S.d ^ l * e) := by
  induction l generalizing P e with
  | zero => simpa using hP
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (bind₁ S.F P).IsHomogeneous (S.d * e) := hP.aeval S.F S.mapFilt
    have := ih _ _ h1
    rwa [pow_succ, mul_assoc]

theorem is_integral_iff_valuation_subrings {L : Type} [Field L] [Algebra k L] (A : Subalgebra k L) (x : L) :
    IsIntegral A x ↔ ∀ O : ValuationSubring L, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := L) (s := (A : Set L))
  have hc : Subring.closure (A : Set L) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring L).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha

theorem valuation_bound_of_integral_coords (S : PolarizedDynamicalSystem k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (z : S.ι → L) (hz : S.On2 z) (h : ∀ a, S.map_mem2 z (.inl a) ∈ O) : ∀ a, z (.inl a) ∈ O := by
  have hp := S.pole L z O hO hz
  have h1 : maxValuation2 O (fun i => aeval z (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h i)
  rw [max_eq_left h1] at hp
  have h2 : max 1 (maxValuation2 O fun i => z (.inl i)) ≤ 1 := by
    have hle : max 1 (maxValuation2 O fun i => z (.inl i)) ≤ max 1 (maxValuation2 O fun i => z (.inl i)) ^ S.d :=
      le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
    rw [← hp] at hle
    exact hle
  intro a
  rw [← O.valuation_le_one_iff]
  exact le_trans (Finset.le_sup (f := fun i => O.valuation (z (.inl i))) (Finset.mem_univ a))
    (le_trans (le_max_right _ _) h2)

theorem valuation_bound_of_iterate_coords (S : PolarizedDynamicalSystem k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (l : ℕ) : ∀ y : S.ι → L, S.On2 y → (∀ a, (S.map_mem2^[l] y) (.inl a) ∈ O) → ∀ a, y (.inl a) ∈ O := by
  induction l with
  | zero => intro y _ h; exact h
  | succ l ih =>
    intro y hy h
    apply valuation_bound_of_integral_coords S O hO y hy
    apply ih (S.map_mem2 y) hy.map_mem2
    intro a
    rw [← Function.iterate_succ_apply]
    exact h a

theorem valuation_mem_of_iterate_mem (S : PolarizedDynamicalSystem k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : S.ι → L) (hy : S.On2 y) (h : ∀ a, y (.inl a) ∈ O) (j : Fin S.M) : y (.inr j) ∈ O := by
  let A := Algebra.adjoin k (Set.range fun a => y (.inl a))
  have hint : IsIntegral A (y (.inr j)) := by
    obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] A := aeval fun a => ⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have key : (algebraMap A L).comp φ.toRingHom = (aeval (R := k) y).toRingHom.comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro a; simp [φ]
    have hx : y (.inr j) = (aeval (R := k) y).toRingHom (X (.inr j)) := by simp
    rw [key, hx, ← Polynomial.hom_eval₂]
    exact RingHom.mem_ker.mp (hy hχ)
  let B : Subalgebra k L := { O.toSubring with algebraMap_mem' := hO }
  have hAB : A ≤ B := Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)
  exact (is_integral_iff_valuation_subrings A _).mp hint O fun a ha => hAB ha

theorem integral_over_iterate_adjoin (S : PolarizedDynamicalSystem k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (y : S.ι → L) (hy : S.On2 y)
    (O : ValuationSubring L) (hO : Over k O) (h : ∀ a, aeval y ((bind₁ S.F)^[l] (X (.inl a))) ∈ O) :
    ∀ i, y i ∈ O := by
  have h' : ∀ a, (S.map_mem2^[l] y) (.inl a) ∈ O := fun a => by
    have := h a
    rwa [aeval_iterate_substitution, aeval_X] at this
  have hl := valuation_bound_of_iterate_coords S O hO l y hy h'
  rintro (a | j)
  · exact hl a
  · exact valuation_mem_of_iterate_mem S O hO y hy hl j

theorem finite_extension_primitive_element {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (C : Set F) (hC : C.Infinite) {ι : Type} (y : ι → E) (s : Finset ι) :
    ∃ c : ι → F, (∀ i, c i ∈ C) ∧ F⟮∑ i ∈ s, algebraMap F E (c i) * y i⟯ = adjoin F (y '' s) := by
  classical
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E (Field.exists_primitive_element F E)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c0, hc0⟩ := hC.nonempty
    exact ⟨fun _ => c0, fun _ => hc0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hCoeffMem42, hc⟩ := ih
    set γ := ∑ i ∈ s, algebraMap F E (c i) * y i with hGammaDef2
    let f : C → IntermediateField F E := fun x => F⟮γ + algebraMap F E (x : F) * y a⟯
    have : Infinite C := hC.to_subtype
    obtain ⟨x, x', hNonzero, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hMemAdjoin : γ + algebraMap F E (x : F) * y a ∈ f x := mem_adjoin_simple_self F _
    have hSumMem7 : γ + algebraMap F E (x' : F) * y a ∈ f x := by
      rw [heq]; exact mem_adjoin_simple_self F _
    have hya : y a ∈ f x := by
      have hsub := sub_mem hMemAdjoin hSumMem7
      have e1 : (γ + algebraMap F E (x : F) * y a) - (γ + algebraMap F E (x' : F) * y a) =
          algebraMap F E ((x : F) - x') * y a := by rw [map_sub]; ring
      rw [e1] at hsub
      have hne' : ((x : F) - x') ≠ 0 := sub_ne_zero.mpr fun h => hNonzero (Subtype.ext h)
      have := mul_mem ((f x).algebraMap_mem ((x : F) - x')⁻¹) hsub
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
    have hγ : γ ∈ f x := by
      have := sub_mem hMemAdjoin (mul_mem ((f x).algebraMap_mem (x : F)) hya)
      simpa using this
    refine ⟨Function.update c a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [x.2]
      · simp [h, hCoeffMem42 i]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, algebraMap F E (Function.update c a (x : F) i) * y i = γ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [hs, add_comm]
      change f x = _
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        apply add_mem
        · have : γ ∈ adjoin F (y '' s) := hc ▸ mem_adjoin_simple_self F γ
          exact adjoin.mono F _ _ (Set.image_mono (by simp)) this
        · exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ ⟨a, by simp, rfl⟩)
      · rw [adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
        · exact hya
        · have h1 : y i ∈ adjoin F (y '' s) := subset_adjoin F _ ⟨i, hi, rfl⟩
          rw [← hc] at h1
          exact (adjoin_simple_le_iff.mpr hγ) h1

theorem weighted_homogeneous_relation2 {R : Type} [Field R] [CharZero R] {n : ℕ} (w : Option (Fin n) → ℕ)
    (hw : w none = 1) (χ : MvPolynomial (Option (Fin n)) R) (N : ℕ) (hirr : Irreducible χ)
    (hMonic54 : (optionEquivLeft R (Fin n) χ).Monic) (hIndexWeightEq : χ.degreeOf none = N)
    (hdvd : χ ∣ aeval (fun o => C ((2 : R) ^ w o) * X o) χ) : IsWeightedHomogeneous w χ N ∧ 0 < N := by
  classical
  set p := optionEquivLeft R (Fin n) χ with hp
  have hNatDeg11 : p.natDegree = N := by rw [hp, natDegree_optionEquivLeft, hIndexWeightEq]
  have hNPos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at hNatDeg11
      have hp1 := hMonic54.natDegree_eq_zero.mp hNatDeg11
      have h1 : χ = 1 := (optionEquivLeft R (Fin n)).injective (by rw [← hp, hp1, map_one])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact h
  set P := aeval (fun o => C ((2 : R) ^ w o) * X o) χ - C ((2 : R) ^ N) * χ with hP
  have hChiDvd : χ ∣ P := dvd_sub hdvd (dvd_mul_left _ _)
  have hCoeffZero35 : ∀ m : Option (Fin n) →₀ ℕ, N ≤ m none → P.coeff m = 0 := by
    intro m hm
    have e1 : P.coeff m = (2 : R) ^ Finsupp.weight w m * χ.coeff m - 2 ^ N * χ.coeff m := by
      rw [hP, MvPolynomial.coeff_sub, coeff_weighted_scale, coeff_C_mul]
    by_cases hc : χ.coeff m = 0
    · rw [e1, hc]; ring
    have hmem : m ∈ χ.support := mem_support_iff.mpr hc
    have hle := monomial_le_degreeOf none hmem
    have hmN : m none = N := le_antisymm (hIndexWeightEq ▸ hle) hm
    have e2 : m = (Finsupp.some m).optionElim (m none) := by
      ext o; cases o <;> simp
    have hc' : (p.coeff (m none)).coeff (Finsupp.some m) ≠ 0 := by
      rw [hp, optionEquivLeft_coeff_coeff, ← e2]; exact hc
    rw [hmN, ← hNatDeg11, hMonic54.coeff_natDegree, coeff_one] at hc'
    have hs : 0 = Finsupp.some m := by
      by_contra h; simp [h] at hc'
    have hwt : Finsupp.weight w m = N := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_option, hmN, hw]
      have : ∀ a : Fin n, m (some a) = 0 := fun a => by
        have := DFunLike.congr_fun hs a
        rw [Finsupp.some_apply] at this
        exact this.symm
      simp [this]
    rw [e1, hwt]; ring
  have hP0 : P = 0 := by
    by_contra hNonzero
    obtain ⟨g, hg⟩ := hChiDvd
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hNonzero hg
    have hEquivNe : optionEquivLeft R (Fin n) g ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft R (Fin n)).injective).mpr hg0
    have h1 : (optionEquivLeft R (Fin n) P).natDegree = N + (optionEquivLeft R (Fin n) g).natDegree := by
      rw [hg, map_mul, ← hp, hMonic54.natDegree_mul' hEquivNe, hNatDeg11]
    have h2 : P.degreeOf none < N := (degreeOf_lt_iff hNPos).mpr fun m hm => by
      by_contra h
      exact (mem_support_iff.mp hm) (hCoeffZero35 m (not_lt.mp h))
    rw [natDegree_optionEquivLeft] at h1
    omega
  exact ⟨weighted_homogeneous_of_scale_eq w χ N (sub_eq_zero.mp hP0), hNPos⟩

theorem local_model_log_estimate [CharZero k] (S : Scheme2 k) (l : ℕ) : ∃ θ Δ N e,
    GaussianRayAgreement S.I (fun a => (bind₁ S.F)^[l] (X (.inl a))) θ Δ N ∧ Δ.IsHomogeneous e := by
  classical
  obtain ⟨L, _, _, y, hy, htop⟩ := PolarizedDynamicalSystem.exists_restricted_action S.toPolarizedDynamicalSystem
  set u : Fin S.n → S.R := fun a => (bind₁ S.F)^[l] (X (.inl a)) with hu
  have hOn : S.On2 y := le_of_eq hy.symm
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a, aeval y (u a) ∈ O) →
      ∀ i, y i ∈ O := fun O h1 h2 => integral_over_iterate_adjoin S.toPolarizedDynamicalSystem l y hOn O h1 h2
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i) := fun i =>
    (is_integral_iff_valuation_subrings _ _).mpr fun O hA =>
      hO O (fun c => hA _ (Subalgebra.algebraMap_mem _ c)) (fun a => hA _ (Algebra.subset_adjoin ⟨a, rfl⟩)) i
  set K : IntermediateField k L := IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) with hK
  have hyIntegral : ∀ i, IsIntegral K (y i) := fun i =>
    (is_integral_iff_valuation_subrings K.toSubalgebra (y i)).mpr fun O hA =>
      hO O (fun c => hA _ (K.algebraMap_mem c)) (fun a => hA _ (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)) i
  have hAdjoinTop : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by
      have h0 : S.kerFixedField y = ⊤ := htop
      rw [PolarizedDynamicalSystem.kerFixedField] at h0
      rw [h0]
      trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin K (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx
  have : FiniteDimensional K L := by
    have h0 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y)
      (fun x ⟨i, hi'⟩ => hi' ▸ hyIntegral i)
    rw [hAdjoinTop] at h0
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨c, hCoeffMem42, hc⟩ := finite_extension_primitive_element (F := K) (E := L) (Set.range (algebraMap k K))
    (Set.infinite_range_of_injective (algebraMap k K).injective) y Finset.univ
  choose c0 hc0 using hCoeffMem42
  set θ : S.R := ∑ i, C (c0 i) * X i with hThetaDef
  have hThetaEval : aeval y θ = ∑ i, algebraMap K L (c i) * y i := by
    rw [hThetaDef, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, ← hc0 i]
    rfl
  have hθ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.kerFixedField y := by
    have h1 : K⟮aeval y θ⟯ = ⊤ := by rw [hThetaEval, hc, Finset.coe_univ, Set.image_univ, hAdjoinTop]
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
      IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h2
    rw [h2]
    exact htop.symm
  obtain ⟨Δ, N, hch⟩ := exists_primitive_element_chart S.toPolarizedDynamicalSystem hy u θ hi hθ
  obtain ⟨χ, hirr, hMonic54, hIndexWeightEq, log_house_one_div_le, hΔ⟩ := hch.out
  set ev : Option (Fin S.n) → S.R := fun o => Option.elim o θ u with homogeneousEvaluation
  set Δ' := aeval ev (pderiv none χ) with hDeltaAux
  have hSelection4 : GaussianRayAgreement S.I u θ Δ' N := by
    refine ⟨⟨χ, hirr, hMonic54, hIndexWeightEq, log_house_one_div_le, by rw [sub_self]; exact S.I.zero_mem⟩, ?_, hch.int, ?_⟩
    · intro h
      apply hch.ne
      have h0 := S.I.add_mem hΔ h
      rwa [sub_add_cancel] at h0
    · intro i
      obtain ⟨Q, hQ⟩ := hch.rescaleUnit i
      refine ⟨Q, ?_⟩
      have h0 := S.I.sub_mem hQ (S.I.mul_mem_right (X i) hΔ)
      convert h0 using 1
      ring
  set D := S.d ^ l with hD
  have hThetaHom : θ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have huHom : ∀ a, (u a).IsHomogeneous D := fun a => by
    simpa using iterate_preserves_homogeneity S l (X (.inl a)) 1 (isHomogeneous_X _ _)
  let sc : S.ι → S.R := fun i => C ((2 : k) ^ (1 : S.ι → ℕ) i) * X i
  let w : Option (Fin S.n) → ℕ := fun o => Option.elim o 1 (fun _ => D)
  let sg : Option (Fin S.n) → MvPolynomial (Option (Fin S.n)) k := fun o => C ((2 : k) ^ w o) * X o
  have hcomm : ∀ Q : MvPolynomial (Option (Fin S.n)) k,
      aeval (R := k) sc (aeval (R := k) ev Q) = aeval (R := k) ev (aeval (R := k) sg Q) := by
    intro Q
    have h0 : (aeval (R := k) sc).comp (aeval (R := k) ev) = (aeval (R := k) ev).comp (aeval (R := k) sg) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X, sg, map_mul, aeval_C, algebraMap_eq]
      cases o with
      | none => exact weighted_scale_eq_of_homogeneous 1 2 θ 1 hThetaHom
      | some a => exact weighted_scale_eq_of_homogeneous 1 2 (u a) D (huHom a)
    exact DFunLike.congr_fun h0 Q
  have hScaleStable : ∀ P ∈ S.I, aeval sc P ∈ S.I := by
    intro P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_mem fun j _ => ?_
    rw [weighted_scale_eq_of_homogeneous 1 2 _ j (homogeneousComponent_isHomogeneous j P)]
    exact Ideal.mul_mem_left _ _ (S.hom P hP j)
  have hdvd : χ ∣ aeval sg χ := by
    apply (log_house_one_div_le _).mp
    have h0 := hScaleStable _ ((log_house_one_div_le χ).mpr dvd_rfl)
    rw [hcomm] at h0
    exact h0
  obtain ⟨hChiZero, hNPos⟩ := weighted_homogeneous_relation2 w rfl χ N hirr hMonic54 hIndexWeightEq hdvd
  have hDerivHom : IsWeightedHomogeneous w (pderiv none χ) (N - 1) := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 : χ.coeff (m + Finsupp.single none 1) ≠ 0 := left_ne_zero_of_mul hm
    have h2 := hChiZero h1
    have hw1 : w none = 1 := rfl
    rw [map_add, Finsupp.weight_single, hw1, smul_eq_mul, mul_one] at h2
    omega
  have hScaleDeriv : aeval sg (pderiv none χ) = C ((2 : k) ^ (N - 1)) * pderiv none χ :=
    weighted_scale_eq_of_homogeneous w 2 _ _ hDerivHom
  refine ⟨θ, Δ', N, N - 1, hSelection4, ?_⟩
  apply weighted_homogeneous_of_scale_eq 1 Δ' (N - 1)
  show aeval (R := k) sc (aeval (R := k) ev (pderiv none χ)) = _
  rw [hcomm, hScaleDeriv, map_mul, aeval_C, algebraMap_eq]
theorem exists_gaussian_ray_agreement_avoiding [CharZero k] (S : PolarizedDynamicalSystem k) {D} (h : S.IsPrimeDivisor D) : ∃ (u : Fin S.n → S.R) (θ Δ : S.R) (N : ℕ),
    GaussianRayAgreement S.I u θ Δ N ∧ Δ ∉ D := by
  classical
  obtain ⟨Ω, _, _, _, y, hy⟩ := BoundContext.D.trivialAbelianVariety S.prime
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨O, hc⟩ := BoundContext.D.center2 y h.1 (hy.le.trans h.2.1)
  obtain ⟨u, θ, hi, hu⟩ := exists_local_coords_isolating_point S h hy hc
  have hm : ∀ P : S.R, aeval y P ∈ S.kerFixedField y := fun P =>
    aeval_mem_subring7 (S.kerFixedField y).toSubring (fun i => subset_adjoin k _ ⟨i, rfl⟩) fun _ => (S.kerFixedField y).algebraMap_mem _
  obtain ⟨Δ, N, hΔ⟩ := exists_primitive_element_chart S hy u θ hi (le_antisymm
    (sup_le (adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hm _)) (adjoin_simple_le_iff.2 (hm _))) (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      generalize hE : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = E
      have h1 : ∀ a, aeval y (u a) ∈ E := fun a => (le_sup_left.trans hE.le) (subset_adjoin k _ ⟨a, rfl⟩)
      have h2 : aeval y θ ∈ E := (le_sup_right.trans hE.le) (mem_adjoin_simple_self k _)
      have h3 : IsAlgebraic E (y i) := IsAlgebraic.tower_top_of_subalgebra_le (B := E.toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h1 a)) (hi i).isAlgebraic
      obtain ⟨c, e⟩ := C.perm_apply_eq_of_fixes_torsion (y i) h3 fun τ => by
        have h4 : ∀ P : S.R, aeval y P ∈ E → aeval (τ ∘ y) P = aeval y P := fun P hP =>
          (exists_common_evaluation_bases.aeval_comp_alg_hom (τ.restrictScalars k : Ω →ₐ[k] Ω) y P).trans (τ.commutes ⟨_, hP⟩)
        exact congrFun (hu (τ ∘ y) (hy.symm.trans (vanishing_ideal_comp_algHom (τ.restrictScalars k : Ω →ₐ[k] Ω) y).symm).le
          (fun a => h4 _ (h1 a)) (by simp [h4 _ h2])) i
      exact e ▸ c.2)))
  refine ⟨u, θ, Δ, N, hΔ, fun hD => ?_⟩
  obtain ⟨χ, -, h1, -, h2, h3⟩ := hΔ.out
  have h4 : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P := fun P =>
    (comp_aeval_apply _ _ P).trans (by congr 2; ext (_ | a) <;> rfl)
  have h5 := h1.map (aeval fun a => aeval y (u a) : _ →ₐ[k] Ω).toRingHom
  have hBLe14 : aeval y Δ = _ := (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hy.ge h3))).trans ((h4 _).trans
    ((aeval_option_eq_eval_and_derivative _ _ χ).2.trans ((IsAlgClosed.splits _).eval_root_derivative h5 ((Polynomial.mem_roots h5.ne_zero).2
      ((aeval_option_eq_eval_and_derivative _ _ χ).1.symm.trans ((h4 χ).symm.trans (hy.ge ((h2 χ).2 dvd_rfl))))))))
  have h7 := (hc.2.2 Δ).1 hD
  rw [hBLe14, map_multiset_prod] at h7
  refine h7.not_ge (Multiset.one_le_prod_of_one_le fun b hb => ?_)
  obtain ⟨_, hb', rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb'
  refine not_lt.1 fun hlt => hΔ.ne (hy.le (hBLe14.trans (Multiset.prod_eq_zero ?_)))
  suffices aeval y θ - r = 0 from this ▸ hb'
  have hValLe18 := (aeval_option_eq_eval_and_derivative _ r χ).1.trans (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr))
  obtain ⟨ξ, hξ⟩ := exists_ringHom_of_vanishing_ideal_le (k := k) (y := fun o => Option.elim o (aeval y θ) fun a => aeval y (u a))
    (z := fun o => Option.elim o r fun a => aeval y (u a)) fun P hP => by
      obtain ⟨Q, rfl⟩ := (h2 P).1 (hy.le ((h4 P).trans hP))
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left hValLe18 _)
  obtain ⟨O₁, hO, φ, hPhi, -⟩ := exists_valuationSubring_extending_hom _ ξ
  have hEvalMem2 : ∀ (a : Ω) (P : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P = a → ∃ h : a ∈ O₁,
      φ ⟨a, h⟩ = aeval (fun o => Option.elim o r fun a => aeval y (u a)) P := by
    rintro _ P rfl
    exact ⟨hO ⟨P, rfl⟩, (hPhi ⟨_, P, rfl⟩).trans (hξ P)⟩
  have hyMemO : ∀ i, y i ∈ O₁ := fun i => mem_of_isIntegralElem O₁ _
    (exists_common_evaluation_bases.aeval_mem (fun c => (hEvalMem2 _ _ (aeval_C _ c)).1) fun a => (hEvalMem2 _ _ (aeval_X _ (some a))).1) (isIntegralElem_aeval_of_integral_adjoin _ (hi i))
  have h12 : ∀ (P : S.R) (Q : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) Q = aeval y P →
      aeval (fun i => φ ⟨y i, hyMemO i⟩) P = aeval (fun o => Option.elim o r fun a => aeval y (u a)) Q := fun P Q e => by
    obtain ⟨c, e'⟩ := aeval_pair_mem_subring (O₁.subtype.prod φ).range (y := y) (fun i => ⟨⟨y i, hyMemO i⟩, rfl⟩) (P := P) fun α =>
      ⟨⟨_, (hEvalMem2 _ _ (aeval_C _ (P.coeff α))).1⟩, Prod.ext rfl ((hEvalMem2 _ _ (aeval_C _ (P.coeff α))).2.trans (aeval_C _ _))⟩
    exact (congrArg Prod.snd e').symm.trans ((congrArg φ (Subtype.ext (congrArg Prod.fst e'))).trans (hEvalMem2 _ _ e).2)
  have h13 : aeval (fun i => φ ⟨y i, hyMemO i⟩) θ = r := (h12 θ _ (aeval_X _ none)).trans (aeval_X _ none)
  rw [← h13, hu _ (fun P hP => (h12 P 0 ((map_zero _).trans (hy.ge hP).symm)).trans (map_zero _))
    (fun a => (h12 _ _ (aeval_X _ (some a))).trans (aeval_X _ _)) (by rwa [h13]), sub_self]
theorem integral_of_algebra_map_range {R₁ R₂ L : Type} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L]
    [Algebra R₂ L] (φ : R₁ →+* R₂) (hφ : ∀ r, algebraMap R₂ L (φ r) = algebraMap R₁ L r) {x : L}
    (hx : IsIntegral R₁ x) : IsIntegral R₂ x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap R₂ L).comp φ = algebraMap R₁ L := RingHom.ext hφ
  rw [this]; exact hp

theorem coordinates_integral_over_base (S : PolarizedDynamicalSystem k) (L : Type) [CommRing L] [Algebra k L] (z : S.ι → L)
    (hz : ∀ P ∈ S.I, aeval z P = 0) (P : S.R) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (aeval z P) := by
  set C := Algebra.adjoin k (Set.range fun i => z (Sum.inl i)) with hC
  have hgen : ∀ i, IsIntegral C (z i) := by
    intro i
    rcases i with i | j
    · exact isIntegral_algebraMap (R := C) (A := L) (x := ⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →+* C :=
        (aeval fun i => (⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)).toRingHom
      refine ⟨χ.map φ, hm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap C L).comp φ = (aeval (R := k) z).toRingHom.comp
          (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      have hx : z (Sum.inr j) = (aeval (R := k) z).toRingHom (X (Sum.inr j)) := by simp
      rw [hc, hx, ← Polynomial.hom_eval₂]
      exact hz _ hχ
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k C L]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hgen i)


theorem place_aeval_mem {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ placeRing v) (P : MvPolynomial σ k) : aeval s P ∈ placeRing v := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using algebra_map_mem_place_ring v a
  | add p q hp hq => simpa using (placeRing v).add_mem _ _ hp hq
  | mul_X p i hp => simpa using (placeRing v).mul_mem _ _ hp (hs i)

theorem place_residue_of_mem {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (x : K) (hx : x ∈ placeRing v) :
    reduce2 v x = IsLocalRing.residue (placeRing v) ⟨x, hx⟩ := by
  simp [reduce2, hx]

theorem place_residue_aeval {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ placeRing v) (P : MvPolynomial σ k) :
    aeval (fun i => reduce2 v (s i)) P = reduce2 v (aeval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, place_residue_of_mem v _ (algebra_map_mem_place_ring v a)]
    rfl
  | add p q hp hq =>
    have hmp := place_aeval_mem v s hs p
    have hQSpec37 := place_aeval_mem v s hs q
    rw [map_add, map_add, hp, hq, place_residue_of_mem v _ hmp, place_residue_of_mem v _ hQSpec37,
      place_residue_of_mem v _ ((placeRing v).add_mem _ _ hmp hQSpec37), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := place_aeval_mem v s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, place_residue_of_mem v _ hmp,
      place_residue_of_mem v _ (hs i),
      place_residue_of_mem v _ ((placeRing v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl


theorem place_ring_valuation_eq {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (x : K) :
    (placeRing v).valuation x < 1 ↔ v.val x < 1 :=
  ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem place_residue_eq_zero_of_small {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (x : placeRing v)
    (h : IsLocalRing.residue (placeRing v) x ≠ 0) : v.val (x : K) = 1 := by
  have hx : v.val (x : K) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : placeRing v) : K) * ((u⁻¹ : (placeRing v)ˣ) : placeRing v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (placeRing v)ˣ) : placeRing v) : K) ≤ 1 := ((u⁻¹ : (placeRing v)ˣ) : placeRing v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : placeRing v) : K) * v.val (((u⁻¹ : (placeRing v)ˣ) : placeRing v) : K) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem place_residue_aeval_eq {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {ι : Type} (x : ι → placeRing v)
    (hx : AlgebraicIndependent k fun i => IsLocalRing.residue (placeRing v) (x i)) :
    AlgebraicIndependent k fun o : Option ι => o.elim v.uniformizer fun i => (x i : K) := by
  let φ : MvPolynomial ι k →+* placeRing v := eval₂Hom ((algebraMap k K).codRestrict (placeRing v) (algebra_map_mem_place_ring v)) x
  have hA : ∀ Q : MvPolynomial ι k, ((φ Q : placeRing v) : K) = aeval (fun i => (x i : K)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι k, IsLocalRing.residue (placeRing v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (placeRing v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin k (Set.range fun i => (x i : K)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun hNonzero => place_residue_eq_zero_of_small v _ fun h0 => hNonzero ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.uniformizer < 1 := by
    rw [v.val_uniformizer, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      v.val (Polynomial.aeval v.uniformizer p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      p.natDegree = n → Polynomial.aeval v.uniformizer p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra hNonzero
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.uniformizer p =
        Polynomial.aeval v.uniformizer p.divX * v.uniformizer + ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.uniformizer p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.uniformizer_ne_zero3] using hp
      have hIndexWeightEq : p.natDegree ≠ 0 := fun h =>
        hNonzero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply hNonzero
      rw [← e, h2, hc]
      simp
    · have hCoeffZeroNe : ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 hCoeffZeroNe
      have hlt : v.val (Polynomial.aeval v.uniformizer p.divX * v.uniformizer) <
          v.val ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem place_residue_trdeg {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) : Algebra.trdeg k (ControlData v) + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ControlData v)
  have hsurj : ∀ r : ControlData v, ∃ y : placeRing v, IsLocalRing.residue (placeRing v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent k fun i : s => IsLocalRing.residue (placeRing v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (placeRing v) (x i)) = ((↑) : s → ControlData v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (place_residue_aeval_eq v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h
theorem place_valuation_le_one_of_mem {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (x : K) (hx : x ∈ placeRing v) :
    reduce2 v x = 0 ↔ v.val x < 1 := by
  rw [place_residue_of_mem v x hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact place_ring_valuation_eq v x

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_range_le2 {ι R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem trdeg_coordinate_ring (S : PolarizedDynamicalSystem k) [S.I.IsPrime] : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  set z : S.ι → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X i) with hz
  have homogeneousEvaluation : ∀ P : S.R, aeval z P = Ideal.Quotient.mk S.I P := by
    intro P
    have : (aeval z : S.R →ₐ[k] S.R ⧸ S.I) = Ideal.Quotient.mkₐ k S.I := by
      apply MvPolynomial.algHom_ext; intro i; simp [z]
    rw [this]; rfl
  have hind : AlgebraicIndependent k fun i : Fin S.n => z (Sum.inl i) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← homogeneousEvaluation, aeval_rename]
    exact hP
  have hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← homogeneousEvaluation]
    exact coordinates_integral_over_base S _ z (fun P hP => by rw [homogeneousEvaluation]; exact Ideal.Quotient.eq_zero_iff_mem.2 hP) P
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) :=
    Algebra.IsIntegral.isAlgebraic
  apply le_antisymm
  · calc Algebra.trdeg k (S.R ⧸ S.I) ≤ Cardinal.mk (Set.range fun i : Fin S.n => z (Sum.inl i)) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ Cardinal.mk (Fin S.n) := Cardinal.mk_range_le
      _ = S.n := Cardinal.mk_fin _
  · have := hind.cardinalMk_le_trdeg
    simpa using this

theorem trdeg_function_field (S : PolarizedDynamicalSystem k) [S.I.IsPrime] :
    Algebra.trdeg k (FractionRing (S.R ⧸ S.I)) = S.n := by
  have : Algebra.IsAlgebraic (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : FaithfulSMul k (S.R ⧸ S.I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have h := trdeg_add_eq (A := FractionRing (S.R ⧸ S.I)) k (S.R ⧸ S.I)
  rw [trdeg_eq_zero (R := S.R ⧸ S.I) (A := FractionRing (S.R ⧸ S.I)), add_zero, trdeg_coordinate_ring] at h
  exact h.symm

theorem place_residue_trdeg_le {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (B : Subalgebra k K)
    (hB : ∀ b ∈ B, v.OrderGE b 0) (x : K) (hx : IsIntegral B x) : v.OrderGE x 0 := by
  have hle : ∀ b ∈ B, b ∈ v.val.integer := fun b hb => v.ordGe_zero_iff.1 (hB b hb)
  let φ : B →+* v.val.integer :=
    { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral v.val.integer x := integral_of_algebra_map_range φ (fun _ => rfl) hx
  exact v.ordGe_zero_iff.2 ((Valuation.integer.integers v.val).mem_of_integral hx')

theorem aeval_generic_point (S : PolarizedDynamicalSystem k) [S.I.IsPrime] (P : S.R) :
    aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
  have : (aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) :
      S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
      (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]; rfl

theorem finite_dimensional_generic_adjoin (S : PolarizedDynamicalSystem k) [S.I.IsPrime] :
    FiniteDimensional (adjoin k (Set.range fun i : Fin S.n =>
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))))
      (FractionRing (S.R ⧸ S.I)) := by
  set K := FractionRing (S.R ⧸ S.I)
  set y : S.ι → K := fun i => algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I (X i)) with hy
  have homogeneousEvaluation : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I P) :=
    aeval_generic_point S
  set E := adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) with hE
  have hint : ∀ i, IsIntegral E (y i) := by
    intro i
    have h0 := coordinates_integral_over_base S K y
      (fun P hP => by rw [homogeneousEvaluation, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]) (X i)
    rw [aeval_X] at h0
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)), b ∈ E := fun b hb =>
      algebra_adjoin_le_adjoin k _ hb
    let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) →+* E :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact integral_of_algebra_map_range φ (fun _ => rfl) h0
  have hmem : ∀ P : S.R, aeval y P ∈ adjoin E (Set.range y) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k E K]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have htop : adjoin E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.R ⧸ S.I) x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← homogeneousEvaluation, ← homogeneousEvaluation]
    exact div_mem (hmem P) (hmem Q)
  have hfd : FiniteDimensional E (adjoin E (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hint i)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

theorem ideal_avoidance_power_mem (S : PolarizedDynamicalSystem k) {f g : S.R} (h : ∀ D, S.IsPrimeDivisor D → f ∈ D → g ∉ D) (a r : S.R)
    (K : Type) [Field K] [Algebra k K] (y : S.ι → K) (hI : ∀ P ∈ S.I, aeval y P = 0)
    (hTransDegEq : Algebra.trdeg k K = S.n) (hr : g * a - r * f ∈ S.I) (hFormNe : aeval y f ≠ 0) (v : IndexSet k K)
    (hWitness : isDivisorialOver (fun i => y (Sum.inl i)) v) : v.OrderGE (aeval y a / aeval y f) 0 := by
  have hyv : ∀ i, v.OrderGE (y i) 0 := by
    intro i
    have h0 := coordinates_integral_over_base S K y hI (X i)
    rw [aeval_X] at h0
    refine place_residue_trdeg_le v _ (fun b hb => ?_) _ h0
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨Q, rfl⟩ := hb
    exact IndexSet.OrderGE.aeval (fun j => hWitness.1 j) Q
  have hAeval7 : ∀ P : S.R, v.OrderGE (aeval y P) 0 := fun P => IndexSet.OrderGE.aeval hyv P
  have hmem : ∀ i, y i ∈ placeRing v := fun i =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.ordGe_zero_iff.1 (hyv i))
  have hP : ∀ P, aeval y P ∈ placeRing v := place_aeval_mem v y hmem
  set z : S.ι → ControlData v := fun i => reduce2 v (y i) with hz
  set D := RingHom.ker (aeval z : S.R →ₐ[k] ControlData v) with hDDef
  have hD : ∀ P, P ∈ D ↔ v.val (aeval y P) < 1 := by
    intro P
    rw [RingHom.mem_ker]
    have := place_residue_aeval v y hmem P
    rw [← place_valuation_le_one_of_mem v _ (hP P), ← this]
  have hDiv : S.IsPrimeDivisor D := by
    refine ⟨RingHom.ker_isPrime _, fun P hPMem2 => (hD P).2 ?_, ?_⟩
    · rw [hI P hPMem2, map_zero]; exact zero_lt_one
    have hTrdegLe : Algebra.trdeg k (S.R ⧸ D) ≤ Algebra.trdeg k (ControlData v) :=
      trdeg_le_of_injective (Ideal.kerLiftAlg (aeval z : S.R →ₐ[k] ControlData v)) (Ideal.kerLiftAlg_injective _)
    have hres := place_residue_trdeg v
    have hT := hWitness.2
    have hQ : D.comap (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R) =
        RingHom.ker (aeval (fun i => reduce2 v (y (Sum.inl i))) : MvPolynomial (Fin S.n) k →ₐ[k] ControlData v) := by
      ext P
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
      rfl
    have hRankLe : translateWitt k (Set.range fun i => reduce2 v (y (Sum.inl i))) ≤ Algebra.trdeg k (S.R ⧸ D) := by
      unfold translateWitt
      rw [trdeg_adjoin_range_le2, ← hQ]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ D (rename Sum.inl) le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
    rw [← hTransDegEq]
    apply le_antisymm
    · exact (add_le_add hTrdegLe le_rfl).trans hres
    · rw [← hT]; exact add_le_add hRankLe le_rfl
  have hrel : aeval y g * aeval y a = aeval y r * aeval y f := by
    have := hI _ hr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  rw [v.ordGe_zero_iff]
  by_cases hlt : v.val (aeval y f) < 1
  · have hfMem15 : f ∈ D := (hD f).2 hlt
    have hg : ¬ v.val (aeval y g) < 1 := fun hh => h D hDiv hfMem15 ((hD g).2 hh)
    have hg1 : v.val (aeval y g) = 1 := le_antisymm (v.ordGe_zero_iff.1 (hAeval7 g)) (not_lt.1 hg)
    have hg0 : aeval y g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
    have he : aeval y a / aeval y f = aeval y r / aeval y g := by
      rw [div_eq_div_iff hFormNe hg0]; linear_combination hrel
    rw [he, map_div₀, hg1, div_one]
    exact v.ordGe_zero_iff.1 (hAeval7 r)
  · have hf1 : v.val (aeval y f) = 1 := le_antisymm (v.ordGe_zero_iff.1 (hAeval7 f)) (not_lt.1 hlt)
    rw [map_div₀, hf1, div_one]
    exact v.ordGe_zero_iff.1 (hAeval7 a)
theorem mem_sup_span_singleton_of_mul_mem (S : PolarizedDynamicalSystem k) {f g : S.R} (hf : f ∉ S.I) (h : ∀ D, S.IsPrimeDivisor D → f ∈ D → g ∉ D) (a : S.R)
    (ha : g * a ∈ S.I ⊔ Ideal.span {f}) : a ∈ S.I ⊔ Ideal.span {f} := by
  have : S.I.IsPrime := S.prime
  obtain ⟨i₀, hi₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz₀
  have hr : g * a - r * f ∈ S.I := by rw [← hsum]; simpa using hi₀
  have homogeneousEvaluation := aeval_generic_point S
  have hRepZero : ∀ P, aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X i))) P = 0 ↔ P ∈ S.I := by
    intro P
    rw [homogeneousEvaluation, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hfd := finite_dimensional_generic_adjoin S
  have hFormNe := fun h0 => hf ((hRepZero f).1 h0)
  have hc := integral_of_nonneg_on_divisorial_places (k := k) (fun i : Fin S.n => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X (Sum.inl i)))) (fun v hWitness => ideal_avoidance_power_mem S h a r _ _
      (fun P hP => (hRepZero P).2 hP) (trdeg_function_field S) hr hFormNe v hWitness)
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)))
    (IsFractionRing.injective _ _)
  have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))),
      b ∈ (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range := by
    intro b hb
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))) →+* S.R ⧸ S.I :=
    e.symm.toRingHom.comp
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key : ∀ w : (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range,
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) = (w : FractionRing (S.R ⧸ S.I)) := by
    intro w
    have h2 : ((e (e.symm w)) : FractionRing (S.R ⧸ S.I)) =
        algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hφ : ∀ b, algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (φ b) = (b : FractionRing (S.R ⧸ S.I)) :=
    fun b => key ⟨b, hle b b.2⟩
  have hIntC2 := integral_of_algebra_map_range φ hφ hc
  have hn : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (S.R ⧸ S.I))).1 hIntC2
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← homogeneousEvaluation, eq_div_iff hFormNe] at hq
  have hQ : a - Q * f ∈ S.I := by
    rw [← hRepZero, map_sub, map_mul, hq, sub_self]
  exact Submodule.mem_sup.2 ⟨a - Q * f, hQ, Q * f, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩

theorem derivation_aeval_chain_rule5 {K : Type} [Field K] [Algebra k K] {n : ℕ} (D : Derivation k K K) (s : Fin n → K)
    (P : MvPolynomial (Fin n) k) : D (aeval s P) = ∑ b, aeval s (pderiv b P) * D (s b) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (aeval s), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl; intros; ring

theorem total_degree_pderiv_lt {n : ℕ} (β : MvPolynomial (Fin n) k) (a : Fin n) (h : pderiv a β ≠ 0) :
    (pderiv a β).totalDegree + 1 ≤ β.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (pderiv a β).support := by
    by_contra hc; push Not at hc; exact h (by ext m; simpa using hc m)
  have key : ∀ m ∈ (pderiv a β).support, (m.sum fun _ e => e) + 1 ≤ β.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single a 1 ∈ β.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    have := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  have : (pderiv a β).totalDegree ≤ β.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem irreducible_not_dvd_pderiv {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) (a : Fin n)
    (h : β ∣ pderiv a β) : pderiv a β = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simp [hr])
  have h1 := total_degree_pderiv_lt β a h0
  rw [hr, totalDegree_mul_of_isDomain hβ.ne_zero hr0] at h1
  omega

theorem coeff_eq_zero_of_pderiv_eq_zero {n : ℕ} {β : MvPolynomial (Fin n) k} (h : ∀ a, pderiv a β = 0)
    (m : Fin n →₀ ℕ) (hm : m ∈ β.support) (i : Fin n) : ((m i : ℕ) : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have h2 := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
  rw [h i, ← hm'] at h2
  have h2' : β.coeff m * (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : k) = 0 := by rw [← h2]; simp
  rw [mem_support_iff] at hm
  have h3 : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : k) + 1 = 0 := by
    rcases mul_eq_zero.1 h2' with h4 | h4
    · exact absurd h4 hm
    · exact h4
  have h5 : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
  rw [← h5]; push_cast; exact h3

theorem exists_pderiv_not_dvd {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) : ∃ a, ¬ β ∣ pderiv a β := by
  classical
  by_contra hc
  push Not at hc
  have hz : ∀ a, pderiv a β = 0 := fun a => irreducible_not_dvd_pderiv hβ a (hc a)
  have hzAux := coeff_eq_zero_of_pderiv_eq_zero hz
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · set p := ringChar k with hpDef
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
    have hdvd : ∀ m ∈ β.support, ∀ i, p ∣ m i := fun m hm i =>
      (CharP.cast_eq_zero_iff k p _).1 (hzAux m hm i)
    let r : k → k := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    have hr : ∀ c, r c ^ p = c := fun c => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    let g : MvPolynomial (Fin n) k :=
      ∑ m ∈ β.support, monomial (Finsupp.mapRange (fun e => e / p) (by simp) m) (r (β.coeff m))
    have hg : g ^ p = β := by
      simp only [g]
      rw [sum_pow_char]
      conv_rhs => rw [← β.support_sum_monomial_coeff]
      apply Finset.sum_congr rfl
      intro m hm
      have hMapMonic4 : p • Finsupp.mapRange (fun e => e / p) (by simp) m = m := by
        ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
      rw [monomial_pow, hr, hMapMonic4]
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : β = g * g ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg]
    rcases hβ.isUnit_or_isUnit hsplit with hu | hu
    · exact hβ.not_isUnit (hg ▸ hu.pow p)
    · have hu' : IsUnit g := (isUnit_pow_iff (by omega)).1 hu
      exact hβ.not_isUnit (hg ▸ hu'.pow p)
  · have : CharP k 0 := hp ▸ ringChar.charP k
    have hm0 : ∀ m ∈ β.support, m = 0 := by
      intro m hm; ext i
      exact Nat.eq_zero_of_zero_dvd ((CharP.cast_eq_zero_iff k 0 _).1 (hzAux m hm i))
    have hC : β = C (β.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · by_contra hNonzero
        exact h0 (hm0 m (mem_support_iff.2 hNonzero)).symm
    have hc0 : β.coeff 0 ≠ 0 := by
      intro h0; rw [h0, C_0] at hC; exact hβ.ne_zero hC
    exact hβ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.2 hc0).map C)


theorem aeval_ne_zero_of_independent {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    {x : K} (hx : x ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    x ∈ Algebra.adjoin k (Set.range s) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have hi' : IsIntegral (Algebra.adjoin k (Set.range s)) (⟨x, hx⟩ : adjoin k (Set.range s)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K)
      (algebraMap (adjoin k (Set.range s)) K).injective]
    exact hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  have h2 : (y : K) = x := congrArg Subtype.val hy
  rw [← h2]
  exact y.2

theorem place_aeval_valuation_le_one {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : IndexSet k K}
    (hs0 : ∀ i, v.OrderGE (s i) 0) (a : Algebra.adjoin k (Set.range s)) : v.OrderGE (a : K) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  rw [← hr]
  exact IndexSet.OrderGE.aeval hs0 r

theorem place_aeval_small_iff_mem {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : IndexSet k K}
    (hs0 : ∀ i, v.OrderGE (s i) 0) {z : K} (hz : IsIntegral (Algebra.adjoin k (Set.range s)) z) : v.OrderGE z 0 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range s), v.val (a : K) ≤ 1 := fun a =>
    v.ordGe_zero_iff.1 (place_aeval_valuation_le_one hs0 a)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) v.val.integer :=
    (RingHom.codRestrict (algebraMap (Algebra.adjoin k (Set.range s)) K) v.val.integer (fun a => hA a)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) v.val.integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral v.val.integer z := hz.tower_top
  have h2 := Valuation.Integers.mem_of_integral (Valuation.integer.integers v.val) h1
  exact v.ordGe_zero_iff.2 h2

theorem place_aeval_unit_of_not_mem {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : IndexSet k K}
    (hs0 : ∀ i, v.OrderGE (s i) 0) (D : Derivation k K K) (hD : ∀ j, v.OrderGE (D (s j)) 0) (a : Algebra.adjoin k (Set.range s)) :
    v.OrderGE (D (a : K)) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  have hr' : aeval s r = (a : K) := hr
  rw [← hr', derivation_aeval_chain_rule5]
  apply IndexSet.OrderGE.sum2
  intro b _
  simpa using (IndexSet.OrderGE.aeval hs0 (pderiv b r)).mul (hD b)

theorem independent_aeval_factorization {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] {v : IndexSet k K}
    (hWitness : isDivisorialOver s v) (D : Derivation k K K) (hD : ∀ j, v.OrderGE (D (s j)) 0) :
    ∃ c : ℕ, ∀ g, v.OrderGE g 0 → v.OrderGE (D g) (-c) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have _ : IsNoetherianRing (Algebra.adjoin k (Set.range s)) :=
    isNoetherianRing_of_ringEquiv _ hs.aevalEquiv.toRingEquiv
  have hfin : Module.Finite (Algebra.adjoin k (Set.range s)) (integralClosure (Algebra.adjoin k (Set.range s)) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K
      (integralClosure (Algebra.adjoin k (Set.range s)) K)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let c : ℕ := ∑ z ∈ S, (-(v.ord2 (D (z : K)))).toNat
  have hz : ∀ z ∈ S, v.OrderGE (D (z : K)) (-c) := by
    intro z hzLeS
    rw [IndexSet.ordGe_iff]
    by_cases h0 : D (z : K) = 0
    · exact Or.inl h0
    · right
      have h1 : (-(v.ord2 (D (z : K)))).toNat ≤ c :=
        Finset.single_le_sum (f := fun z : integralClosure (Algebra.adjoin k (Set.range s)) K =>
          (-(v.ord2 (D (z : K)))).toNat) (fun _ _ => Nat.zero_le _) hzLeS
      have h2 : -(v.ord2 (D (z : K))) ≤ ((-(v.ord2 (D (z : K)))).toNat : ℤ) := Int.self_le_toNat _
      omega
  have hint : ∀ b, IsIntegral (Algebra.adjoin k (Set.range s)) b → v.OrderGE (D b) (-c) := by
    intro b hb
    have hmem : (⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) ∈
        Submodule.span (Algebra.adjoin k (Set.range s)) (S : Set _) := by
      rw [hS]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hmem
    have hb' : b = ∑ z ∈ S, ((f z : Algebra.adjoin k (Set.range s)) : K) * (z : K) := by
      have := congrArg Subtype.val hf
      calc b = ((⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) : K) := rfl
        _ = _ := by rw [← this]; simp [Algebra.smul_def]
    rw [hb', map_sum]
    apply IndexSet.OrderGE.sum2
    intro z hzLeS
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply IndexSet.OrderGE.add
    · simpa using (place_aeval_valuation_le_one hWitness.1 (f z)).mul (hz z hzLeS)
    · have h3 := (place_aeval_small_iff_mem hWitness.1 z.2).mul (place_aeval_unit_of_not_mem hWitness.1 D hD (f z))
      exact h3.mono (by simp)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨s', hSLeOne, hsVal, hsSpec3⟩ := exists_uniformizing_element s hWitness hg
  have hsNe5 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hSLeOne; exact zero_ne_one hSLeOne
  have key : s' * D g = D (s' * g) - g * D s' := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hNegOne2 : v.OrderGE (s' * D g) (0 + -(c : ℤ)) := by
    rw [key, zero_add]
    apply IndexSet.OrderGE.sub2 (hint _ hsSpec3)
    have := hg.mul (hint _ hsVal)
    simpa using this
  refine IndexSet.OrderGE.of_const_mul_error hNegOne2 ?_
  rw [zero_add, IndexSet.ordGe_one_iff, hSLeOne]
  exact lt_irrefl 1

theorem valuation_power_in_intermediate_field {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : IndexSet k K} {v₀ : IndexSet k F} (h : liesOverWithRamification F.val v v₀ e) (x : F) : v.ord2 (x : K) = e * v₀.ord2 x := h.2 x

theorem ramification_index_dvd_order {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : IndexSet k K} {v₀ : IndexSet k F} (h : liesOverWithRamification F.val v v₀ e) {x : F} (hx : v.OrderGE (x : K) 0) : v₀.OrderGE x 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx0 : (x : K) ≠ 0 := fun h' => h0 (Subtype.ext h')
  rw [v.ordGe_iff_le_ord hx0, valuation_power_in_intermediate_field h] at hx
  rw [v₀.ordGe_iff_le_ord h0]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  nlinarith

theorem aeval_mem_adjoin_range7 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K)
    (Q : MvPolynomial (Fin n) k) : aeval s Q ∈ adjoin k (Set.range s) := by
  have : aeval s Q ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ this

theorem independent_adjoin_fraction_repr {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {x : adjoin k (Set.range s)}
    (hx : IsIntegral (Algebra.adjoin k (Set.range
      (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))))) x) :
    ∃ P : MvPolynomial (Fin n) k, aeval s P = x := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hMapEq12 : (Algebra.adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = Algebra.adjoin k (Set.range s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hmem : ∀ a : Algebra.adjoin k (Set.range t),
      ((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range s)))) a ∈ Algebra.adjoin k (Set.range s) := by
    intro a; rw [← hMapEq12]; exact Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  have hi := IsIntegral.map_of_comp_eq (((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap _ (adjoin k (Set.range s)))).codRestrict _ hmem)
    (adjoin k (Set.range s)).val.toRingHom (RingHom.ext fun a => rfl) hx
  have hx' := aeval_ne_zero_of_independent hs (x := (x : K)) x.2 hi
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  exact ⟨P, hP⟩

theorem adjoin_range_eq_fraction_field {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))) = ⊤ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hMapEq12 : (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = adjoin k (Set.range s) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val := by rw [hMapEq12]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem finite_dimensional_adjoin_self {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    FiniteDimensional (adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))))
      (adjoin k (Set.range s)) := by
  rw [adjoin_range_eq_fraction_field (k := k) s]
  have : Module.Free (⊤ : IntermediateField k (adjoin k (Set.range s))) (adjoin k (Set.range s)) :=
    Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)

theorem finite_extension_valuation_bound {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : IndexSet k K} (hWitness : isDivisorialOver s v)
    {v₀ : IndexSet k (adjoin k (Set.range s))} (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) :
    isDivisorialOver (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))) v₀ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  refine ⟨fun i => ramification_index_dvd_order h (hWitness.1 i), ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_residue_map_of_liesOver _ h
  have hTransDegEq : translateWitt k (Set.range fun i => reduce2 v₀ (t i)) = translateWitt k (Set.range fun i => reduce2 v (s i)) := by
    unfold translateWitt
    have hr : (Set.range fun i => reduce2 v (s i)) = ψ '' Set.range (fun i => reduce2 v₀ (t i)) := by
      rw [← Set.range_comp]; congr 1; funext i; simp only [Function.comp_apply, hψ]; rfl
    rw [hr, ← IntermediateField.adjoin_map]
    exact (IntermediateField.equivMap _ ψ).trdeg_eq
  rw [hTransDegEq, hWitness.2, ← trdeg_add_eq k (adjoin k (Set.range s)) (A := K), trdeg_eq_zero (R := adjoin k (Set.range s)) (A := K), add_zero]

theorem independent_ramification_bound {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : IndexSet k K} (hWitness : isDivisorialOver s v) {v₀ : IndexSet k (adjoin k (Set.range s))}
    (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) {g : K} (hg : g ∈ adjoin k (Set.range s)) (hg0 : v.OrderGE g 0) :
    ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ g = aeval s P / aeval s Q := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hvt : isDivisorialOver t v₀ := finite_extension_valuation_bound hWitness h
  have : FiniteDimensional (adjoin k (Set.range t)) (adjoin k (Set.range s)) := finite_dimensional_adjoin_self (k := k) s
  have hDominates : v₀.OrderGE ⟨g, hg⟩ 0 := ramification_index_dvd_order h hg0
  obtain ⟨s', hSLeOne, hsVal, hsSpec3⟩ := exists_uniformizing_element t hvt hDominates
  obtain ⟨Q, hQ⟩ := independent_adjoin_fraction_repr hs hsVal
  obtain ⟨P, hP⟩ := independent_adjoin_fraction_repr hs hsSpec3
  have hsNe5 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hSLeOne; exact zero_ne_one hSLeOne
  have hsNe : (s' : K) ≠ 0 := fun h' => hsNe5 (Subtype.ext h')
  refine ⟨P, Q, ?_, ?_⟩
  · rw [hQ, v.val_eq_measure hsNe, valuation_power_in_intermediate_field h]
    simp [IndexSet.ord2, hSLeOne]
  · rw [hP, hQ]
    push_cast
    field_simp

theorem algebraicIndependent_aeval_ne_zero {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) : aeval s Q ≠ 0 :=
  fun h0 => hQ (hs.eq_zero_of_aeval_eq_zero Q h0)

theorem exists_parameter_of_ramification {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : IndexSet k K} (hWitness : ∀ i, v.OrderGE (s i) 0) {v₀ : IndexSet k (adjoin k (Set.range s))}
    (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) :
    ∃ m : ℕ, v.ord2 (aeval s Q) = e * m := by
  have hNonzero := algebraicIndependent_aeval_ne_zero hs hQ
  have hmem := aeval_mem_adjoin_range7 (k := k) s Q
  have h1 : v.ord2 (aeval s Q) = e * v₀.ord2 ⟨aeval s Q, hmem⟩ := valuation_power_in_intermediate_field h ⟨aeval s Q, hmem⟩
  have h2 : 0 ≤ v.ord2 (aeval s Q) := (v.ordGe_iff_le_ord hNonzero).1 (IndexSet.OrderGE.aeval hWitness Q)
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have h3 : 0 ≤ v₀.ord2 ⟨aeval s Q, hmem⟩ := by nlinarith
  refine ⟨(v₀.ord2 ⟨aeval s Q, hmem⟩).toNat, ?_⟩
  rw [h1, Int.toNat_of_nonneg h3]

theorem exists_separating_partial {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : IndexSet k K} (hWitness : ∀ i, v.OrderGE (s i) 0) (P : MvPolynomial (Fin n) k) :
    P ≠ 0 → 0 < v.ord2 (aeval s P) → ∃ β, Prime β ∧ β ∣ P ∧ 0 < v.ord2 (aeval s β) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hpos
    obtain ⟨u, rfl⟩ := hx
    have h1 : aeval s (u : MvPolynomial (Fin n) k) ≠ 0 := algebraicIndependent_aeval_ne_zero hs u.ne_zero
    have h2 : aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) ≠ 0 :=
      algebraicIndependent_aeval_ne_zero hs (u⁻¹).ne_zero
    have hu : aeval s (u : MvPolynomial (Fin n) k) * aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg v.ord2 hu
    rw [v.order_mul6 h1 h2, IndexSet.order_one6] at h3
    have h4 := (v.ordGe_iff_le_ord h2).1 (IndexSet.OrderGE.aeval hWitness _)
    omega
  | h₃ a p ha hp ih =>
    intro hpa hpos
    have hp0 := algebraicIndependent_aeval_ne_zero hs hp.ne_zero
    have ha0 := algebraicIndependent_aeval_ne_zero hs ha
    rw [map_mul, v.order_mul6 hp0 ha0] at hpos
    by_cases hpp : 0 < v.ord2 (aeval s p)
    · exact ⟨p, hp, dvd_mul_right p a, hpp⟩
    · have : 0 < v.ord2 (aeval s a) := by omega
      obtain ⟨β, hβ, hBeta2, hBetaP⟩ := ih ha this
      exact ⟨β, hβ, dvd_mul_of_dvd_right hBeta2 p, hBetaP⟩

theorem exists_ramification_relation {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : IndexSet k K} (hWitness : isDivisorialOver s v) {v₀ : IndexSet k (adjoin k (Set.range s))}
    (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) :
    ∃ (β : MvPolynomial (Fin n) k) (a : Fin n), aeval s β ≠ 0 ∧ v.ord2 (aeval s β) = e ∧ v.val (aeval s (pderiv a β)) = 1 := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have hu0 := v₀.uniformizer_ne_zero3
  have huNe : ((v₀.uniformizer : adjoin k (Set.range s)) : K) ≠ 0 := fun h' => hu0 (Subtype.ext h')
  have hValEq2 : v.ord2 ((v₀.uniformizer : adjoin k (Set.range s)) : K) = e := by
    rw [valuation_power_in_intermediate_field h, IndexSet.ord_uniformizer, mul_one]
  obtain ⟨P₀, Q₀, hQ2, hPQ⟩ := independent_ramification_bound hs hWitness h (v₀.uniformizer).2
    ((v.ordGe_iff_le_ord huNe).2 (by rw [hValEq2]; exact he.le))
  have hQNe : aeval s Q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hQ2; exact zero_ne_one hQ2
  have hQ0Val : v.ord2 (aeval s Q₀) = 0 := by simp [IndexSet.ord2, hQ2]
  have hP0Eq : aeval s P₀ = ((v₀.uniformizer : adjoin k (Set.range s)) : K) * aeval s Q₀ := by
    rw [hPQ]; field_simp
  have hPNe : aeval s P₀ ≠ 0 := by rw [hP0Eq]; exact mul_ne_zero huNe hQNe
  have hP0Val : v.ord2 (aeval s P₀) = e := by rw [hP0Eq, v.order_mul6 huNe hQNe, hValEq2, hQ0Val, add_zero]
  have hPZeroNeZero : P₀ ≠ 0 := by rintro rfl; simp at hPNe
  obtain ⟨β, hβ, hStepLe, hBetaPos⟩ := exists_separating_partial hs hWitness.1 P₀ hPZeroNeZero (by rw [hP0Val]; exact he)
  have hBetaNe6 : aeval s β ≠ 0 := algebraicIndependent_aeval_ne_zero hs hβ.ne_zero
  obtain ⟨r, hr⟩ := hStepLe
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hPZeroNeZero hr
  have hParam := algebraicIndependent_aeval_ne_zero hs hr0
  have hBetaValLe : v.ord2 (aeval s β) ≤ e := by
    have h1 : v.ord2 (aeval s P₀) = v.ord2 (aeval s β) + v.ord2 (aeval s r) := by
      rw [hr, map_mul, v.order_mul6 hBetaNe6 hParam]
    have h2 := (v.ordGe_iff_le_ord hParam).1 (IndexSet.OrderGE.aeval hWitness.1 r)
    omega
  obtain ⟨m, hm⟩ := exists_parameter_of_ramification hs hWitness.1 h hβ.ne_zero
  have hBetaVal2 : v.ord2 (aeval s β) = e := by
    rw [hm] at hBetaPos hBetaValLe ⊢
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp at hBetaPos
        · rfl
      · have : (e : ℤ) * 2 ≤ e * m := by exact_mod_cast Nat.mul_le_mul_left e h2
        nlinarith
    subst hm1; simp
  have hdvd : ∀ Q, v.OrderGE (aeval s Q) 1 → β ∣ Q := by
    intro Q hQ
    by_cases hNeZero70 : Q = 0
    · simp [hNeZero70]
    have hParamQ := algebraicIndependent_aeval_ne_zero hs hNeZero70
    obtain ⟨param, hQSpec37⟩ := exists_parameter_of_ramification hs hWitness.1 h hNeZero70
    have h1 : 1 ≤ v.ord2 (aeval s Q) := (v.ordGe_iff_le_ord hParamQ).1 hQ
    have hQe : (e : ℤ) ≤ v.ord2 (aeval s Q) := by
      rw [hQSpec37] at h1 ⊢
      have : 1 ≤ param := by
        rcases Nat.eq_zero_or_pos param with h0 | h0
        · subst h0; simp at h1
        · exact h0
      have : (e : ℤ) * 1 ≤ e * param := by exact_mod_cast Nat.mul_le_mul_left e this
      linarith
    have hQuotMem : aeval s Q / aeval s β ∈ adjoin k (Set.range s) :=
      div_mem (aeval_mem_adjoin_range7 (k := k) s Q) (aeval_mem_adjoin_range7 (k := k) s β)
    have hDomQ : v.OrderGE (aeval s Q / aeval s β) 0 := by
      rw [v.ordGe_iff_le_ord (div_ne_zero hParamQ hBetaNe6), v.order_div2 hParamQ hBetaNe6]; omega
    obtain ⟨P', Q', hQPrimeEq, hy⟩ := independent_ramification_bound hs hWitness h hQuotMem hDomQ
    have hQPrimeNe : aeval s Q' ≠ 0 := by intro h0; rw [h0, map_zero] at hQPrimeEq; exact zero_ne_one hQPrimeEq
    have heq : aeval s (Q * Q') = aeval s (β * P') := by
      rw [map_mul, map_mul]
      field_simp at hy
      linear_combination hy
    have heq' : Q * Q' = β * P' := (algebraicIndependent_iff_injective_aeval.1 hs) heq
    rcases hβ.dvd_or_dvd ⟨P', heq'⟩ with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r', hr'⟩ := h'
      have hrNe2 : r' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr'; rw [hr', map_zero] at hQPrimeNe; exact hQPrimeNe rfl
      have hDecomp17 := algebraicIndependent_aeval_ne_zero hs hrNe2
      have h3 : v.ord2 (aeval s Q') = v.ord2 (aeval s β) + v.ord2 (aeval s r') := by
        rw [hr', map_mul, v.order_mul6 hBetaNe6 hDecomp17]
      have hQPrimeVal : v.ord2 (aeval s Q') = 0 := by simp [IndexSet.ord2, hQPrimeEq]
      have h4 := (v.ordGe_iff_le_ord hDecomp17).1 (IndexSet.OrderGE.aeval hWitness.1 r')
      omega
  obtain ⟨a, ha⟩ := exists_pderiv_not_dvd hβ.irreducible
  refine ⟨β, a, hBetaNe6, hBetaVal2, ?_⟩
  have h0 := IndexSet.OrderGE.aeval hWitness.1 (pderiv a β)
  have h1 : ¬ v.OrderGE (aeval s (pderiv a β)) 1 := fun h' => ha (hdvd _ h')
  rw [IndexSet.ordGe_zero_iff] at h0
  rw [IndexSet.ordGe_one_iff] at h1
  exact le_antisymm h0 (not_lt.1 h1)

theorem finite_extension_separable_of_char {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hp : ∀ p : ℕ, p.Prime → (p : E) = 0 → Module.finrank E L < p) : Algebra.IsSeparable E L := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := IsIntegral.of_finite E x
  have hirr := minpoly.irreducible hint
  have hIndexWeightEq : (minpoly E x).natDegree ≤ Module.finrank E L := minpoly.natDegree_le x
  have hpos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  obtain ⟨q, hq⟩ := CharP.exists E
  have := hq
  rcases CharP.char_is_prime_or_zero E q with hqp | hNeBot9
  · rcases Polynomial.separable_or q hirr with h | ⟨_, g, _, hg⟩
    · exact h
    · exfalso
      have h1 := hp q hqp (CharP.cast_eq_zero E q)
      have h2 : (minpoly E x).natDegree = g.natDegree * q := by rw [← hg, Polynomial.natDegree_expand]
      have hg0 : g.natDegree ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        omega
      have h3 : q ≤ g.natDegree * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hg0)
      omega
  · subst hNeBot9
    have := CharP.charP_to_charZero E
    exact hirr.separable

theorem independent_extension_separable {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] :
    ∃ D : Fin n → Derivation k K K, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  let F := adjoin k (Set.range s)
  let t : Fin n → F := fun i => ⟨s i, subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Algebra (MvPolynomial (Fin n) k) F := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) k) K := (aeval s).toRingHom.toAlgebra
  have hValEq14 : ∀ P : MvPolynomial (Fin n) k, ((aeval t P : F) : K) = aeval s P := by
    intro P
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) t F.val) P
    simpa [t] using this
  have : IsScalarTower (MvPolynomial (Fin n) k) F K := IsScalarTower.of_algebraMap_eq (fun P => (hValEq14 P).symm)
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have hinj : Function.Injective (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (algebraicIndependent_iff_injective_aeval).mp hs
  have : FaithfulSMul (MvPolynomial (Fin n) k) F := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q h => hinj ?_
    have h' := congrArg (fun z : F => (z : K)) h
    change ((aeval t P : F) : K) = ((aeval t Q : F) : K) at h'
    rwa [hValEq14, hValEq14] at h'
  have : IsFractionRing (MvPolynomial (Fin n) k) F := IsFractionRing.of_field (MvPolynomial (Fin n) k) F (fun z => by
    obtain ⟨r, q, h⟩ := (mem_adjoin_range_iff k s (z : K)).mp z.2
    refine ⟨r, q, Subtype.ext ?_⟩
    change (z : K) = ((aeval t r / aeval t q : F) : K)
    rw [IntermediateField.coe_div, hValEq14, hValEq14]
    exact h)
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors _)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := Algebra.FormallyEtale.comp _ F K
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨fun a => KaehlerDifferential.linearMapEquivDerivation k K (hbc.lift
    ((KaehlerDifferential.linearMapEquivDerivation k (MvPolynomial (Fin n) k)).symm
      (MvPolynomial.mkDerivation k (fun i => if a = i then (1 : K) else 0)))), fun a b => ?_⟩
  have hsEq4 : s b = algebraMap (MvPolynomial (Fin n) k) K (X b) := by
    change s b = aeval s (X b)
    simp
  rw [hsEq4]
  change hbc.lift _ (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin n) k) K, IsBaseChange.lift_eq]
  change Derivation.liftKaehlerDifferential _ (KaehlerDifferential.D k _ (X b)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

theorem finite_extension_degree_bound {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : IndexSet k K}
    {v₀ : IndexSet k (adjoin k (Set.range s))} (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) :
    ∃ ψ : ControlData v₀ →ₐ[k] ControlData v, (∀ a, ψ (reduce2 v₀ a) = reduce2 v ((adjoin k (Set.range s)).val a)) ∧ 0 < growthRate ψ ∧
      e * growthRate ψ ≤ Module.finrank (adjoin k (Set.range s)) K := by
  have hsep : Algebra.IsSeparable (adjoin k (Set.range s)) K := finite_extension_separable_of_char fun p hpr hp0 => hp p hpr (by
    have : algebraMap k (adjoin k (Set.range s)) (p : k) = 0 := by rw [map_natCast]; exact hp0
    exact (map_eq_zero_iff _ (algebraMap k (adjoin k (Set.range s))).injective).1 this)
  have key : ∀ E : IntermediateField k K, E = adjoin k (Set.range s) →
      Algebra.IsSeparable E K ∧ Module.finrank E K = Module.finrank (adjoin k (Set.range s)) K := by
    rintro E rfl; exact ⟨hsep, rfl⟩
  obtain ⟨hSep14, hrk⟩ := key (adjoin k (Set.range s)).val.fieldRange (fieldRange_val _)
  have hpos : 0 < growthRate (adjoin k (Set.range s)).val := by
    unfold growthRate; rw [hrk]; exact Module.finrank_pos
  obtain ⟨S, hSAbove, hSDistinct, hS1, hS2, hSBound, hSFour⟩ := exists_finset_places_above (adjoin k (Set.range s)).val hpos v₀
  obtain ⟨placeAbove, hee⟩ := (hS1 v e).1 h
  obtain ⟨ψ, hψ⟩ := exists_residue_map_of_liesOver (adjoin k (Set.range s)).val h
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hS2 v placeAbove ψ hψ]; exact hSBound v placeAbove
  · rw [hS2 v placeAbove ψ hψ, hee]
    have : hSAbove v * hSDistinct v ≤ ∑ w ∈ S, hSAbove w * hSDistinct w :=
      Finset.single_le_sum (f := fun w => hSAbove w * hSDistinct w) (fun _ _ => Nat.zero_le _) placeAbove
    rw [hSFour] at this
    unfold growthRate at this; rw [hrk] at this; exact this

theorem ramification_separability_bound {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : IndexSet k K}
    {v₀ : IndexSet k (adjoin k (Set.range s))} (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) : (e : k) ≠ 0 := by
  obtain ⟨ψ, -, hpos, hle⟩ := finite_extension_degree_bound hp h
  have he : 0 < e := h.1
  have hle' : e ≤ Module.finrank (adjoin k (Set.range s)) K := le_trans (Nat.le_mul_of_pos_right e hpos) hle
  intro h0
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · have hdvd : p ∣ e := (CharP.cast_eq_zero_iff k p e).1 h0
    have hlt := hp p hpr (CharP.cast_eq_zero k p)
    have := Nat.le_of_dvd he hdvd
    omega
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact (Nat.cast_ne_zero.2 he.ne') h0

theorem place_order_nonneg {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (y : placeRing v) :
    reduce2 v (y : K) = IsLocalRing.residue (placeRing v) y := by
  simp [reduce2, y.2]

theorem dominates_iterates_iff {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {g : K} :
    v.OrderGE g 0 ↔ g ∈ placeRing v := by
  rw [v.ordGe_zero_iff, Valuation.mem_valuationSubring_iff]

theorem is_unit_place_ring_iff {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (y : placeRing v) :
    IsUnit y ↔ v.val (y : K) = 1 := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : placeRing v => (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    by_contra hNonzero
    have hlt : v.val (y : K) < 1 := lt_of_le_of_ne hy1 hNonzero
    have h2 : v.val (y : K) * v.val (w : K) ≤ v.val (y : K) * 1 := by gcongr
    rw [← map_mul, hw', map_one, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  · intro h1
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hmem : (y : K)⁻¹ ∈ placeRing v := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hy0]

theorem place_residue_ne_zero_iff {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (y : placeRing v) :
    (IsLocalRing.residue (placeRing v) y = 0 → v.OrderGE (y : K) 1) ∧ (IsLocalRing.residue (placeRing v) y ≠ 0 → ¬ v.OrderGE (y : K) 1) := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  rw [v.ordGe_one_iff]
  constructor
  · intro h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      is_unit_place_ring_iff] at h0
    exact lt_of_le_of_ne hy1 h0
  · intro h0
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      is_unit_place_ring_iff] at h0
    rw [h0]; exact lt_irrefl _

theorem place_residue_polynomial_eval {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (q : Polynomial (placeRing v))
    (x₀ : placeRing v) : (q.map (SubringClass.subtype (placeRing v))).eval (x₀ : K) = ((q.eval x₀ : placeRing v) : K) ∧
      IsLocalRing.residue (placeRing v) (q.eval x₀) =
        (q.map (IsLocalRing.residue (placeRing v))).eval (IsLocalRing.residue (placeRing v) x₀) := by
  constructor
  · have := Polynomial.eval₂_hom (p := q) (SubringClass.subtype (placeRing v)) x₀
    rw [Polynomial.eval_map]; exact this
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem ramification_polynomial_relation {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} {v : IndexSet k K}
    {v₀ : IndexSet k (adjoin k (Set.range s))} (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) (a : adjoin k (Set.range s))
    (ha : v₀.OrderGE a 0) : v.OrderGE (a : K) 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hK : (a : K) ≠ 0 := by simpa using ha0
    rw [v.ordGe_iff_le_ord hK]; rw [v₀.ordGe_iff_le_ord ha0] at ha
    have h2 : v.ord2 (a : K) = e * v₀.ord2 a := h.2 a
    rw [h2]; exact mul_nonneg (Nat.cast_nonneg e) ha

theorem exists_separable_residue_relation {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : IndexSet k K} (hWitness : isDivisorialOver s v)
    {v₀ : IndexSet k (adjoin k (Set.range s))} (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) (x : K) (hx : v.OrderGE x 0) :
    ∃ f : Polynomial K, (∀ i, ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ f.coeff i = aeval s P / aeval s Q) ∧
      v.OrderGE (f.eval x) 1 ∧ ¬ v.OrderGE (f.derivative.eval x) 1 := by
  obtain ⟨ψ, hψ, hpos, hle⟩ := finite_extension_degree_bound hp h
  have : FiniteDimensional ψ.fieldRange (ControlData v) := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable ψ.fieldRange (ControlData v) := finite_extension_separable_of_char fun p hpr hp0 => by
    have hk : (p : k) = 0 := (map_eq_zero_iff (algebraMap k ψ.fieldRange) (algebraMap k ψ.fieldRange).injective).1
      (by rw [map_natCast]; exact hp0)
    have h1 := hp p hpr hk
    have h2 : growthRate ψ ≤ e * growthRate ψ := Nat.le_mul_of_pos_left _ h.1
    exact lt_of_le_of_lt (le_trans h2 hle) h1
  have hx' : x ∈ placeRing v := (dominates_iterates_iff v).1 hx
  let x₀ : placeRing v := ⟨x, hx'⟩
  have hMinSep : (minpoly ψ.fieldRange (IsLocalRing.residue (placeRing v) x₀)).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hρ : ∀ z : placeRing v₀, ((z : adjoin k (Set.range s)) : K) ∈ placeRing v := fun z =>
    (dominates_iterates_iff v).1 (ramification_polynomial_relation h _ ((dominates_iterates_iff v₀).2 z.2))
  let g : placeRing v₀ →+* K := (algebraMap (adjoin k (Set.range s)) K).comp (SubringClass.subtype (placeRing v₀))
  let ρ : placeRing v₀ →+* placeRing v := g.codRestrict (placeRing v) hρ
  let τ : placeRing v₀ →+* ControlData v := ψ.toRingHom.comp (IsLocalRing.residue (placeRing v₀))
  have hτ : (IsLocalRing.residue (placeRing v)).comp ρ = τ := by
    ext z
    simp only [RingHom.comp_apply]
    rw [← place_order_nonneg]
    have h3 := place_order_nonneg v₀ z
    change reduce2 v ((z : adjoin k (Set.range s)) : K) = ψ (IsLocalRing.residue (placeRing v₀) z)
    rw [← h3]; exact (hψ _).symm
  have hlift : (minpoly ψ.fieldRange (IsLocalRing.residue (placeRing v) x₀)).map (algebraMap ψ.fieldRange (ControlData v)) ∈
      Polynomial.lifts τ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [Polynomial.coeff_map]
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 ((minpoly ψ.fieldRange (IsLocalRing.residue (placeRing v) x₀)).coeff i).2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hy⟩
  obtain ⟨f₀, hf₀⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨(f₀.map ρ).map (SubringClass.subtype (placeRing v)), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨P, Q, hQ, hPQ⟩ := independent_ramification_bound hs hWitness h
      (g := (((f₀.coeff i : placeRing v₀) : adjoin k (Set.range s)) : K)) (SetLike.coe_mem _)
      ((dominates_iterates_iff v).2 (hρ _))
    exact ⟨P, Q, hQ, hPQ⟩
  · obtain ⟨h1, h2⟩ := place_residue_polynomial_eval v (f₀.map ρ) x₀
    have hEval51 : ((f₀.map ρ).map (SubringClass.subtype (placeRing v))).eval x = _ := h1
    rw [hEval51]
    apply (place_residue_ne_zero_iff v _).1
    rw [h2, Polynomial.map_map, hτ, hf₀, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  · rw [Polynomial.derivative_map]
    obtain ⟨h1, h2⟩ := place_residue_polynomial_eval v (f₀.map ρ).derivative x₀
    have hEval51 : ((f₀.map ρ).derivative.map (SubringClass.subtype (placeRing v))).eval x = _ := h1
    rw [hEval51]
    apply (place_residue_ne_zero_iff v _).2
    rw [h2, ← Polynomial.derivative_map, Polynomial.map_map, hτ, hf₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact hMinSep.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem derivation_polynomial_eval {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = f.derivative.eval x * D x + f.sum (fun i a => D a * x ^ i) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  simp only [Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem exists_uniformizer_power_unit {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {b : K} {e : ℕ} (h0 : b ≠ 0)
    (hOrd : v.ord2 b = e) : b / v.uniformizer ^ e ≠ 0 ∧ v.ord2 (b / v.uniformizer ^ e) = 0 ∧ v.OrderGE (b / v.uniformizer ^ e) 0 ∧
      v.val (b / v.uniformizer ^ e) = 1 ∧ b = v.uniformizer ^ e * (b / v.uniformizer ^ e) := by
  have hu := v.uniformizer_ne_zero3
  have hw : b / v.uniformizer ^ e ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hu)
  have ho : v.ord2 (b / v.uniformizer ^ e) = 0 := by
    rw [v.order_div2 h0 (pow_ne_zero _ hu), v.order_pow_mul, IndexSet.ord_uniformizer, hOrd]; ring
  refine ⟨hw, ho, (v.ordGe_iff_le_ord hw).2 ho.ge, ?_, ?_⟩
  · rw [v.val_eq_measure hw, ho]; rfl
  · field_simp

theorem derivation_pow_mul {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (π w : K) (e : ℕ) :
    D (π ^ e * w) = π ^ e * D w + (e : K) * w * π ^ (e - 1) * D π := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem valuation_derivation_pow_mul {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (D : Derivation k K K)
    (hD : ∀ g, v.OrderGE g 0 → v.OrderGE (D g) 0) {b : K} {e : ℕ} (he : 0 < e) (h0 : b ≠ 0) (hOrd : v.ord2 b = e) :
    v.OrderGE (D b) ((e : ℤ) - 1) := by
  obtain ⟨hw, -, hw0, -, hb⟩ := exists_uniformizer_power_unit v h0 hOrd
  rw [hb, derivation_pow_mul]
  have hCoeffNe16 : v.OrderGE v.uniformizer 0 := (v.ordGe_iff_le_ord v.uniformizer_ne_zero3).2 (by simp)
  have hUnifOne : v.OrderGE v.uniformizer 1 := (v.ordGe_iff_le_ord v.uniformizer_ne_zero3).2 (by simp)
  refine IndexSet.OrderGE.add ?_ ?_
  · have := (hUnifOne.pow e).mul (hD _ hw0)
    exact this.mono (by push_cast; omega)
  · have h1 : v.OrderGE ((e : K) * (b / v.uniformizer ^ e)) 0 := by
      have := (v.ordGe_zero_algebraMap (e : k)).mul hw0
      simpa using this
    have h2 := (h1.mul (hUnifOne.pow (e - 1))).mul (hD _ hCoeffNe16)
    exact h2.mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)

theorem valuation_derivation_parameter {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (D : Derivation k K K) {b : K} {e : ℕ}
    (he : 0 < e) (heNe : (e : k) ≠ 0) (h0 : b ≠ 0) (hOrd : v.ord2 b = e) (hDerivOrd : v.OrderGE (D b) ((e : ℤ) - 1)) :
    ∀ c : ℕ, 1 ≤ c → (∀ g, v.OrderGE g 0 → v.OrderGE (D g) (-c)) → v.OrderGE (D v.uniformizer) (1 - c) := by
  intro c hc hb
  obtain ⟨hw, hwo, hw0, -, hbe⟩ := exists_uniformizer_power_unit v h0 hOrd
  set w := b / v.uniformizer ^ e
  have hUnifOne : v.OrderGE v.uniformizer 1 := (v.ordGe_iff_le_ord v.uniformizer_ne_zero3).2 (by simp)
  have key : (e : K) * w * v.uniformizer ^ (e - 1) * D v.uniformizer = D b - v.uniformizer ^ e * D w := by
    conv_rhs => rw [hbe, derivation_pow_mul]
    ring
  have hNegOne2 : v.OrderGE ((e : K) * w * v.uniformizer ^ (e - 1) * D v.uniformizer) (((e : ℤ) - 1) + (1 - c)) := by
    rw [key]
    refine IndexSet.OrderGE.sub2 (hDerivOrd.mono (by omega)) ?_
    have := (hUnifOne.pow e).mul (hb w hw0)
    exact this.mono (by push_cast; omega)
  have hCastEq : (e : K) = algebraMap k K (e : k) := by simp
  have hDerivNe : (e : K) * w * v.uniformizer ^ (e - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hw) (pow_ne_zero _ v.uniformizer_ne_zero3)
    rw [hCastEq]; exact (map_ne_zero _).2 heNe
  have hUo : v.ord2 ((e : K) * w * v.uniformizer ^ (e - 1)) = (e : ℤ) - 1 := by
    have hc0 : (e : K) ≠ 0 := by rw [hCastEq]; exact (map_ne_zero _).2 heNe
    rw [v.order_mul6 (mul_ne_zero hc0 hw) (pow_ne_zero _ v.uniformizer_ne_zero3), v.order_mul6 hc0 hw, hwo, v.order_pow_mul,
      IndexSet.ord_uniformizer, hCastEq, IndexSet.order_algebra_map]
    push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
  refine IndexSet.OrderGE.of_const_mul_error hNegOne2 ?_
  rw [v.ordGe_iff_le_ord hDerivNe, hUo]; omega

theorem valuation_derivation_bound3 {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (D : Derivation k K K) (π : K)
    (hUnifOne : v.ord2 π = 1)
    (hS : ∀ x, v.OrderGE x 0 → ∃ f : Polynomial K, (∀ i, v.OrderGE (f.coeff i) 0 ∧ v.OrderGE (D (f.coeff i)) 0) ∧ v.OrderGE (f.eval x) 1 ∧
      ¬ v.OrderGE (f.derivative.eval x) 1)
    (hπ : ∀ c : ℕ, 1 ≤ c → (∀ g, v.OrderGE g 0 → v.OrderGE (D g) (-c)) → v.OrderGE (D π) (1 - c))
    (hfin : ∃ c : ℕ, ∀ g, v.OrderGE g 0 → v.OrderGE (D g) (-c)) : ∀ g, v.OrderGE g 0 → v.OrderGE (D g) 0 := by
  have hCoeffNe16 : π ≠ 0 := by
    intro h; rw [h, IndexSet.order_zero4] at hUnifOne; exact absurd hUnifOne (by decide)
  have step : ∀ c : ℕ, (∀ g, v.OrderGE g 0 → v.OrderGE (D g) (-((c + 1 : ℕ) : ℤ))) → ∀ g, v.OrderGE g 0 → v.OrderGE (D g) (-c) := by
    intro c hb x hx
    obtain ⟨f, hf, hfx, hf'⟩ := hS x hx
    have hPiStep := hπ (c + 1) (by omega) hb
    set y := f.eval x / π
    have hy : v.OrderGE y 0 := by
      by_cases h : f.eval x = 0
      · simp [y, h]
      rw [v.ordGe_iff_le_ord h] at hfx
      rw [v.ordGe_iff_le_ord (div_ne_zero h hCoeffNe16), v.order_div2 h hCoeffNe16, hUnifOne]; omega
    have hfy : f.eval x = π * y := by simp only [y]; field_simp
    have hsum : v.OrderGE (f.sum (fun i a => D a * x ^ i)) 0 := by
      rw [Polynomial.sum_def]
      refine IndexSet.OrderGE.sum2 fun i _ => ?_
      simpa using (hf i).2.mul (hx.pow i)
    have hPiDom : v.OrderGE π 1 := (v.ordGe_iff_le_ord hCoeffNe16).2 hUnifOne.ge
    have hDomEval : v.OrderGE (D (f.eval x)) (-c) := by
      rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine IndexSet.OrderGE.add ?_ ?_
      · exact (hPiDom.mul (hb y hy)).mono (by push_cast; omega)
      · exact (hy.mul hPiStep).mono (by push_cast; omega)
    have hDomProd : v.OrderGE (f.derivative.eval x * D x) (0 + -c) := by
      have e1 : f.derivative.eval x * D x = D (f.eval x) - f.sum (fun i a => D a * x ^ i) := by
        rw [derivation_polynomial_eval]; ring
      rw [e1, zero_add]
      exact hDomEval.sub2 (hsum.mono (by omega))
    exact IndexSet.OrderGE.of_const_mul_error hDomProd (by simpa using hf')
  obtain ⟨c, hc⟩ := hfin
  induction c with
  | zero => simpa using hc
  | succ c ih => exact ih (step c hc)

theorem adjugate_mul_vec_eq_det_smul {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : Fin n → K)
    (a : Fin n) : (M.updateCol a (M.mulVec g)).det = M.det * g a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec M (M.mulVec g)) a
  rw [Matrix.cramer_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [h]; simp

theorem one_mul_vec_apply {K : Type} [Field K] {n : ℕ} (a : Fin n) (x : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol a x).det = x a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (1 : Matrix (Fin n) (Fin n) K) x) a
  rw [Matrix.cramer_apply, Matrix.adjugate_one, Matrix.one_mulVec] at h
  exact h

theorem valuation_matrix_mul_vec_le {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (a : Fin n) (m : ℤ) (h1 : ∀ i j, j ≠ a → v.OrderGE (N i j) 0) (h2 : ∀ i, v.OrderGE (N i a) m) :
    v.OrderGE N.det m := by
  rw [Matrix.det_apply]
  refine IndexSet.OrderGE.sum2 fun σ _ => ?_
  have hp : v.OrderGE (∏ i, N (σ i) i) (∑ i, if i = a then m else 0) :=
    IndexSet.OrderGE.abelianProd fun i _ => by
      by_cases h : i = a
      · subst h; simpa using h2 (σ i)
      · simpa [h] using h1 (σ i) i h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hp
  · simpa [h, Units.smul_def] using hp.neg2

theorem derivation_place_ring_bound {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) (D : Derivation k K K) {n : ℕ}
    (s : Fin n → K) (hs0 : ∀ j, v.OrderGE (s j) 0) (hD : ∀ j, v.OrderGE (D (s j)) 0) (P Q : MvPolynomial (Fin n) k)
    (hQ : v.val (aeval s Q) = 1) : v.OrderGE (aeval s P / aeval s Q) 0 ∧ v.OrderGE (D (aeval s P / aeval s Q)) 0 := by
  have hNeZero70 : aeval s Q ≠ 0 := by intro h; rw [h, map_zero] at hQ; exact zero_ne_one hQ
  have hinv : v.OrderGE (aeval s Q)⁻¹ 0 := by
    rw [IndexSet.ordGe_zero_iff, map_inv₀, hQ, inv_one]
  have hNotLe8 : ∀ R : MvPolynomial (Fin n) k, v.OrderGE (D (aeval s R)) 0 := by
    intro R
    rw [derivation_aeval_chain_rule5]
    exact IndexSet.OrderGE.sum2 fun j _ => by simpa using (IndexSet.OrderGE.aeval hs0 (pderiv j R)).mul (hD j)
  have hP := IndexSet.OrderGE.aeval hs0 P
  have hQ' := IndexSet.OrderGE.aeval hs0 Q
  refine ⟨by simpa [div_eq_mul_inv] using hP.mul hinv, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine IndexSet.OrderGE.add ?_ ?_
  · have := hP.mul ((hinv.pow 2).mul (hNotLe8 Q))
    simpa using this.neg2
  · simpa using hinv.mul (hNotLe8 P)

theorem ramification_derivation_estimate {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : IndexSet k K} (hWitness : isDivisorialOver s v)
    {v₀} (h : liesOverWithRamification (adjoin k (Set.range s)).val v v₀ e) : (∀ D, CancelsOnSteps v D → v.OrderGE (base_scale_input D s) (e - 1)) ∧
      ∃ D, CancelsOnSteps v D ∧ base_scale_input D s ≠ 0 ∧ v.ord2 (base_scale_input D s) = e - 1 := by
  obtain ⟨β, a, hBetaNe6, hBetaDeriv, hga⟩ := exists_ramification_relation hs hWitness h
  have he : 0 < e := h.1
  have hs0 : ∀ j, v.OrderGE (s j) 0 := hWitness.1
  set g : Fin n → K := fun j => aeval s (pderiv j β) with hg
  have hg0 : ∀ j, v.OrderGE (g j) 0 := fun j => IndexSet.OrderGE.aeval hs0 _
  have hgaVal : v.val (g a) = 1 := hga
  have hgaAux : g a ≠ 0 := by intro h0; rw [h0, map_zero] at hgaVal; exact zero_ne_one hgaVal
  have hgVal : v.ord2 (g a) = 0 := by
    have h1 := (v.ordGe_iff_le_ord hgaAux).1 (hg0 a)
    have h2 : ¬ v.OrderGE (g a) 1 := by rw [IndexSet.ordGe_one_iff, hgaVal]; exact lt_irrefl _
    rw [v.ordGe_iff_le_ord hgaAux] at h2; omega
  have hUnifOne : v.OrderGE v.uniformizer 1 := (v.ordGe_iff_le_ord v.uniformizer_ne_zero3).2 (by simp)
  constructor
  · intro D hD
    have hDerivOrd : ∀ i, v.OrderGE (D i (aeval s β)) ((e : ℤ) - 1) := fun i =>
      valuation_derivation_pow_mul v (D i) (fun x hx => hD i x hx) he hBetaNe6 hBetaDeriv
    set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D i (s j) with hM
    have hMg : M.mulVec g = fun i => D i (aeval s β) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, g, Matrix.of_apply, derivation_aeval_chain_rule5, mul_comm]
    have hNegOne2 : v.OrderGE (M.updateCol a (M.mulVec g)).det ((e : ℤ) - 1) := by
      refine valuation_matrix_mul_vec_le v _ a _ (fun i j hj => ?_) (fun i => ?_)
      · rw [Matrix.updateCol_ne hj]; exact hD i _ (hs0 j)
      · rw [Matrix.updateCol_self, hMg]; exact hDerivOrd i
    rw [adjugate_mul_vec_eq_det_smul] at hNegOne2
    show v.OrderGE M.det _
    refine IndexSet.OrderGE.of_const_mul_error (m := 0) (u := g a) ?_ ?_
    · rw [zero_add, mul_comm]; exact hNegOne2
    · rw [zero_add, v.ordGe_iff_le_ord hgaAux, hgVal]; omega
  · have : Algebra.IsSeparable (adjoin k (Set.range s)) K := finite_extension_separable_of_char fun p hp' h0 =>
      hp p hp' ((algebraMap k (adjoin k (Set.range s))).injective (by rw [map_natCast, map_zero]; exact h0))
    obtain ⟨d, hd⟩ := independent_extension_separable hs
    have heNe := ramification_separability_bound hp h
    have hInvDom : v.OrderGE (g a)⁻¹ 0 := by rw [IndexSet.ordGe_zero_iff, map_inv₀, hgaVal, inv_one]
    let x : Fin n → K := fun i => if i = a then v.uniformizer ^ (e - 1) * (g a)⁻¹ else -(g i * (g a)⁻¹)
    let D : Fin n → Derivation k K K := fun i =>
      if i = a then (v.uniformizer ^ (e - 1) * (g a)⁻¹) • d a else d i - (g i * (g a)⁻¹) • d a
    have hDs : ∀ i j, D i (s j) = (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) K) a x) i j := by
      intro i j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · subst hi; simp [D, x, hd]
        · simp [D, x, hd, hi]
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        by_cases hi : i = a
        · subst hi; simp [D, hd, Ne.symm hj]
        · simp [D, hd, hi, Ne.symm hj]
    have hDomDs : ∀ i j, v.OrderGE (D i (s j)) 0 := by
      intro i j
      rw [hDs]
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · simp only [x, hi, ite_true]
          exact ((hUnifOne.pow (e - 1)).mono (by positivity)).mul hInvDom |>.mono (by simp)
        · simp only [x, hi, ite_false]
          exact ((hg0 i).mul hInvDom).neg2.mono (by simp)
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        split_ifs
        · exact v.ordGe_zero_one
        · exact v.order_ge_zero_left 0
    have hDerivEq : ∀ b, d b (aeval s β) = g b := by
      intro b
      rw [derivation_aeval_chain_rule5]
      simp [hd, g]
    have hDerivDom : ∀ i, v.OrderGE (D i (aeval s β)) ((e : ℤ) - 1) := by
      intro i
      by_cases hi : i = a
      · subst hi
        have : D i (aeval s β) = v.uniformizer ^ (e - 1) := by
          simp only [D, ite_true, Derivation.smul_apply, hDerivEq, smul_eq_mul]
          field_simp
        rw [this]
        exact (hUnifOne.pow (e - 1)).mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)
      · have : D i (aeval s β) = 0 := by
          simp only [D, hi, ite_false, Derivation.sub_apply, Derivation.smul_apply, hDerivEq, smul_eq_mul]
          field_simp; ring
        rw [this]; exact v.order_ge_zero_left _
    have hDetEq : base_scale_input D s = v.uniformizer ^ (e - 1) * (g a)⁻¹ := by
      unfold base_scale_input
      have : (Matrix.of fun i j => D i (s j)) = Matrix.updateCol 1 a x := by
        ext i j; exact hDs i j
      rw [this, one_mul_vec_apply]; simp [x]
    refine ⟨D, fun i y hy => ?_, ?_, ?_⟩
    · refine valuation_derivation_bound3 v (D i) v.uniformizer v.ord_uniformizer (fun z hz => ?_)
        (valuation_derivation_parameter v (D i) he heNe hBetaNe6 hBetaDeriv (hDerivDom i)) (independent_aeval_factorization hs hWitness (D i) (hDomDs i)) y hy
      obtain ⟨f, hCoeffZero35, hfx, hf'⟩ := exists_separable_residue_relation hs hp hWitness h z hz
      refine ⟨f, fun l => ?_, hfx, hf'⟩
      obtain ⟨P, Q, hQ, hc⟩ := hCoeffZero35 l
      rw [hc]
      exact derivation_place_ring_bound v (D i) s hs0 (hDomDs i) P Q hQ
    · rw [hDetEq]; exact mul_ne_zero (pow_ne_zero _ v.uniformizer_ne_zero3) (inv_ne_zero hgaAux)
    · rw [hDetEq, v.order_mul6 (pow_ne_zero _ v.uniformizer_ne_zero3) (inv_ne_zero hgaAux), v.order_pow_mul, IndexSet.ord_uniformizer, IndexSet.order_inv2,
        hgVal]
      push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
def JacobianCondition (S : PolarizedDynamicalSystem k) (δ J : S.R) : Prop := δ ∉ S.I ∧ J ∉ S.I ∧ ∃ (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
  (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R), J = N.det ∧ (∀ s, g s ∈ S.I) ∧ ∀ b i,
    δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i - ∑ s, c b s * pderiv i (g s) ∈ S.I
theorem pderiv_rename_inl_inr2 {k : Type} [Field k] {n M : ℕ} (c : MvPolynomial (Fin n) k) (j' : Fin M) :
    pderiv (Sum.inr j') ((rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, pderiv_X]
    simp [Pi.single_apply]

theorem pderiv_polynomial_substitution {k : Type} [Field k] {n M : ℕ} (χ : Polynomial (MvPolynomial (Fin n) k)) (j j' : Fin M) :
    pderiv (Sum.inr j') (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
      (X (Sum.inr j))) = if j = j' then (Polynomial.derivative χ).eval₂
        (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j)) else 0 := by
  induction χ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz]
    have h0 := pderiv_rename_inl_inr2 (M := M) c j'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0 ⊢
    rw [h0, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, RingHom.coe_coe, map_mul, map_natCast]
      ring
    · simp [Pi.single_apply, Ne.symm h]

theorem exists_coordinate_relation {k : Type} [Field k] [CharZero k] (S : PolarizedDynamicalSystem k) (j : Fin S.M) :
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k),
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I ∧
      (Polynomial.derivative χ).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (X (Sum.inr j)) ∉ S.I := by
  classical
  have hex : ∃ m : ℕ, ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), χ ≠ 0 ∧ χ.natDegree = m ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I := by
    obtain ⟨χ, hm, h⟩ := S.integral j
    exact ⟨_, χ, hm.ne_zero, rfl, h⟩
  obtain ⟨χ, hNonzero, hIndexWeightEq, hmem⟩ := Nat.find_spec hex
  refine ⟨χ, hmem, fun hd => ?_⟩
  by_cases h0 : χ.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hmem
    have hc := S.indep _ hmem
    apply hNonzero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  · have hDerivNe2 : Polynomial.derivative χ ≠ 0 := by
      intro h
      exact h0 (Polynomial.derivative_eq_zero.mp h)
    have hlt := Polynomial.natDegree_derivative_lt h0
    have hBelowFind := Nat.find_min' hex ⟨_, hDerivNe2, rfl, hd⟩
    omega

theorem derivation_mv_aeval {κ σ K : Type} [CommRing κ] [Fintype σ] [CommRing K] [Algebra κ K]
    (D : Derivation κ K K) (y : σ → K) (P : MvPolynomial σ κ) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      map_one, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [pderiv_X]
      · intro b _ hb
        simp [pderiv_X, Pi.single_apply, Ne.symm hb]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_div3 {κ K : Type} [CommRing κ] [Field K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) (x : K) (p : Polynomial T) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a =>
    have ha : D (algebraMap T K a) = 0 := hT _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem derivation_eq_zero_of_algebraic3 {κ K : Type} [CommRing κ] [Field K] [CharZero K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) {x : K} (hx : IsIntegral T x) : D x = 0 := by
  have : CharZero T := ⟨fun a b h => by
    have := congrArg (fun z : T => (z : K)) h
    simpa using this⟩
  have hex : ∃ m : ℕ, ∃ p : Polynomial T, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨_, p, hm.ne_zero, rfl, hp⟩
  classical
  obtain ⟨p, hp0, hpd, hpx⟩ := Nat.find_spec hex
  by_contra hD
  have h1 := derivation_div3 D T hT x p
  rw [hpx, map_zero] at h1
  have h2 : Polynomial.aeval x (Polynomial.derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hD
  have hIndexWeightEq : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hpx hp0
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_apply] at hpx
    have : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : T) : K) = 0 := hpx
      exact_mod_cast this
    exact hp0 (by rw [this, map_zero])
  have hDPos14 : Polynomial.derivative p ≠ 0 := by
    intro h
    exact hIndexWeightEq (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt hIndexWeightEq
  have := Nat.find_min' hex ⟨_, hDPos14, rfl, h2⟩
  omega

theorem coordinate_relation_aeval {k : Type} [Field k] (S : PolarizedDynamicalSystem k) {K : Type} [Field K] [Algebra k K] (y : S.ι → K)
    (hy : S.On2 y) (a : Fin S.n) : IsIntegral (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) (y (.inl a)) := by
  by_contra hNonzero
  have hmem : y (.inl a) ∉ (integralClosure (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) K).toSubring := fun h => hNonzero h
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hmem
  push Not at hmem
  obtain ⟨⟨O, hs⟩, hO⟩ := hmem
  have hOver : Over k O := fun c => hs (Or.inr ⟨c, rfl⟩)
  have hp := S.pole K y O hOver hy
  have hL : maxValuation2 O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hs (Or.inl ⟨i, rfl⟩))
  have h1 : 1 < O.valuation (y (.inl a)) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hO
  have h2 : O.valuation (y (.inl a)) ≤ maxValuation2 O (fun i => y (.inl i)) :=
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ a)
  have h3 : 1 < max 1 (maxValuation2 O (fun i => y (.inl i))) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_right _ _)
  have h4 : 1 < max 1 (maxValuation2 O (fun i => y (.inl i))) ^ S.d := one_lt_pow₀ h3 (by have := S.two_le; omega)
  rw [← hp, max_eq_left hL] at h4
  exact lt_irrefl _ h4

theorem exists_coordinate_derivations {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] (a : Fin n) :
    ∃ D : Derivation k K K, ∀ b, D (algebraMap (MvPolynomial (Fin n) k) K (X b)) = if b = a then 1 else 0 := by
  let d : Derivation k (MvPolynomial (Fin n) k) K := MvPolynomial.mkDerivation k (fun b => if b = a then (1 : K) else 0)
  let L : Ω[K⁄k] →ₗ[K] K := (d.liftKaehlerDifferential.liftBaseChange K).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun b => ?_⟩
  show L (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, d, MvPolynomial.mkDerivation_X]

theorem fraction_field_finite_extension {P A K : Type} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A] [Field K]
    [Algebra P A] [Algebra A K] [IsFractionRing A K] [Algebra P K] [IsScalarTower P A K] [Algebra.IsIntegral P A]
    [CharZero K] (hinj : Function.Injective (algebraMap P A)) : Algebra.FormallyEtale P K := by
  have hInj : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P A K]
    exact (IsFractionRing.injective A K).comp hinj
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr hInj
  letI := FractionRing.liftAlgebra P K
  haveI := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsAlgebraic (FractionRing P) K := isAlgebraic_of_isFractionRing P A (FractionRing P) K
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) K).charZero
  haveI : Algebra.IsSeparable (FractionRing P) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (FractionRing P) K := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale P (FractionRing P) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P (FractionRing P) K

theorem exists_generic_derivations {k : Type} [Field k] [CharZero k] (S : PolarizedDynamicalSystem k)
    [Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)]
    (hρ : ∀ p, algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) p = Ideal.Quotient.mk S.I (rename Sum.inl p)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.GeneralPosition2 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  have : S.I.IsPrime := S.prime
  letI : SMul (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := Algebra.toSMul
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => algebraMap (S.R ⧸ S.I) _ (Ideal.Quotient.mk S.I (X i))
  have homogeneousEvaluation : ∀ Q : S.R, aeval y Q = algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I Q) := by
    intro Q
    have h1 : (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
      ext i; simp [y]
    rw [h1]; rfl
  have hmem : ∀ Q : S.R, aeval y Q = 0 ↔ Q ∈ S.I := by
    intro Q
    rw [homogeneousEvaluation, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨FractionRing (S.R ⧸ S.I), inferInstance, inferInstance, y, ?_, ?_⟩
  · ext Q
    simp only [PolarizedDynamicalSystem.GeneralPosition2, defectIdeal, RingHom.mem_ker]
    exact hmem Q
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem] at hp
    exact S.indep p hp
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hρ, MvPolynomial.algebraMap_eq, rename_C]; rfl)
  letI : Algebra (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    ((algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
      (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I))).toAlgebra
  letI : SMul (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) := Algebra.toSMul
  haveI : IsScalarTower (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change _ = algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (algebraMap k _ c))
      rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I),
        ← IsScalarTower.algebraMap_apply k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))])
  haveI : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
    constructor
    intro q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (C c) := by
        rw [hρ, rename_C]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with b | j
      · have : Ideal.Quotient.mk S.I (X (Sum.inl b)) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b) := by
          rw [hρ, rename_X]
        rw [this]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := S.integral j
        refine ⟨χ, hm, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hχ
        rw [← hχ, Polynomial.hom_eval₂]
        congr 1
        ext p <;> simp only [RingHom.comp_apply, hρ] <;> rfl
  haveI : CharZero (FractionRing (S.R ⧸ S.I)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (S.R ⧸ S.I))).injective
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    fraction_field_finite_extension hinj
  intro a
  obtain ⟨D, hD⟩ := exists_coordinate_derivations (K := FractionRing (S.R ⧸ S.I)) (k := k) a
  refine ⟨D, fun b => ?_⟩
  rw [← hD b]
  change _ = D (algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b)))
  rw [hρ, rename_X]

theorem exists_generic_point_with_derivations {k : Type} [Field k] [CharZero k] (S : PolarizedDynamicalSystem k) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.GeneralPosition2 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  letI : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) :=
    ((Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)).toRingHom.toAlgebra
  exact exists_generic_derivations S (fun _ => rfl)

theorem generic_jacobian_identity {k : Type} [Field k] (S : PolarizedDynamicalSystem k) {K : Type} [Field K] [CharZero K] [Algebra k K]
    (y : S.ι → K) (hy : S.On2 y) (D : Fin S.n → Derivation k K K)
    (hD : ∀ a b, D a (y (.inl b)) = if b = a then 1 else 0) :
    (Matrix.of fun a b => D a (aeval y (S.F (.inl b)))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hvNe, hWitness⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let D' : Derivation k K K := ∑ a, v a • D a
  have hD' : ∀ x, D' x = ∑ a, v a * D a x := by
    intro x
    simp only [D', _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have hz : ∀ b, D' (aeval y (S.F (.inl b))) = 0 := by
    intro b
    have := congrFun hWitness b
    rw [hD']
    simpa [Matrix.vecMul, dotProduct] using this
  have hT : ∀ x ∈ Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K)), D' x = 0 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact hz b
      · exact D'.map_algebraMap c
    | zero => exact D'.map_zero
    | one => exact D'.map_one_eq_zero
    | add x z _ _ hx hz => rw [D'.map_add, hx, hz, add_zero]
    | neg x _ hx => rw [D'.map_neg, hx, neg_zero]
    | mul x z _ _ hx hz => rw [D'.leibniz, hx, hz, smul_zero, smul_zero, add_zero]
  apply hvNe
  funext a'
  have h1 := derivation_eq_zero_of_algebraic3 D' _ hT (coordinate_relation_aeval S y hy a')
  rw [hD'] at h1
  simpa [hD] using h1

theorem jacobian_identity_of_evaluation {k : Type} [Field k] (S : PolarizedDynamicalSystem k) {K : Type} [Field K] [Algebra k K]
    (y : S.ι → K) (hy : S.On2 y) (D : Derivation k K K) (a : Fin S.n)
    (hD : ∀ b, D (y (.inl b)) = if b = a then 1 else 0) (δ : S.R) (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
    (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R) (hg : ∀ s, g s ∈ S.I)
    (h : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I) (b : Fin S.n) :
    aeval y (N a b) = aeval y δ * D (aeval y (S.F (.inl b))) := by
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => hy hP
  have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D (y i) = 0 := by
    intro s
    rw [← derivation_mv_aeval, hz _ (hg s), D.map_zero]
  have hi : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
      aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
    intro i
    have := hz _ (h b i)
    simp only [map_sub, map_mul, map_sum] at this
    linear_combination this
  rw [derivation_mv_aeval, Finset.mul_sum]
  have : ∑ i, aeval y δ * (aeval y (pderiv i (S.F (.inl b))) * D (y i)) =
      ∑ i, aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) * D (y i) +
        ∑ s, aeval y (c b s) * ∑ i, aeval y (pderiv i (g s)) * D (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s i => aeval y (c b s) * (aeval y (pderiv i (g s)) * D (y i))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hi i, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  simp only [hgs, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_zero, zero_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem exists_jacobian_condition [CharZero k] (S : PolarizedDynamicalSystem k) : ∃ δ J, JacobianCondition S δ J := by
  obtain ⟨K, _, _, y, hy, hD⟩ := exists_generic_point_with_derivations S
  choose D hD using hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose χ hMapEq60 hSecondCont using exists_coordinate_relation S
  let g : Fin S.M → S.R := fun j =>
    (χ j).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j))
  let e : Fin S.M → S.R := fun j =>
    (Polynomial.derivative (χ j)).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (X (Sum.inr j))
  let δ : S.R := ∏ j, e j
  let c : Fin S.n → Fin S.M → S.R := fun b j =>
    (∏ j' ∈ Finset.univ.erase j, e j') * pderiv (Sum.inr j) (S.F (Sum.inl b))
  let N : Matrix (Fin S.n) (Fin S.n) S.R := Matrix.of fun a b =>
    δ * pderiv (Sum.inl a) (S.F (Sum.inl b)) - ∑ j, c b j * pderiv (Sum.inl a) (g j)
  have hprime := S.prime
  have hδ : δ ∉ S.I := by
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hSecondCont j hj
  have hcong : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I := by
    intro b i
    rcases i with a | j'
    · simp only [Sum.elim_inl, N, Matrix.of_apply, sub_sub_cancel, sub_self]
      exact S.I.zero_mem
    · have hpd : ∀ j, pderiv (Sum.inr j') (g j) = if j = j' then e j else 0 :=
        fun j => pderiv_polynomial_substitution (χ j) j j'
      simp only [Sum.elim_inr, sub_zero, hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : δ = (∏ j'' ∈ Finset.univ.erase j', e j'') * e j' := (Finset.prod_erase_mul _ _ (Finset.mem_univ j')).symm
      have h0 : δ * pderiv (Sum.inr j') (S.F (Sum.inl b)) - c b j' * e j' = 0 := by
        simp only [c]; rw [this]; ring
      rw [h0]; exact S.I.zero_mem
  have hgMem3 : ∀ s, g s ∈ S.I := hMapEq60
  refine ⟨δ, N.det, hδ, ?_, N, S.M, g, c, rfl, hgMem3, hcong⟩
  have hyI : ∀ P, P ∈ S.I ↔ aeval y P = 0 := by
    intro P
    rw [← hy]
    rfl
  rw [hyI]
  have hMapEq12 : (aeval y : S.R →ₐ[k] K).toRingHom.mapMatrix N =
      aeval y δ • Matrix.of fun a b => D a (aeval y (S.F (.inl b))) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact jacobian_identity_of_evaluation S y (le_of_eq hy.symm) (D a) a (hD a) δ N S.M g c hgMem3 hcong b
  have hDetEq18 := RingHom.map_det (aeval y : S.R →ₐ[k] K).toRingHom N
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hDetEq18
  rw [hDetEq18]
  simp only [AlgHom.toRingHom_eq_coe] at hMapEq12
  rw [hMapEq12, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ?_) (generic_jacobian_identity S y (le_of_eq hy.symm) D hD)
  exact fun h => hδ ((hyI δ).mpr h)
def BoundedRepresentation (O : ValuationSubring Ω) (E : Set Ω) (β : Ω) : Prop := β ∈ E ∧ β ≠ 0 ∧ O.valuation β < 1 ∧
  ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation β ^ n
variable {S : PolarizedDynamicalSystem k} {δ J : S.R} {y y' : S.ι → Ω} {O : ValuationSubring Ω} {D D' : Ideal S.R}
theorem valuation_lt_one_iff6 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

theorem comap_valuation_lt_one_iff6 {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (x : K) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff6, valuation_lt_one_iff6, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_eq_of_div_mem_of_div_mem {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a / b ∈ A) (h2 : b / a ∈ A) : A.valuation a = A.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at h1 h2
  have ha' : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  exact le_antisymm ((div_le_one₀ (zero_lt_iff.2 hb')).1 h1) ((div_le_one₀ (zero_lt_iff.2 ha')).1 h2)

theorem adjoin_range_eq_iSup {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (s : ι → Ω) :
    adjoin k (Set.range fun a => (⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin k (Set.range s))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨a, rfl⟩
  | algebraMap c => exact _root_.algebraMap_mem _ c
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | inv x hx ih => exact inv_mem ih
  | mul x y hx hy ihx ihy => exact mul_mem ihx ihy

theorem intermediate_field_adjoin_eq {k E : Type} [Field k] [Field E] [Algebra k E] (L : IntermediateField k E) (h : L = ⊤) :
    FiniteDimensional L E := by
  subst h
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

open IntermediateField.algebraAdjoinAdjoin in
theorem independent_adjoin_trdeg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (s : Fin n → Ω)
    (hs : AlgebraicIndependent k s) : Algebra.trdeg k (adjoin k (Set.range s)) = n := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range s)) k (Algebra.adjoin k (Set.range s))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range s)) (A := adjoin k (Set.range s)), add_zero] at h1
  rw [← h1, ← hs.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp
theorem prime_ideal_dimension_bound {k : Type} [Field k] (S : PolarizedDynamicalSystem k) (D : Ideal S.R) (hD : D.IsPrime) (hI : S.I ≤ D) :
    Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸ RingHom.ker
      (aeval (fun a => Ideal.Quotient.mk D (X (Sum.inl a) : S.R)) : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) =
      Algebra.trdeg k (S.R ⧸ D) := by
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  set A := Algebra.adjoin k (Set.range f) with hA
  have e1 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) = Algebra.trdeg k A :=
    ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq
  rw [e1]
  have : IsDomain (S.R ⧸ D) := Ideal.Quotient.isDomain D
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (S.R ⧸ D) := (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  let g : MvPolynomial (Fin S.n) k →+* A :=
    (aeval fun a => (⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A)).toRingHom
  have hg : (algebraMap A (S.R ⧸ D)).comp g =
      (Ideal.Quotient.mk D).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
      rfl
    · intro a
      simp [g, f]
  have hx : ∀ i : S.ι, IsIntegral A (Ideal.Quotient.mk D (X i : S.R)) := by
    rintro (a | j)
    · show IsIntegral A (algebraMap A (S.R ⧸ D) ⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
      exact isIntegral_algebraMap
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map g, hm.map g, ?_⟩
      rw [Polynomial.eval₂_map, hg, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hI hχ
  have : Algebra.IsIntegral A (S.R ⧸ D) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk D (C c : S.R) = algebraMap A (S.R ⧸ D) (algebraMap k A c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have h2 := trdeg_add_eq k A (A := S.R ⧸ D)
  rw [trdeg_eq_zero (R := A) (A := S.R ⧸ D), add_zero] at h2
  exact h2
theorem exists_bounded_representation2 (hy : S.GeneralPosition2 y) (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O y D) :
    ∃ β, BoundedRepresentation O (adjoin k (Set.range fun a => y (.inl a))) β := by
  set s : Fin S.n → Ω := fun a => y (.inl a) with hs
  set E := adjoin k (Set.range s) with hE
  set t : Fin S.n → E := fun a => ⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ with ht
  have : FiniteDimensional (adjoin k (Set.range t)) E := intermediate_field_adjoin_eq _ (adjoin_range_eq_iSup s)
  set O' := O.comap (algebraMap E Ω) with hOver11
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  have hKerIff : ∀ P, P ∈ RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) ↔
      rename Sum.inl P ∈ D := by
    intro P
    have : (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) = (Ideal.Quotient.mkₐ k D).comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun a => by simp [f]
    rw [RingHom.mem_ker, this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hcoe : ∀ P : MvPolynomial (Fin S.n) k, algebraMap E Ω (aeval t P) = aeval s P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl
  have hKerProp : IsValuationCenter O' t (RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) := by
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hc.1 c
    · rw [ValuationSubring.mem_comap]
      exact hc.2.1 (.inl i)
    · rw [hKerIff, hc.2.2, aeval_rename, comap_valuation_lt_one_iff6, hcoe]
      exact Iff.rfl
  have hind : AlgebraicIndependent k s := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : rename Sum.inl P ∈ defectIdeal k y := by
      rw [defectIdeal, RingHom.mem_ker, aeval_rename]
      exact hP
    rw [hy] at h1
    exact S.indep P h1
  have hTransDegEq : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) + 1 = Algebra.trdeg k E := by
    rw [prime_ideal_dimension_bound S D hD.1 hD.2.1, hD.2.2, independent_adjoin_trdeg s hind]
  obtain ⟨v, hWitness, -⟩ := center_trdeg_lt t O' _ hKerProp hTransDegEq
  have hmem : ∀ x : E, x ∈ O' ↔ v.OrderGE x 0 := by
    intro x
    rw [← hWitness, IndexSet.ordGe_zero_iff]
    exact Iff.rfl
  have hu : (v.uniformizer : E) ≠ 0 := v.uniformizer_ne_zero3
  refine ⟨algebraMap E Ω v.uniformizer, v.uniformizer.2, (map_ne_zero _).2 hu, ?_, ?_⟩
  · rw [← comap_valuation_lt_one_iff6 (algebraMap E Ω) O, valuation_lt_one_iff6]
    right
    rw [hmem, v.ordGe_iff_le_ord (inv_ne_zero hu), IndexSet.order_inv2, IndexSet.ord_uniformizer]
    norm_num
  · intro a ha ha0
    set a' : E := ⟨a, ha⟩
    have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    refine ⟨v.ord2 a', ?_⟩
    have hz : v.uniformizer ^ v.ord2 a' ≠ 0 := zpow_ne_zero _ hu
    have key : ∀ b c : E, b ≠ 0 → c ≠ 0 → v.ord2 b = v.ord2 c → algebraMap E Ω b / algebraMap E Ω c ∈ O := by
      intro b c hb hc' h
      rw [← map_div₀, ← ValuationSubring.mem_comap, hmem, v.ordGe_iff_le_ord (div_ne_zero hb hc'), IndexSet.order_div2 _ hb hc', h,
        sub_self]
    have hOrd : v.ord2 a' = v.ord2 (v.uniformizer ^ v.ord2 a') := by rw [IndexSet.order_zpow2, IndexSet.ord_uniformizer, mul_one]
    rw [← map_zpow₀, ← map_zpow₀ (algebraMap E Ω)]
    show O.valuation (algebraMap E Ω a') = _
    exact valuation_eq_of_div_mem_of_div_mem O ((map_ne_zero _).2 ha') ((map_ne_zero _).2 hz) (key _ _ ha' hz hOrd)
      (key _ _ hz ha' hOrd.symm)
theorem is_integral_mono_subalgebra {A B : Subalgebra k Ω} (h : A ≤ B) {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem aeval_mem_algebra_adjoin {n : ℕ} (t : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    aeval t P ∈ Algebra.adjoin k (Set.range t) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem general_position_base_independent (S : PolarizedDynamicalSystem k) (y : S.ι → Ω) (hy : S.GeneralPosition2 y) :
    AlgebraicIndependent k (fun a => y (.inl a)) ∧
    (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => y (.inl a))) (y i)) ∧
    0 < (adjoin k (Set.range fun a => y (.inl a))).relfinrank (S.kerFixedField y) := by
  set t : Fin S.n → Ω := fun a => y (.inl a) with ht
  have hCompEq : (aeval y).comp (rename (Sum.inl : Fin S.n → S.ι)) = (aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω) := by
    ext a; simp [ht]
  have hind : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← hy]
    change aeval y (rename Sum.inl P) = 0
    rw [← AlgHom.comp_apply, hCompEq]
    exact hP
  have hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range t)) (y i) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := Ω)
        (x := (⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))
    · obtain ⟨χ, hχ, hChiRoot⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range t) :=
        (aeval t).codRestrict _ (aeval_mem_algebra_adjoin t)
      refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [← hy] at hChiRoot
        exact hChiRoot
      have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom
        (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j))
      have e : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ.toRingHom =
          (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom.comp
            (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom := by
        refine RingHom.ext fun P => ?_
        change aeval t P = aeval y (rename Sum.inl P)
        rw [← AlgHom.comp_apply, hCompEq]
      rw [e]
      have h2 : (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
      rw [← h2, ← h1]
      exact h0
  refine ⟨hind, hint, ?_⟩
  have hle : adjoin k (Set.range t) ≤ S.kerFixedField y :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  rw [relfinrank_eq_finrank_of_le hle]
  have hE : extendScalars hle = adjoin (adjoin k (Set.range t)) (Set.range y) := extendScalars_adjoin hle
  have hfd : FiniteDimensional (adjoin k (Set.range t)) (adjoin (adjoin k (Set.range t)) (Set.range y)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact is_integral_mono_subalgebra (algebra_adjoin_le_adjoin k _) (hint i)
  have : FiniteDimensional (adjoin k (Set.range t)) (extendScalars hle) := by rw [hE]; exact hfd
  exact Module.finrank_pos

theorem independent_adjoin_trdeg_eq {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) (v : IndexSet k K)
    (hWitness : isDivisorialOver s v) (β : K) (hβ : β ∈ adjoin k (Set.range s)) (hBetaNe6 : β ≠ 0) (hValLt13 : v.val β < 1)
    (hgen : ∀ a ∈ adjoin k (Set.range s), a ≠ 0 → ∃ m : ℤ, v.val a = v.val β ^ m) :
    (∀ D : Fin n → Derivation k K K, CancelsOnSteps v D → v.OrderGE (base_scale_input D s) (v.ord2 β - 1)) ∧
      ∃ D : Fin n → Derivation k K K, CancelsOnSteps v D ∧ base_scale_input D s ≠ 0 ∧ v.ord2 (base_scale_input D s) = v.ord2 β - 1 := by
  set E := adjoin k (Set.range s) with hE
  have hrk : 0 < growthRate E.val := by
    unfold growthRate
    rw [IntermediateField.fieldRange_val]
    exact Module.finrank_pos
  obtain ⟨⟨v₀, e⟩, hL, -⟩ := exists_range_eq_approxClosure E.val hrk v
  have hft := ramification_derivation_estimate hs hp hWitness hL
  have he : 0 < e := hL.1
  have hOrd : v.ord2 β = e := by
    set a : E := v₀.uniformizer
    have ha0 : (a : K) ≠ 0 := fun h0 => v₀.uniformizer_ne_zero3 (Subtype.ext h0)
    obtain ⟨m, hm⟩ := hgen (a : K) a.2 ha0
    have h1 : v.ord2 (a : K) = m * v.ord2 β := by
      rw [IndexSet.ord2, hm, WithZero.log_zpow, IndexSet.ord2, smul_eq_mul]
      ring
    have h2 : v.ord2 (a : K) = e * v₀.ord2 a := hL.2 a
    rw [IndexSet.ord_uniformizer, mul_one] at h2
    set b : E := ⟨β, hβ⟩
    have h3 : v.ord2 β = e * v₀.ord2 b := hL.2 b
    have h4 : 1 ≤ v.ord2 β := by
      have := (v.ordGe_one_iff (u := β)).2 hValLt13
      exact (v.ordGe_iff_le_ord hBetaNe6).1 this
    have hOneLeE4 : (0 : ℤ) < e := by exact_mod_cast he
    have h5 : 1 ≤ v₀.ord2 b := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * v₀.ord2 b ≤ 0 := by nlinarith
      omega
    have hBLe14 : (e : ℤ) * (m * v₀.ord2 b) = e * 1 := by
      linear_combination (-1 : ℤ) * h1 + h2 - m * h3
    have h7 : m * v₀.ord2 b = 1 := mul_left_cancel₀ (ne_of_gt hOneLeE4) hBLe14
    have hValLe18 : v₀.ord2 b = 1 := Int.eq_one_of_mul_eq_one_left (by omega) h7
    rw [h3, hValLe18, mul_one]
  rw [hOrd]
  exact hft

theorem place_reduce_eq_residue_of_mem {K : Type} [Field K] [Algebra k K] (v : IndexSet k K) {a : K} (h : a ∈ placeRing v) :
    reduce2 v a = IsLocalRing.residue (placeRing v) ⟨a, h⟩ := by
  unfold reduce2; rw [dite_cond_eq_true (eq_true h)]

theorem place_adjoin_mem {K ι : Type} [Field K] [Algebra k K] (v : IndexSet k K) (x : ι → K)
    (hx : ∀ i, x i ∈ placeRing v) (P : MvPolynomial ι k) :
    ∃ h : aeval x P ∈ placeRing v, reduce2 v (aeval x P) = aeval (fun i => reduce2 v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : aeval x (C c : MvPolynomial ι k) ∈ placeRing v := by simpa using algebra_map_mem_place_ring v c
    refine ⟨h0, ?_⟩
    rw [place_reduce_eq_residue_of_mem v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h3 : aeval x (p + q) ∈ placeRing v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h3, ?_⟩
    rw [place_reduce_eq_residue_of_mem v h3, map_add (aeval fun i => reduce2 v (x i)), ← e1, ← e2,
      place_reduce_eq_residue_of_mem v h1, place_reduce_eq_residue_of_mem v h2, ← map_add]
    congr 1
    ext
    simp
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h3 : aeval x (p * X i) ∈ placeRing v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hx i)
    refine ⟨h3, ?_⟩
    rw [place_reduce_eq_residue_of_mem v h3, map_mul (aeval fun i => reduce2 v (x i)), ← e1, aeval_X,
      place_reduce_eq_residue_of_mem v h1, place_reduce_eq_residue_of_mem v (hx i), ← map_mul]
    congr 1
    ext
    simp

theorem adjoin_eq_of_mutual_subset {L : Type} [Field L] [Algebra k L] (S T : Set L) (hST : S ⊆ adjoin k T)
    (hT : ∀ t ∈ T, IsAlgebraic (adjoin k S) t) : translateWitt k S = translateWitt k T := by
  have hAB : adjoin k S ≤ adjoin k T := adjoin_le_iff.2 hST
  have hle : adjoin k T ≤ (algebraicClosure (adjoin k S) L).restrictScalars k :=
    adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff).2 (hT t ht)
  have halg : Algebra.IsAlgebraic (adjoin k S) (extendScalars hAB) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).2 ((mem_algebraicClosure_iff).1 (hle x.2))⟩
  have : FaithfulSMul (adjoin k S) (extendScalars hAB) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hTrdegAdd := trdeg_add_eq k (adjoin k S) (A := extendScalars hAB)
  have h0 : Algebra.trdeg (adjoin k S) (extendScalars hAB) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at hTrdegAdd
  unfold translateWitt
  rw [hTrdegAdd]
  exact AlgEquiv.trdeg_eq
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem place_residue_adjoin_bound {K ι' : Type} [Field K] [Algebra k K] (v : IndexSet k K) (s : ι' → K)
    (hs0 : ∀ i, s i ∈ placeRing v) (x : K) (hx0 : x ∈ placeRing v) (hx : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    IsIntegral (adjoin k (Set.range fun i => reduce2 v (s i))) (reduce2 v x) := by
  set localSub := Algebra.adjoin k (Set.range s) with hAdjoinDef
  have hCoeffMem : ∀ c : localSub, ∃ h : (c : K) ∈ placeRing v, reduce2 v c ∈ adjoin k (Set.range fun i => reduce2 v (s i)) := by
    intro c
    have hc : (c : K) ∈ Algebra.adjoin k (Set.range s) := c.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨P, hP⟩ := hc
    change aeval s P = (c : K) at hP
    obtain ⟨h1, h2⟩ := place_adjoin_mem v s hs0 P
    rw [hP] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  let j : localSub →+* placeRing v :=
    { toFun := fun c => ⟨c, (hCoeffMem c).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : localSub →+* IsLocalRing.ResidueField (placeRing v) := (IsLocalRing.residue (placeRing v)).comp j
  have hφ : ∀ c, φ c ∈ adjoin k (Set.range fun i => reduce2 v (s i)) := by
    intro c
    obtain ⟨h1, h2⟩ := hCoeffMem c
    rw [place_reduce_eq_residue_of_mem v h1] at h2
    exact h2
  let ψ := φ.codRestrict (adjoin k (Set.range fun i => reduce2 v (s i))) hφ
  obtain ⟨p, hMapMonic4, hp⟩ := hx
  refine ⟨p.map ψ, hMapMonic4.map ψ, ?_⟩
  have hj : (p.eval₂ j ⟨x, hx0⟩ : placeRing v) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p j (placeRing v).subtype ⟨x, hx0⟩
    have e : (placeRing v).subtype.comp j = algebraMap localSub K := rfl
    rw [e] at this
    exact this.trans hp
  rw [Polynomial.eval₂_map, place_reduce_eq_residue_of_mem v hx0]
  have e1 : (algebraMap (adjoin k (Set.range fun i => reduce2 v (s i))) (ControlData v)).comp ψ =
      (IsLocalRing.residue (placeRing v)).comp j := rfl
  rw [e1, ← Polynomial.hom_eval₂, hj, map_zero]

theorem aeval_bind_coordinates {K ι ι' : Type} [Field K] [Algebra k K] [Fintype ι] [Fintype ι'] (y : ι → K)
    (s : ι' → K) (v : IndexSet k K) (hWitness : isDivisorialOver y v) (hs : ∀ i, s i ∈ Algebra.adjoin k (Set.range y))
    (hy : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (y i)) : isDivisorialOver s v := by
  obtain ⟨hyv, hTransDegEq⟩ := hWitness
  have hDomIff : ∀ g : K, v.OrderGE g 0 ↔ g ∈ placeRing v := fun g =>
    (IndexSet.ordGe_zero_iff v).trans (Valuation.mem_valuationSubring_iff _ _).symm
  have hy0 : ∀ i, y i ∈ placeRing v := fun i => (hDomIff _).1 (hyv i)
  have hsP : ∀ i, ∃ P : MvPolynomial ι k, aeval y P = s i := fun i => by
    have := hs i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hsP
  have hs0 : ∀ i, s i ∈ placeRing v := fun i => by
    obtain ⟨h1, _⟩ := place_adjoin_mem v y hy0 (P i)
    rwa [hP i] at h1
  have hsr : ∀ i, reduce2 v (s i) = aeval (fun j => reduce2 v (y j)) (P i) := fun i => by
    obtain ⟨_, h2⟩ := place_adjoin_mem v y hy0 (P i)
    rwa [hP i] at h2
  refine ⟨fun i => (hDomIff _).2 (hs0 i), ?_⟩
  rw [← hTransDegEq]
  congr 1
  apply adjoin_eq_of_mutual_subset
  · rintro _ ⟨i, rfl⟩
    show reduce2 v (s i) ∈ _
    rw [hsr i]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (place_residue_adjoin_bound v s hs0 (y i) (hy0 i) (hy i)).isAlgebraic

theorem derivation_aeval_coordinates {K σ : Type} [Field K] [Algebra k K] [Fintype σ] (y : σ → K)
    (D : Derivation k K K) (P : MvPolynomial σ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_add, map_mul, pderiv_X, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem jacobian_condition_derivation_bound {K : Type} [Field K] [Algebra k K] (S : PolarizedDynamicalSystem k) {δ J : S.R} (h : JacobianCondition S δ J)
    (y : S.ι → K) (hy : S.GeneralPosition2 y) (D : Fin S.n → Derivation k K K) :
    aeval y δ ^ S.n * base_scale_input D (fun b => S.map_mem2 y (.inl b)) = base_scale_input D (fun a => y (.inl a)) * aeval y J := by
  classical
  obtain ⟨-, -, N, r, g, c, hGb, hg, hmem⟩ := h
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => by
    have h1 : P ∈ defectIdeal k y := by rw [hy]; exact hP
    exact (RingHom.mem_ker).1 h1
  have key : ∀ a b, aeval y δ * D a (S.map_mem2 y (.inl b)) =
      ∑ c', D a (y (.inl c')) * aeval y (N c' b) := by
    intro a b
    have hb : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
        aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
      intro i
      have e := hz _ (hmem b i)
      simp only [map_sub, map_mul, map_sum] at e
      rw [sub_sub, sub_eq_zero] at e
      rw [e]
    have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      intro s
      rw [← derivation_aeval_coordinates, hz _ (hg s), map_zero]
    rw [PolarizedDynamicalSystem.map_mem2, derivation_aeval_coordinates, Finset.mul_sum]
    simp_rw [← mul_assoc, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i s => aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i))]
    have h0 : ∑ s, ∑ i, aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hgs s, mul_zero]
    rw [h0, add_zero, Fintype.sum_sum_type]
    simp [mul_comm]
  have hMatEq : aeval y δ • (Matrix.of fun a b => D a (S.map_mem2 y (.inl b))) =
      (Matrix.of fun a b => D a (y (.inl b))) * (N.map (aeval y)) := by
    ext a b
    simp [Matrix.mul_apply, key]
  have hDetEq18 := congrArg Matrix.det hMatEq
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at hDetEq18
  unfold base_scale_input
  rw [hDetEq18, hGb, AlgHom.map_det]
  rfl

theorem coe_aeval_intermediate_field2 {σ : Type} (F : IntermediateField k Ω) (x : σ → F) (P : MvPolynomial σ k) :
    ((aeval x P : F) : Ω) = aeval (fun i => (x i : Ω)) P := by
  simp

theorem valuation_subring_comap_field (F : IntermediateField k Ω) (O : ValuationSubring Ω) :
    (O.comap F.val.toRingHom).valuation.IsEquiv (O.valuation.comap F.val.toRingHom) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem comap_valuation_aeval (F : IntermediateField k Ω) (O : ValuationSubring Ω) {m : ℕ} (u : Fin m → F) {β : Ω}
    (h : BoundedRepresentation O (adjoin k (Set.range fun a => (u a : Ω))) β) :
    ∃ b : F, (b : Ω) = β ∧ BoundedRepresentation (O.comap F.val.toRingHom) (adjoin k (Set.range u)) b := by
  have hl : adjoin k (Set.range fun a => (u a : Ω)) = lift (adjoin k (Set.range u)) := by
    rw [lift_adjoin, ← Set.range_comp]; rfl
  have e := valuation_subring_comap_field F O
  obtain ⟨hm, h0, h1, hg⟩ := h
  rw [hl] at hm hg
  have hBetaMem : β ∈ F := lift_le _ hm
  set b : F := ⟨β, hBetaMem⟩ with hb
  have hbMem : b ∈ adjoin k (Set.range u) := (mem_lift b).1 hm
  refine ⟨b, rfl, hbMem, fun h => h0 (by simpa [hb] using congrArg Subtype.val h), ?_, ?_⟩
  · have := (e.lt_iff_lt (x := b) (y := 1)).2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_one, map_one]; exact h1)
    rwa [map_one] at this
  · intro a ha ha0
    have haLift : (a : Ω) ∈ lift (adjoin k (Set.range u)) := (mem_lift a).2 ha
    have haNe : (a : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := hg _ haLift haNe
    refine ⟨n, ?_⟩
    rw [← map_zpow₀]
    refine (e.eq_iff (r := a) (s := b ^ n)).2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_zpow₀]
    rw [hn]


theorem bounded_representation_comparison (hy : S.GeneralPosition2 y') (hc : IsValuationCenter O y' D) {β β' : Ω}
    (hβ : BoundedRepresentation O (adjoin k (Set.range fun a => y' (.inl a))) β)
    (hβ' : BoundedRepresentation O (adjoin k (Set.range fun a => S.map_mem2 y' (.inl a))) β') :
    ∃ (z : S.ι → ↥(S.kerFixedField y')) (valSubring2 : ValuationSubring ↥(S.kerFixedField y')) (b b' : ↥(S.kerFixedField y')), S.GeneralPosition2 z ∧ IsValuationCenter valSubring2 z D ∧
      S.kerFixedField z = ⊤ ∧ BoundedRepresentation valSubring2 (adjoin k (Set.range fun a => z (.inl a))) b ∧
      BoundedRepresentation valSubring2 (adjoin k (Set.range fun a => S.map_mem2 z (.inl a))) b' ∧
      (valSubring2.valuation (aeval z J / aeval z δ ^ S.n) * valSubring2.valuation b = valSubring2.valuation b' →
        O.valuation (aeval y' J / aeval y' δ ^ S.n) * O.valuation β = O.valuation β') := by
  set F := S.kerFixedField y' with hF
  let z : S.ι → F := fun i => ⟨y' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have hEvalCoe : ∀ P : MvPolynomial S.ι k, ((aeval z P : F) : Ω) = aeval y' P := fun P => by
    rw [coe_aeval_intermediate_field2]
  have e := valuation_subring_comap_field F O
  obtain ⟨b, hb, hbG⟩ := comap_valuation_aeval F O (fun a => z (.inl a)) (β := β) hβ
  obtain ⟨b', hb', hbSpec4⟩ := comap_valuation_aeval F O (fun a => S.map_mem2 z (.inl a)) (β := β') (by
    have : (fun a => ((S.map_mem2 z (.inl a) : F) : Ω)) = fun a => S.map_mem2 y' (.inl a) := by
      funext a; exact hEvalCoe _
    rw [this]; exact hβ')
  refine ⟨z, O.comap F.val.toRingHom, b, b', ?_, ?_, ?_, hbG, hbSpec4, ?_⟩
  · unfold PolarizedDynamicalSystem.GeneralPosition2 at hy ⊢
    rw [← hy]
    ext P
    simp only [defectIdeal, RingHom.mem_ker]
    exact ⟨fun h => by rw [← hEvalCoe, h]; rfl, fun h => Subtype.ext (by rw [hEvalCoe, h]; rfl)⟩
  · obtain ⟨hO, hMemO15, hD⟩ := hc
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]; simpa using hO c
    · rw [ValuationSubring.mem_comap]; exact hMemO15 i
    · rw [hD P]
      have := e.lt_iff_lt (x := aeval z P) (y := 1)
      simp only [Valuation.comap_apply, map_one] at this
      rw [this, ← hEvalCoe P]
      rfl
  · apply lift_injective
    rw [PolarizedDynamicalSystem.kerFixedField, lift_adjoin, lift_top, ← Set.range_comp]; rfl
  · intro H
    have H2 : (O.comap F.val.toRingHom).valuation ((aeval z J / aeval z δ ^ S.n) * b) =
        (O.comap F.val.toRingHom).valuation b' := by rw [map_mul, H]
    have hEq := (e.eq_iff).1 H2
    simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_mul, map_div₀,
      map_pow] at hEq
    rw [← map_mul, ← hb, ← hb', ← hEvalCoe, ← hEvalCoe]
    convert hEq using 2
    simp

theorem jacobian_shift_valuation_bound (h : JacobianCondition S δ J) (hS : S.ShiftChainCondition) (hy : S.GeneralPosition2 y) (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O y D)
    (htop : S.kerFixedField y = ⊤) {β β' : Ω}
    (hβ : BoundedRepresentation O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : BoundedRepresentation O (adjoin k (Set.range fun a => S.map_mem2 y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  have hOn : S.On2 y := by unfold PolarizedDynamicalSystem.On2; rw [hy]
  have hy' : S.GeneralPosition2 (S.map_mem2 y) := (S.generalPosition_map hOn).2 hy
  obtain ⟨hind, hint, hpos⟩ := general_position_base_independent S y hy
  obtain ⟨hIndep, hint', hBaseProp⟩ := general_position_base_independent S (S.map_mem2 y) hy'
  set E := adjoin k (Set.range fun a => y (.inl a)) with hE
  set E' := adjoin k (Set.range fun a => S.map_mem2 y (.inl a)) with hRenamed
  have hLeFixed : E' ≤ S.kerFixedField (S.map_mem2 y) := adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨.inl a, rfl⟩)
  have happ : S.kerFixedField (S.map_mem2 y) ≤ S.kerFixedField y := by rw [htop]; exact le_top
  have hmul := relfinrank_mul_relfinrank hLeFixed happ
  rw [S.adjoin_map_finiteDimensional hy] at hmul
  have hfE : Module.finrank E Ω = E.relfinrank (S.kerFixedField y) := by rw [htop, relfinrank_top_right]
  have hFinrankEq : Module.finrank E' Ω = E'.relfinrank (S.kerFixedField y) := by rw [htop, relfinrank_top_right]
  have hCharLtE : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω y hy
    rw [hfE]
    have h1 : 1 ≤ S.d ^ S.n := Nat.one_le_pow _ _ (by have := S.two_le; omega)
    calc E.relfinrank (S.kerFixedField y) ≤ E.relfinrank (S.kerFixedField y) * S.d ^ S.n := Nat.le_mul_of_pos_right _ h1
      _ < p := this
  have hCharLt : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E' Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω (S.map_mem2 y) hy'
    rw [hFinrankEq, ← hmul]
    exact this
  haveI : FiniteDimensional E Ω := Module.finite_of_finrank_pos (by rw [hfE]; exact hpos)
  haveI : FiniteDimensional E' Ω := Module.finite_of_finrank_pos (by rw [hFinrankEq, ← hmul]; exact Nat.mul_pos hBaseProp (by
    have := S.two_le; positivity))

  have hTransDegEq : Algebra.trdeg k Ω = S.n := by
    have h1 := (S.generalPosition_iff hOn).1 hy
    unfold translateWitt at h1
    rw [← (topEquiv (F := k) (E := Ω)).trdeg_eq, ← h1]
    show Algebra.trdeg k (⊤ : IntermediateField k Ω) = Algebra.trdeg k (S.kerFixedField y)
    rw [htop]
  haveI : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    have h1 : adjoin k (Set.range y) = ⊤ := htop
    rw [h1]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  obtain ⟨v, hvProp, hvy⟩ := center_trdeg_lt y O D hc (by rw [hTransDegEq, ← hD.2.2])
  have hequiv : v.val.IsEquiv O.valuation := by
    have := Valuation.isEquiv_valuation_valuationSubring v.val
    rw [show v.val.valuationSubring = O from hvProp] at this
    exact this

  have hvt : isDivisorialOver (fun a => y (.inl a)) v :=
    aeval_bind_coordinates y _ v hvy (fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩) hint
  have hIndepV : isDivisorialOver (fun a => S.map_mem2 y (.inl a)) v := by
    refine aeval_bind_coordinates y _ v hvy (fun a => ?_) (fun i => ?_)
    · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · rw [BoundContext.D.is_integral_iff_mem_all_valuation_rings]
      intro O' hOver11
      have h1 : ∀ j, S.map_mem2 y j ∈ O' := fun j => (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ _).1 (hint' j) O' hOver11
      have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.map_mem2 y)), a ∈ O' := by
        intro a ha
        rw [Algebra.adjoin_range_eq_range_aeval] at ha
        obtain ⟨P, rfl⟩ := ha
        have hC : ∀ c : k, algebraMap k Ω c ∈ O' := fun c =>
          hOver11 _ (Subalgebra.algebraMap_mem _ c)
        induction P using MvPolynomial.induction_on with
        | C a => simpa using hC a
        | add p q hp hq => simpa using O'.add_mem _ _ hp hq
        | mul_X p i hp => simpa using O'.mul_mem _ _ hp (h1 i)
      exact (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ _).1 (S.coord_isIntegral_on hOn i) O' h2
  have hgen : ∀ {F : IntermediateField k Ω} {b : Ω}, BoundedRepresentation O F b → v.val b < 1 ∧
      ∀ a ∈ F, a ≠ 0 → ∃ m : ℤ, v.val a = v.val b ^ m := by
    intro F b hb
    refine ⟨?_, fun a ha ha0 => ?_⟩
    · have := (hequiv.lt_iff_lt (x := b) (y := 1)).2 (by simpa using hb.2.2.1)
      simpa using this
    · obtain ⟨m, hm⟩ := hb.2.2.2 a ha ha0
      refine ⟨m, ?_⟩
      rw [← map_zpow₀]
      exact hequiv.eq_iff.2 (by rw [map_zpow₀]; exact hm)
  obtain ⟨A1, hA1Pos, hK0, hj0, hA1Rel⟩ := independent_adjoin_trdeg_eq (fun a => y (.inl a)) hind hCharLtE v hvt β hβ.1 hβ.2.1
    (hgen hβ).1 (hgen hβ).2
  obtain ⟨ringA, D1, hK1, hj1, hD1Rel⟩ := independent_adjoin_trdeg_eq (fun a => S.map_mem2 y (.inl a)) hIndep hCharLt v hIndepV β' hβ'.1
    hβ'.2.1 (hgen hβ').1 (hgen hβ').2
  have hδ : aeval y δ ≠ 0 := by
    intro h0
    apply h.1
    rw [← hy]
    exact h0
  set r := aeval y J / aeval y δ ^ S.n with hr
  have hch : ∀ D : Fin S.n → Derivation k Ω Ω, base_scale_input D (fun b => S.map_mem2 y (.inl b)) = base_scale_input D (fun a => y (.inl a)) * r := by
    intro D
    have := jacobian_condition_derivation_bound S h y hy D
    rw [hr, mul_div_assoc', eq_div_iff (pow_ne_zero _ hδ), mul_comm _ (aeval y δ ^ S.n), this]
  have hChD := hch D1
  have hChA := hch hA1Pos
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hChD; exact hj1 hChD
  have hBinNe : base_scale_input D1 (fun a => y (.inl a)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hChD; exact hj1 hChD
  have hBinNeB : base_scale_input hA1Pos (fun b => S.map_mem2 y (.inl b)) ≠ 0 := by
    rw [hChA]; exact mul_ne_zero hj0 hr0
  have e1 := (v.ordGe_iff_le_ord hBinNe).1 (A1 D1 hK1)
  have e2 := (v.ordGe_iff_le_ord hBinNeB).1 (ringA hA1Pos hK0)
  rw [hChD, v.order_mul6 hBinNe hr0] at hD1Rel
  rw [hChA, v.order_mul6 hj0 hr0, hA1Rel] at e2
  have hOrd : v.ord2 (r * β) = v.ord2 β' := by
    rw [v.order_mul6 hr0 hβ.2.1]; omega
  have hValEq14 : v.val (r * β) = v.val β' := by
    rw [v.val_eq_measure (mul_ne_zero hr0 hβ.2.1), v.val_eq_measure hβ'.2.1, hOrd]
  rw [← map_mul]
  exact hequiv.eq_iff.1 hValEq14

theorem JacobianCondition.val (h : JacobianCondition S δ J) (hS : S.ShiftChainCondition) (hy : S.GeneralPosition2 y) (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O y D) {β β' : Ω}
    (hβ : BoundedRepresentation O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : BoundedRepresentation O (adjoin k (Set.range fun a => S.map_mem2 y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  obtain ⟨z, valSubring2, b, b', h1, h2, h3, h4, h5, hBLe14⟩ := bounded_representation_comparison hy hc hβ hβ'
  exact hBLe14 (jacobian_shift_valuation_bound h hS h1 hD h2 h3 h4 h5)
def iterateJacobianRatio (S : PolarizedDynamicalSystem k) (δ J : S.R) (l : ℕ) (y : S.ι → Ω) : Ω :=
  ∏ i ∈ Finset.range l, aeval (S.map_mem2^[i] y) J / aeval (S.map_mem2^[i] y) δ ^ S.n
theorem exists_long_gap_of_card_bound (p : ℕ → Prop) [DecidablePred p] (n c L l : ℕ)
    (hl : 2 * c + 2 * n * L < l) (hV : l ≤ n * ((Finset.range l).filter p).card + c) :
    ∃ m, m + L ≤ l ∧ ∀ u ≤ L, u ≤ 2 * n * ((Finset.range u).filter fun i => p (m + i)).card := by
  classical
  set g : ℕ → ℕ := fun i => if p i then 1 else 0 with hg
  have hcard : ∀ a u, ((Finset.range u).filter fun i => p (a + i)).card = ∑ i ∈ Finset.range u, g (a + i) := by
    intro a u; rw [Finset.card_filter]
  have hcard0 : ∀ u, ((Finset.range u).filter p).card = ∑ i ∈ Finset.range u, g i := by
    intro u; rw [Finset.card_filter]
  have hgLeOne : ∀ i, g i ≤ 1 := by intro i; simp only [hg]; split_ifs <;> omega
  have hWindowSum : ∀ a u, ∑ i ∈ Finset.range u, g (a + i) ≤ u := by
    intro a u
    calc ∑ i ∈ Finset.range u, g (a + i) ≤ ∑ _i ∈ Finset.range u, 1 := Finset.sum_le_sum fun i _ => hgLeOne _
      _ = u := by simp
  set V : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, g t with hVDef
  have hVAdd : ∀ a u, V (a + u) = V a + ∑ i ∈ Finset.range u, g (a + i) := fun a u => Finset.sum_range_add _ _ _
  set f : ℕ → ℤ := fun i => 2 * n * (V i : ℤ) - i with hfDef4
  obtain ⟨m, hm, hBelowFind⟩ := Finset.exists_min_image (Finset.range (l + 1)) f ⟨0, by simp⟩
  have hm' : m ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
  have hFormNe : f 0 = 0 := by simp [hfDef4, hVDef]
  have hfm : f m ≤ 0 := hFormNe ▸ hBelowFind 0 (by simp)
  have hNonpos : 2 * (n : ℤ) * (V m : ℤ) - m ≤ 0 := by simpa [hfDef4] using hfm
  have hVl : l ≤ n * V l + c := by rw [hcard0] at hV; exact hV
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
    have hrLt2 : r < L := by omega
    have h1 := hVAdd m r
    have h2 := hWindowSum m r
    rw [← hr] at h1
    set s := ∑ i ∈ Finset.range r, g (m + i)
    have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
    have hlBound4 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
      have := hVl; rw [h1] at this; exact_mod_cast this
    have hnsLe : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
    have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
    have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
    nlinarith
  · intro u hu
    have hMemRange : m + u ∈ Finset.range (l + 1) := by
      by_contra hcon
      have : l < m + u := by simpa [Finset.mem_range] using hcon
      exact absurd this (by
        have key : m + L ≤ l := by
          by_contra hRepr10
          obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
          have hrLt2 : r < L := by omega
          have h1 := hVAdd m r
          have h2 := hWindowSum m r
          rw [← hr] at h1
          set s := ∑ i ∈ Finset.range r, g (m + i)
          have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
          have hlBound4 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
            have := hVl; rw [h1] at this; exact_mod_cast this
          have hnsLe : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
          have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
          have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
          nlinarith
        omega)
    have hle := hBelowFind _ hMemRange
    have h1 := hVAdd m u
    rw [hcard]
    set s := ∑ i ∈ Finset.range u, g (m + i)
    have : f m ≤ 2 * n * ((V m : ℤ) + s) - (m + u : ℕ) := by
      have := hle; simp only [hfDef4] at this ⊢; rw [h1] at this; push_cast at this ⊢; linarith
    simp only [hfDef4] at this
    have : (u : ℤ) ≤ 2 * n * s := by push_cast at this; linarith
    exact_mod_cast this


open Classical in
theorem exists_iterate_avoiding_zeros (S : PolarizedDynamicalSystem k) (Δ : S.R) (z : S.ι → k) (C : ℕ)
    (hBackOrbit : ∀ l, ∃ y, S.On2 y ∧ S.map_mem2^[l] y = z ∧ S.d ^ l ≤
      C * S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.map_mem2^[i] y) Δ = 0).card)) (L : ℕ) :
    ∃ (w : ℕ → S.ι → k) (j : ℕ), S.map_mem2^[j] (w 0) = z ∧ ∀ u ≤ L, S.map_mem2 (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ MvPolynomial.eval (w i) Δ = 0}.ncard := by
  obtain ⟨y, hy, hyz, hyBound⟩ := hBackOrbit (2 * C + 2 * S.n * (L + 2) + 1)
  set l := 2 * C + 2 * S.n * (L + 2) + 1 with hl
  set V := ((Finset.range l).filter fun i => MvPolynomial.eval (S.map_mem2^[i] y) Δ = 0).card with hVDef
  have hlBound : l ≤ S.n * V + C := by
    by_contra hcon
    have h2 : 1 < S.d := by have := S.two_le; omega
    have h3 : C + 1 < S.d ^ (C + 1) := Nat.lt_pow_self h2
    have h4 : S.d ^ (S.n * V) * S.d ^ (C + 1) ≤ S.d ^ l := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX : 0 < S.d ^ (S.n * V) := by positivity
    nlinarith
  have hrefl : ((Finset.range l).filter fun i => MvPolynomial.eval (S.map_mem2^[l - 1 - i] y) Δ = 0).card = V := by
    rw [hVDef, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_range_reflect (fun j => if MvPolynomial.eval (S.map_mem2^[j] y) Δ = 0 then 1 else 0) l
  obtain ⟨m, hm, hmVanish⟩ := exists_long_gap_of_card_bound (fun i => MvPolynomial.eval (S.map_mem2^[l - 1 - i] y) Δ = 0) S.n C (L + 2) l
    (by omega) (by rw [hrefl]; exact hlBound)
  refine ⟨fun i => S.map_mem2^[l - 1 - (m + i)] y, m + 1, ?_, ?_⟩
  · show S.map_mem2^[m + 1] (S.map_mem2^[l - 1 - (m + 0)] y) = z
    rw [← Function.iterate_add_apply, ← hyz]
    congr 1
    omega
  · intro u hu
    refine ⟨?_, ?_⟩
    · show S.map_mem2 (S.map_mem2^[l - 1 - (m + (u + 1))] y) = S.map_mem2^[l - 1 - (m + u)] y
      rw [← Function.iterate_succ_apply' S.map_mem2]
      congr 1
      omega
    · have hc := hmVanish u (by omega)
      have hs : {i | i < u ∧ MvPolynomial.eval (S.map_mem2^[l - 1 - (m + i)] y) Δ = 0} =
          ↑((Finset.range u).filter fun i => MvPolynomial.eval (S.map_mem2^[l - 1 - (m + i)] y) Δ = 0) := by
        ext i; simp
      rw [hs, Set.ncard_coe_finset]
      exact hc

open Classical in
theorem shift_chain_localization_bound (S : PolarizedDynamicalSystem k) (hS : S.ShiftChainCondition) (Δ : S.R) (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) :
    ∀ (l : ℕ) (y : S.ι → k), S.On2 y → ∃ e, S.Loc l (defectIdeal k y) e ∧
      e ≤ S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.map_mem2^[i] y) Δ = 0).card) := by
  have hprime : ∀ y : S.ι → k, (defectIdeal k y).IsPrime := fun y => by unfold defectIdeal; exact RingHom.ker_isPrime _
  intro l
  induction l with
  | zero =>
    intro y hy
    obtain ⟨e, -, he, hl, -⟩ := S.exists_unique_bounded_local_degree hS 0 (hprime y) hy
    exact ⟨e, hl, by simpa using he⟩
  | succ l ih =>
    intro y hy
    obtain ⟨e', hOneLeE4, hb'⟩ := ih (S.map_mem2 y) hy.map_mem2
    have hPushOne : S.push^[1] (defectIdeal k y) = defectIdeal k (S.map_mem2 y) := by rw [Function.iterate_one, S.defectIdeal_map_eq_push]
    have he'' : S.Loc l (S.push^[1] (defectIdeal k y)) e' := by rw [hPushOne]; exact hOneLeE4
    have hc : ((Finset.range (l + 1)).filter fun i => MvPolynomial.eval (S.map_mem2^[i] y) Δ = 0).card =
        (if MvPolynomial.eval y Δ = 0 then 1 else 0) +
          ((Finset.range l).filter fun i => MvPolynomial.eval (S.map_mem2^[i] (S.map_mem2 y)) Δ = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
    by_cases hz : MvPolynomial.eval y Δ = 0
    · obtain ⟨e1, -, he1, hFilt, -⟩ := S.exists_unique_bounded_local_degree hS 1 (hprime y) hy
      refine ⟨e1 * e', ?_, ?_⟩
      · have := S.loc_mono hS hFilt he''
        rwa [add_comm] at this
      · rw [hc, if_pos hz, mul_add, pow_add, mul_one]
        exact Nat.mul_le_mul (by simpa using he1) hb'
    · have h1 : S.Loc 1 (defectIdeal k y) 1 := hΔ _ (by
        simp only [defectIdeal, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval]; exact hz)
      refine ⟨1 * e', ?_, ?_⟩
      · have := S.loc_mono hS h1 he''
        rwa [add_comm] at this
      · rw [hc, if_neg hz]
        simpa using hb'

theorem exists_localized_iterate (hS : S.ShiftChainCondition) {Δ : S.R} (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) {z : S.ι → k} (hz : S.On2 z)
    (h : ¬ S.hasDenseBackwardOrbits z) (L : ℕ) : ∃ (w : ℕ → S.ι → k) (j : ℕ), S.map_mem2^[j] (w 0) = z ∧ ∀ u ≤ L, S.map_mem2 (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ eval (w i) Δ = 0}.ncard := by
  obtain ⟨P, hP, hPz⟩ : ∃ P ∉ S.I, ∀ (j : ℕ) (z' : S.ι → k), S.On2 z' → S.map_mem2^[j] z' = z → eval z' P = 0 := by
    by_contra hc
    apply h
    intro P hP
    by_contra hRepr10
    apply hc
    refine ⟨P, hP, fun j z' h1 h2 => ?_⟩
    by_contra h3
    exact hRepr10 ⟨j, z', h1, h2, h3⟩
  obtain ⟨C, hC⟩ := S.exists_valuation_bound hP
  refine exists_iterate_avoiding_zeros S Δ z C ?_ L
  intro l
  obtain ⟨y, e, hy, hyz, hloc, hbl⟩ := S.iterate_preimage_on (Ω := k) hS l hz
  obtain ⟨e', hePrime, hb'⟩ := shift_chain_localization_bound S hS Δ hΔ l y hy
  obtain ⟨e0, -, -, -, huniq⟩ := S.exists_unique_bounded_local_degree hS l (D := defectIdeal k y) (by unfold defectIdeal; exact RingHom.ker_isPrime _) hy
  have hee : e = e' := (huniq e hloc).trans (huniq e' hePrime).symm
  have hSetEq : {y' | S.On2 y' ∧ S.map_mem2^[l] y' = z ∧ aeval y' P = 0} = {y' | S.On2 y' ∧ S.map_mem2^[l] y' = z} := by
    ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by simpa [MvPolynomial.coe_aeval_eq_eval] using hPz l y' h.1 h.2⟩
  have hCount := hC k l z
  rw [hSetEq] at hCount
  refine ⟨y, hy, hyz, ?_⟩
  have hpos : 0 < S.d ^ (l * S.n) := by have := S.two_le; positivity
  have hm : S.d ^ (l * S.n) * S.d ^ l ≤ S.d ^ (l * S.n) * (C * e) := by
    calc S.d ^ (l * S.n) * S.d ^ l ≤ e * {y' | S.On2 y' ∧ S.map_mem2^[l] y' = z}.ncard * S.d ^ l :=
          Nat.mul_le_mul_right _ hbl
      _ = e * ({y' | S.On2 y' ∧ S.map_mem2^[l] y' = z}.ncard * S.d ^ l) := by ring
      _ ≤ e * (C * S.d ^ (l * S.n)) := Nat.mul_le_mul_left _ hCount
      _ = S.d ^ (l * S.n) * (C * e) := by ring
  calc S.d ^ l ≤ C * e := Nat.le_of_mul_le_mul_left hm hpos
    _ ≤ _ := Nat.mul_le_mul_left _ (hee ▸ hb')
end

theorem iterate_comap_ideal_chain {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (b : ℕ) : ∀ (n : ℕ) (a : R), a ∈ p n → φ^[b] a ∈ p (n + b) := by
  induction b with
  | zero => intro n a ha; simpa using ha
  | succ b ih =>
    intro n a ha
    have h1 : φ a ∈ p (n + 1) := by
      have : a ∈ (p (n + 1)).comap φ := by rw [hφ n]; exact ha
      exact this
    have h2 := ih (n + 1) (φ a) h1
    rw [Function.iterate_succ_apply]
    have e : n + 1 + b = n + (b + 1) := by omega
    rw [e] at h2
    exact h2

theorem noetherian_ideal_chain_stabilizes {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) {g : R} (h : ¬ IsNegligible {u | g ∈ p u}) : ∃ (Y : Ideal R) (b u : ℕ), 0 < b ∧ g ∈ Y ∧
      (∀ a ∈ Y, φ^[b] a ∈ Y) ∧ Y ≤ p u := by
  obtain ⟨Y, hYSpec15, hL, hmax⟩ := noetherian_prime_chain_stabilizes p hp {u | g ∈ p u} h
  have hgMem2 : g ∈ Y := by
    by_contra hg
    apply hL
    refine IsNegligible.mono (hmax g hg) ?_
    intro u hu
    exact ⟨hu.1, hu.2, hu.1⟩
  obtain ⟨b, hb, hT⟩ := exists_pos_shift_inter_not_negligible hL
  have hNonzero : ({u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u} : Set ℕ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hL
    rw [he]
    exact IsNegligible.of_finite2 Set.finite_empty
  obtain ⟨u, huMem9, hu2⟩ := hNonzero
  refine ⟨Y, b, u, hb, hgMem2, ?_, hu2⟩
  intro a ha
  by_contra hab
  apply hT
  have hA := (zeroDensity_shift_iff {u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u ∧ φ^[b] a ∈ p u} b).2 (hmax _ hab)
  refine IsNegligible.mono hA ?_
  intro n hn
  obtain ⟨hn1, hn2⟩ := hn
  exact ⟨hn2.1, hn2.2, iterate_comap_ideal_chain φ p hφ b n a (hn1.2 ha)⟩
def IsReductionGeneric {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω) (t : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Qbar, HasIntegralCoeffs4 V P → aeval t P ∈ W ∧ (W.valuation (aeval t P) < 1 ↔ reducePoly V P = 0)
theorem admissible_extension_criterion {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] [Fintype ι] (V : ValuationSubring Qbar)
    (t : ι → Ω) (P : MvPolynomial ι Qbar) (hP : HasIntegralCoeffs4 V P) :
    aeval t P ∈ Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Or.inl ⟨_, hP d, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem reduce_zero_eq_zero (V : ValuationSubring Qbar) : residueOf V 0 = 0 := by
  rw [residueOf, dite_cond_eq_true (eq_true V.zero_mem)]
  exact map_zero (IsLocalRing.residue V)

theorem coeff_polynomial_reduce {ι : Type} (V : ValuationSubring Qbar) (P : MvPolynomial ι Qbar)
    (m : ι →₀ ℕ) : (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]
    exact (reduce_zero_eq_zero V).symm

theorem reduce_eq_residue_of_mem {c : Qbar} (V : ValuationSubring Qbar) (hc : c ∈ V) :
    residueOf V c = 0 ↔ V.valuation c < 1 := by
  simp only [residueOf, hc, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem valuation_inv_of_ne_zero {K : Type} [Field K] (O : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  simp [hy]

theorem extension_valuation_scalar {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap Qbar Ω) = V) (c : Qbar) :
    O.valuation (algebraMap Qbar Ω c) < 1 ↔ V.valuation c < 1 := by
  by_cases h0 : c = 0
  · subst h0; simp
  have h1 : algebraMap Qbar Ω c ≠ 0 := (map_ne_zero _).2 h0
  rw [valuation_inv_of_ne_zero O h1, valuation_inv_of_ne_zero V h0, ← map_inv₀, ← hO,
    ValuationSubring.mem_comap]

theorem extension_residue_scalar {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap Qbar Ω) = V) (c : Qbar) :
    O.valuation (algebraMap Qbar Ω c) ≤ 1 ↔ c ∈ V := by
  rw [ValuationSubring.valuation_le_one_iff, ← hO, ValuationSubring.mem_comap]

theorem extension_aeval_mem {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap Qbar Ω) = V) (t : ι → Ω)
    (hValEq14 : ∀ P : MvPolynomial ι Qbar,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap Qbar Ω (P.coeff α)))
    (P : MvPolynomial ι Qbar) : O.valuation (aeval t P) ≤ 1 ↔ HasIntegralCoeffs4 V P := by
  rw [hValEq14, Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (extension_residue_scalar V O hO _).1 (h m hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  · intro h m _
    exact (extension_residue_scalar V O hO _).2 (h m)

theorem extension_residue_aeval {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap Qbar Ω) = V) (t : ι → Ω)
    (hValEq14 : ∀ P : MvPolynomial ι Qbar,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap Qbar Ω (P.coeff α)))
    (P : MvPolynomial ι Qbar) (hP : HasIntegralCoeffs4 V P) : O.valuation (aeval t P) < 1 ↔ reducePoly V P = 0 := by
  rw [hValEq14, Finset.sup_lt_iff (by rw [bot_eq_zero'']; exact zero_lt_iff.2 one_ne_zero)]
  rw [MvPolynomial.ext_iff]
  simp only [coeff_polynomial_reduce, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (reduce_eq_residue_of_mem V (hP m)).2 ((extension_valuation_scalar V O hO _).1 (h m hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact reduce_zero_eq_zero V
  · intro h m _
    exact (extension_valuation_scalar V O hO _).2 ((reduce_eq_residue_of_mem V (hP m)).1 (h m))

theorem coeff_to_mv_polynomial {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toMvPolynomial ()).coeff (Finsupp.single () n) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective ()).eq_iff]

theorem integral_factor_of_monic {K : Type} [Field K] (O : ValuationSubring K) (F Q G : Polynomial K)
    (hF : F.Monic) (hG : G = F * Q) (hCoeffMem45 : ∀ n, G.coeff n ∈ O) (hLeadNe6 : G.leadingCoeff ≠ 0)
    (hl : G.leadingCoeff⁻¹ ∈ O) (n : ℕ) : F.coeff n ∈ O := by
  classical
  let L := FractionRing (MvPolynomial Unit K)
  let x : Unit → L := fun s => algebraMap (MvPolynomial Unit K) L (MvPolynomial.X s)
  have hx : AlgebraicIndependent K x :=
    (MvPolynomial.algebraicIndependent_X _ _ :
      AlgebraicIndependent K (MvPolynomial.X : Unit → MvPolynomial Unit K)).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial Unit K) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, hOver11⟩ := exists_valuation_extension_sup_coeff O x hx
  have hmem : ∀ c : K, algebraMap K L c ∈ O' ↔ c ∈ O := fun c => by
    rw [← ValuationSubring.mem_comap, hcomap]
  let ν : Polynomial K → O'.ValueGroup := fun p => O'.valuation (Polynomial.aeval (x ()) p)
  have hν : ∀ p : Polynomial K, ν p = (p.toMvPolynomial ()).support.sup
      fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α)) := fun p => by
    show O'.valuation (Polynomial.aeval (x ()) p) = _
    rw [← MvPolynomial.aeval_toMvPolynomial x () p, hOver11]
  have hCoeffZero35 : ∀ (p : Polynomial K) (k : ℕ), O'.valuation (algebraMap K L (p.coeff k)) ≤ ν p := fun p k => by
    rw [hν]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le'
    · have hα : Finsupp.single () k ∈ (p.toMvPolynomial ()).support := by
        rw [MvPolynomial.mem_support_iff, coeff_to_mv_polynomial]; exact hk
      have := Finset.le_sup (f := fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α))) hα
      rwa [coeff_to_mv_polynomial] at this
  have hNuGLe : ν G ≤ 1 := by
    rw [hν]
    refine Finset.sup_le fun α _ => ?_
    rw [ValuationSubring.valuation_le_one_iff, hmem,
      show α = Finsupp.single () (α ()) from Finsupp.unique_single α, coeff_to_mv_polynomial]
    exact hCoeffMem45 _
  have hlc : G.leadingCoeff = Q.leadingCoeff := by
    rw [hG, Polynomial.leadingCoeff_mul, hF.leadingCoeff, one_mul]
  have hNuQGe : 1 ≤ ν Q := by
    refine le_trans ?_ (hCoeffZero35 Q Q.natDegree)
    have e1 : Q.coeff Q.natDegree = G.leadingCoeff := hlc.symm
    rw [e1]
    have h2 : (algebraMap K L G.leadingCoeff)⁻¹ ∈ O' := by rw [← map_inv₀, hmem]; exact hl
    have h3 := O'.valuation.map_mul (algebraMap K L G.leadingCoeff) (algebraMap K L G.leadingCoeff)⁻¹
    rw [mul_inv_cancel₀ ((map_ne_zero _).2 hLeadNe6), map_one] at h3
    calc (1 : O'.ValueGroup) = _ := h3
      _ ≤ _ := mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h2)
  have hNuFLe : ν F ≤ 1 := by
    have hm : ν G = ν F * ν Q := by
      show O'.valuation (Polynomial.aeval (x ()) G) =
        O'.valuation (Polynomial.aeval (x ()) F) * O'.valuation (Polynomial.aeval (x ()) Q)
      rw [hG, map_mul, map_mul]
    calc ν F ≤ ν F * ν Q := le_mul_of_one_le_right' hNuQGe
      _ = ν G := hm.symm
      _ ≤ 1 := hNuGLe
  rw [← hmem, ← ValuationSubring.valuation_le_one_iff]
  exact (hCoeffZero35 F n).trans hNuFLe

theorem extension_polynomial_lift {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap Qbar Ω) = V) (t : ι → Ω)
    (hValEq14 : ∀ P : MvPolynomial ι Qbar,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap Qbar Ω (P.coeff α))) :
    ∀ y ∈ Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t), y ∈ O := by
  classical
  have : Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t) ≤ O.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · show _ ∈ O
      rw [← ValuationSubring.valuation_le_one_iff, extension_residue_scalar V O hO]
      exact hc
    · show _ ∈ O
      rw [← MvPolynomial.aeval_X (R := Qbar) t i, ← ValuationSubring.valuation_le_one_iff,
        extension_aeval_mem V O hO t hValEq14]
      intro m
      rw [MvPolynomial.coeff_X']
      split_ifs
      exacts [V.one_mem, V.zero_mem]
  exact fun y hy => this hy

theorem exists_admissible_extension_data {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] [Fintype ι] (V : ValuationSubring Qbar)
    {t : ι → Ω} (ht : AlgebraicIndependent Qbar t) {a : Ω} (ha : IsIntegral (Algebra.adjoin Qbar (Set.range t)) a)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap Qbar Ω) = V)
    (hValEq14 : ∀ P : MvPolynomial ι Qbar,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap Qbar Ω (P.coeff α)))
    (G : Polynomial Ω) (hCoeffMem45 : ∀ n, G.coeff n ∈ Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t))
    (hEvalZero65 : Polynomial.eval a G = 0) (hLeadNe6 : G.leadingCoeff ≠ 0) (hl : G.leadingCoeff⁻¹ ∈ O) :
    IsIntegral (Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t)) a := by
  classical
  set B := Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t) with hB
  let _ : Algebra (MvPolynomial ι Qbar) Ω := (aeval t : MvPolynomial ι Qbar →ₐ[Qbar] Ω).toRingHom.toAlgebra
  have ham : ∀ P : MvPolynomial ι Qbar, algebraMap (MvPolynomial ι Qbar) Ω P = aeval t P := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial ι Qbar) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 ht
  have : Module.IsTorsionFree (MvPolynomial ι Qbar) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have haIntegral : IsIntegral (MvPolynomial ι Qbar) a := by
    obtain ⟨p, hMapMonic4, hp⟩ := ha
    refine ⟨p.map (ht.aevalEquiv.symm : Algebra.adjoin Qbar (Set.range t) ≃ₐ[Qbar] MvPolynomial ι Qbar).toRingEquiv.toRingHom,
      hMapMonic4.map _, ?_⟩
    have e : (algebraMap (MvPolynomial ι Qbar) Ω).comp
        (ht.aevalEquiv.symm : Algebra.adjoin Qbar (Set.range t) ≃ₐ[Qbar] MvPolynomial ι Qbar).toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin Qbar (Set.range t)) Ω := RingHom.ext fun y => ht.aeval_repr y
    rw [Polynomial.eval₂_map, e]
    exact hp
  have hBRange : ∀ y ∈ B, y ∈ Set.range (algebraMap (MvPolynomial ι Qbar) Ω) := by
    have : B ≤ (algebraMap (MvPolynomial ι Qbar) Ω).range := by
      rw [hB, Subring.closure_le]
      rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C c, by rw [ham, MvPolynomial.aeval_C]⟩
      · exact ⟨MvPolynomial.X i, by rw [ham, MvPolynomial.aeval_X]⟩
    intro y hy
    exact RingHom.mem_range.1 (this hy)
  obtain ⟨liftG, hLiftMap⟩ := (Polynomial.mem_lifts G).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => hBRange _ (hCoeffMem45 n))
  have hLiftRoot : Polynomial.aeval a liftG = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hLiftMap]
    exact hEvalZero65
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd haIntegral hLiftRoot
  have hIntO := extension_polynomial_lift V O hO t hValEq14
  have hFc : ∀ n, ((minpoly (MvPolynomial ι Qbar) a).map (algebraMap (MvPolynomial ι Qbar) Ω)).coeff n ∈ O :=
    fun n => integral_factor_of_monic O _ (Q.map (algebraMap (MvPolynomial ι Qbar) Ω)) G
      ((minpoly.monic haIntegral).map _) (by rw [← hLiftMap, hQ, Polynomial.map_mul]) (fun n => hIntO _ (hCoeffMem45 n)) hLeadNe6 hl n
  have hCoeffMem3 : ∀ n, ((minpoly (MvPolynomial ι Qbar) a).map (algebraMap (MvPolynomial ι Qbar) Ω)).coeff n ∈ B := by
    intro n
    have h1 := hFc n
    rw [Polynomial.coeff_map, ham] at h1 ⊢
    exact admissible_extension_criterion V t _ ((extension_aeval_mem V O hO t hValEq14 _).1
      ((ValuationSubring.valuation_le_one_iff _ _).2 h1))
  set F' := (minpoly (MvPolynomial ι Qbar) a).map (algebraMap (MvPolynomial ι Qbar) Ω) with hF'
  have hsub : (↑F'.coeffs : Set Ω) ⊆ B := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hCoeffMem3 n
  refine ⟨F'.toSubring B hsub, (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic haIntegral).map _), ?_⟩
  have e2 : (algebraMap B Ω) = B.subtype := rfl
  rw [e2, ← Polynomial.eval_map, Polynomial.map_toSubring, hF', Polynomial.eval_map, ← Polynomial.aeval_def,
    minpoly.aeval]

theorem exists_admissible_extension2 {Ω ι : Type} [Field Ω] [Algebra Qbar Ω] [IsAlgClosed Ω] [Fintype ι] (V : ValuationSubring Qbar)
    {t : ι → Ω} (ht : AlgebraicIndependent Qbar t) {a : Ω} (ha : IsIntegral (Algebra.adjoin Qbar (Set.range t)) a)
    (h : ∀ W : ValuationSubring Ω, IsReductionGeneric V W t → a ∈ W) :
    IsIntegral (Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t)) a := by
  classical
  obtain ⟨O, hO, hValEq14⟩ := exists_valuation_extension_sup_coeff V t ht
  set B := Subring.closure (algebraMap Qbar Ω '' V ∪ Set.range t) with hB
  have hIntO := extension_polynomial_lift V O hO t hValEq14
  by_contra hni
  have ha0 : a ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  let inclB : B →+* O := B.subtype.codRestrict O (fun y => hIntO y y.2)
  let P0 : Ideal B := (IsLocalRing.maximalIdeal O).comap inclB
  have hP0 : ∀ y : B, y ∈ P0 ↔ O.valuation (y : Ω) < 1 := fun y => by
    show inclB y ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let localSub := LocalSubring.ofPrime B P0
  have hBLe10 : B ≤ localSub.toSubring := LocalSubring.le_ofPrime B P0
  have hS1 : ∀ y : B, y ∉ P0 → O.valuation (y : Ω) = 1 := fun y hy =>
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (hIntO _ y.2))
      (not_lt.1 fun h' => hy ((hP0 y).2 h'))
  have hSubO : ∀ r : localSub.toSubring, (r : Ω) ∈ O := by
    intro r
    obtain ⟨⟨y, s⟩, hSurj⟩ := IsLocalization.surj P0.primeCompl r
    have e : (r : Ω) * ((s : B) : Ω) = (y : Ω) := congrArg Subtype.val hSurj
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg O.valuation e
    rw [map_mul, hS1 s s.2, mul_one] at h1
    rw [h1]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (hIntO _ y.2)
  have hinv : ∀ r : localSub.toSubring, IsUnit r → ∃ s : localSub.toSubring, (r : Ω) * (s : Ω) = 1 := by
    rintro r ⟨u, rfl⟩
    exact ⟨((u⁻¹ : localSub.toSubringˣ) : localSub.toSubring), congrArg Subtype.val u.mul_inv⟩
  have hInvO : ∀ r : localSub.toSubring, IsUnit r → (r : Ω)⁻¹ ∈ O := by
    intro r hr
    obtain ⟨s, hs⟩ := hinv r hr
    rw [inv_eq_of_mul_eq_one_right hs]
    exact hSubO s
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  let B' := Algebra.adjoin localSub.toSubring {a⁻¹}
  let xinv : B' := ⟨a⁻¹, Algebra.subset_adjoin rfl⟩
  by_cases htop : (IsLocalRing.maximalIdeal localSub.toSubring).map (algebraMap localSub.toSubring B') ⊔
      Ideal.span {xinv} = ⊤
  · obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (a⁻¹) _
      (IsLocalRing.maximalIdeal.isMaximal localSub.toSubring).ne_top htop
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    have hpa : Polynomial.aeval a p = 0 := by simpa [invOf_eq_inv] using hpx
    obtain ⟨b, hb, hNormSpec⟩ := IsLocalization.integerNormalization_spec P0.primeCompl p
    set normPoly2 := IsLocalization.integerNormalization P0.primeCompl p
    let G : Polynomial Ω := normPoly2.map B.subtype
    have hGEq : G = Polynomial.C (b : Ω) * p.map localSub.toSubring.subtype := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
      have := congrArg (fun q => q.coeff n) hNormSpec
      simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
      have := congrArg Subtype.val this
      rw [Algebra.smul_def] at this
      exact this
    have hCoeffMem45 : ∀ n, G.coeff n ∈ B := fun n => by
      rw [Polynomial.coeff_map]
      exact (normPoly2.coeff n).2
    have hpe : Polynomial.eval a (p.map localSub.toSubring.subtype) = Polynomial.aeval a p := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    have hEvalZero65 : Polynomial.eval a G = 0 := by
      rw [hGEq, Polynomial.eval_mul, Polynomial.eval_C, hpe, hpa, mul_zero]
    have hlc : G.leadingCoeff = (b : Ω) * (p.leadingCoeff : Ω) := by
      rw [hGEq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_injective localSub.toSubring.subtype_injective]
      rfl
    have hbu : IsUnit (algebraMap B localSub.toSubring b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff localSub.toSubring P0 b).2 hb
    obtain ⟨bInv, hsEq4⟩ := hinv _ hbu
    obtain ⟨sp, hspMul⟩ := hinv _ H
    have hNonzero46 : (b : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hsEq4
    have hp0 : (p.leadingCoeff : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hspMul
    refine hni (exists_admissible_extension_data V ht ha O hO hValEq14 G hCoeffMem45 hEvalZero65 ?_ ?_)
    · rw [hlc]; exact mul_ne_zero hNonzero46 hp0
    · rw [hlc, mul_inv]
      exact O.mul_mem _ _ (hInvO _ hbu) (hInvO _ H)
  · obtain ⟨W, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B'.toSubring) _ htop
    have haNotMem : a ∉ W := (W.inv_mem_nonunits_iff.mp
      (hW.2 ⟨_, le_sup_right (a := (IsLocalRing.maximalIdeal localSub.toSubring).map (algebraMap localSub.toSubring B'))
        (Ideal.subset_span rfl), rfl⟩)).resolve_left ha0
    apply haNotMem
    apply h W
    intro P hP
    have hmem : aeval t P ∈ B := admissible_extension_criterion V t P hP
    have hSubW : ∀ y ∈ localSub.toSubring, y ∈ W := fun y hy => hW.1 (B'.algebraMap_mem ⟨y, hy⟩)
    refine ⟨hSubW _ (hBLe10 hmem), ?_⟩
    rw [← extension_residue_aeval V O hO t hValEq14 P hP]
    let y : B := ⟨aeval t P, hmem⟩
    change W.valuation (y : Ω) < 1 ↔ O.valuation (y : Ω) < 1
    rw [← hP0 y]
    constructor
    · intro hMem5
      by_contra hy
      have hu : IsUnit (algebraMap B localSub.toSubring y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff localSub.toSubring P0 y).2 hy
      obtain ⟨s, hs⟩ := hinv _ hu
      have h3 := congrArg W.valuation hs
      rw [map_mul, map_one] at h3
      have h4 : W.valuation (s : Ω) ≤ 1 := (W.valuation_le_one_iff _).2 (hSubW _ s.2)
      have h5 : (1 : W.ValueGroup) ≤ W.valuation (y : Ω) := h3 ▸ mul_le_of_le_one_right' h4
      exact absurd hMem5 (not_lt.2 h5)
    · intro hy
      have h1 : algebraMap B localSub.toSubring y ∈ IsLocalRing.maximalIdeal localSub.toSubring := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff localSub.toSubring P0 y).1 hu) hy
      have h2 := hW.2 ⟨_, le_sup_left (b := Ideal.span {xinv}) (Ideal.mem_map_of_mem _ h1), rfl⟩
      exact (W.mem_nonunits_iff).1 h2

variable (S : Scheme2 Qbar)
theorem almost_all_reduced_ideal_prime : ForAlmostAllResiduePrimes fun V => (reducedDefiningIdeal S V).IsPrime := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := local_model_log_estimate S 0
  have hr : ∀ a, Δ * a ∈ S.I → a ∈ S.I := fun a ha =>
    (S.prime.mem_or_mem ha).resolve_left hc.ne
  obtain ⟨m, hm, h⟩ := ForAlmostAllResiduePrimes.and10 (GaussianRayAgreement.reduce2 hc) (almost_all_mul_cancel_mod_ideal hr)
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp hMapMonic4 V hV
  rw [schemeReduction_eq_reducedIdeal]
  exact GaussianRayAgreement.is_prime h1 h2
theorem reduce_map_coe_eq {σ : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial σ V) :
    reducePoly V (MvPolynomial.map V.subtype Q) = MvPolynomial.map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have h1 : (reducePoly V (MvPolynomial.map V.subtype Q)).coeff m = residueOf V ((MvPolynomial.map V.subtype Q).coeff m) := by
    unfold reducePoly
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [residueOf, ZeroMemClass.zero_mem, ↓reduceDIte]
      exact (map_zero (IsLocalRing.residue V)).symm
  rw [h1, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  simp [residueOf]

theorem integral_coeffs_exists_lift {σ : Type} (V : ValuationSubring Qbar) {P : MvPolynomial σ Qbar} (h : HasIntegralCoeffs4 V P) :
    ∃ Q : MvPolynomial σ V, MvPolynomial.map V.subtype Q = P := by
  have : P ∈ Set.range (MvPolynomial.map (σ := σ) V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  exact this

theorem map_coe_has_integral_coeffs {σ : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial σ V) :
    HasIntegralCoeffs4 V (MvPolynomial.map V.subtype Q) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem reduce_sum_mul {σ ι : Type} (V : ValuationSubring Qbar) (s : Finset ι)
    (a b : ι → MvPolynomial σ Qbar) (ha : ∀ i ∈ s, HasIntegralCoeffs4 V (a i)) (hb : ∀ i ∈ s, HasIntegralCoeffs4 V (b i)) :
    reducePoly V (∑ i ∈ s, a i * b i) = ∑ i ∈ s, reducePoly V (a i) * reducePoly V (b i) := by
  classical
  have key : ∀ i ∈ s, ∃ A B : MvPolynomial σ V, MvPolynomial.map V.subtype A = a i ∧
      MvPolynomial.map V.subtype B = b i := fun i hi =>
    let ⟨A, hA⟩ := integral_coeffs_exists_lift V (ha i hi)
    let ⟨B, hB⟩ := integral_coeffs_exists_lift V (hb i hi)
    ⟨A, B, hA, hB⟩
  choose! A B hA hB using key
  have e1 : ∑ i ∈ s, a i * b i = MvPolynomial.map V.subtype (∑ i ∈ s, A i * B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, hA i hi, hB i hi]
  rw [e1, reduce_map_coe_eq, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← hA i hi, ← hB i hi, reduce_map_coe_eq, reduce_map_coe_eq]

theorem integrally_closed_criterion {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (A ⧸ Q) < Algebra.trdeg k A := by
  have hle : Algebra.trdeg k (A ⧸ Q) ≤ Algebra.trdeg k A :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => ?_
  have : FaithfulSMul k (A ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k (A ⧸ Q)).mpr (algebraMap k (A ⧸ Q)).injective
  obtain ⟨ι, transBasis, hxb⟩ := exists_isTranscendenceBasis' k (A ⧸ Q)
  have hcard : Cardinal.mk ι = Algebra.trdeg k (A ⧸ Q) := hxb.cardinalMk_eq_trdeg
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ heq ▸ hA)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Q) (transBasis i)
  have hcomp : (Ideal.Quotient.mkₐ k Q) ∘ x = transBasis := funext fun i => hx i
  have hxi : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) (by rw [hcomp]; exact hxb.1)
  have hbasis : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← heq, hcard])
  have halg := hbasis.isAlgebraic
  obtain ⟨a, haMem2, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hq
  have hNeBot9 : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero _ ha0)
  have hCoeffMem2 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) ∈ Q := by
    have h2 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqa] at h2
    have h3 : algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) = -(a * Polynomial.aeval a q.divX) :=
      eq_neg_of_add_eq_zero_right h2
    have h4 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) =
        algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) := rfl
    rw [h4, h3]
    exact Q.neg_mem (Q.mul_mem_right _ haMem2)
  have hBLe14 : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ P : MvPolynomial ι k, MvPolynomial.aeval x P = z := by
    intro z hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  obtain ⟨P, hP⟩ := hBLe14 _ (q.coeff 0).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hNeBot9
    apply Subtype.ext
    rw [← hP, map_zero]
    rfl
  apply hP0
  have h5 : MvPolynomial.aeval transBasis P = 0 := by
    have h7 : (Ideal.Quotient.mkₐ k Q).comp (MvPolynomial.aeval x) = MvPolynomial.aeval transBasis :=
      MvPolynomial.algHom_ext fun i => by simp [← hx i]
    rw [← h7, AlgHom.comp_apply, hP, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hCoeffMem2
  exact hxb.1 (h5.trans (map_zero _).symm)

theorem prime_quotient_trdeg_lt {k σ : Type} [Field k] [Fintype σ] {P D : Ideal (MvPolynomial σ k)}
    [P.IsPrime] [D.IsPrime] (hle : P ≤ D) (hNonzero : P ≠ D) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ D) < Algebra.trdeg k (MvPolynomial σ k ⧸ P) := by
  have hA : Algebra.trdeg k (MvPolynomial σ k ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hQ : (D.map (Ideal.Quotient.mkₐ k P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hNeZero70 : D.map (Ideal.Quotient.mkₐ k P) ≠ ⊥ := by
    obtain ⟨d, hdMem, hdP⟩ : ∃ d ∈ D, d ∉ P := by
      by_contra hc
      push Not at hc
      exact hNonzero (le_antisymm hle hc)
    intro hb
    have : Ideal.Quotient.mkₐ k P d ∈ D.map (Ideal.Quotient.mkₐ k P) := Ideal.mem_map_of_mem _ hdMem
    rw [hb, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk] at this
    exact hdP (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h := integrally_closed_criterion hA _ hNeZero70
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).trdeg_eq] at h

theorem coordinate_ring_trdeg_le {k : Type} [Field k] (sys2 : PolarizedDynamicalSystem k) :
    Algebra.trdeg k (sys2.R ⧸ sys2.I) ≤ sys2.n := by
  have hprime := sys2.prime
  let s : Set (sys2.R ⧸ sys2.I) := Set.range fun a : Fin sys2.n => Ideal.Quotient.mk sys2.I (X (Sum.inl a))
  let adjS := Algebra.adjoin k s
  have hgen : ∀ i : sys2.ι, IsIntegral adjS (Ideal.Quotient.mk sys2.I (X i)) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := adjS) (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
    · obtain ⟨χ, hMonic54, hχ⟩ := sys2.integral j
      let φ : MvPolynomial (Fin sys2.n) k →+* adjS :=
        (MvPolynomial.aeval fun a : Fin sys2.n => (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : adjS)).toRingHom
      have hφ : (algebraMap adjS (sys2.R ⧸ sys2.I)).comp φ =
          (Ideal.Quotient.mk sys2.I).comp (rename Sum.inl : MvPolynomial (Fin sys2.n) k →ₐ[k] sys2.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [φ]
          rfl
        · intro a
          simp [φ]
      refine ⟨χ.map φ, hMonic54.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hχ
  have hint : Algebra.IsIntegral adjS (sys2.R ⧸ sys2.I) := by
    constructor
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk sys2.I (C c) = algebraMap adjS (sys2.R ⧸ sys2.I) (algebraMap k adjS c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P i hP => rw [map_mul]; exact hP.mul (hgen i)
  have : Algebra.IsAlgebraic adjS (sys2.R ⧸ sys2.I) := inferInstance
  calc Algebra.trdeg k (sys2.R ⧸ sys2.I) ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s
    _ ≤ Cardinal.mk (Fin sys2.n) := Cardinal.mk_range_le
    _ = sys2.n := Cardinal.mk_fin _

theorem trdeg_quotient_by_nonzero_lt {k : Type} [Field k] (sys2 : PolarizedDynamicalSystem k) {f : sys2.R} (hf : f ∉ sys2.I) {D : Ideal sys2.R}
    (hD : sys2.IsPrimeDivisor D) (hfMem15 : f ∈ D) : D ∈ (sys2.I ⊔ Ideal.span {f}).minimalPrimes := by
  obtain ⟨idealD, hID, hTransDegEq⟩ := hD
  refine ⟨⟨idealD, sup_le hID ((Ideal.span_singleton_le_iff_mem D).mpr hfMem15)⟩, ?_⟩
  rintro P ⟨hPp, hIP⟩ hPLe
  by_contra hNotLe8
  have hNonzero : P ≠ D := fun h => hNotLe8 (h ▸ le_refl P)
  have hILe3 : sys2.I ≤ P := le_trans le_sup_left hIP
  have hfP : f ∈ P := hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  have hne' : sys2.I ≠ P := fun h => hf (h ▸ hfP)
  have hp := sys2.prime
  have h1 := prime_quotient_trdeg_lt hPLe hNonzero
  have h2 := prime_quotient_trdeg_lt hILe3 hne'
  have h3 := coordinate_ring_trdeg_le sys2
  have hc : Algebra.trdeg k (sys2.R ⧸ P) < Cardinal.aleph0 := lt_of_lt_of_le h2 (le_trans h3 (Cardinal.natCast_lt_aleph0).le)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hc
  have hc' : Algebra.trdeg k (sys2.R ⧸ D) < Cardinal.aleph0 := lt_trans h1 hc
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hc'
  have hTrdegFinite : Algebra.trdeg k (sys2.R ⧸ sys2.I) < Cardinal.aleph0 := lt_of_le_of_lt h3 (Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hcc⟩ := Cardinal.lt_aleph0.mp hTrdegFinite
  rw [ha, hb] at h1
  rw [hb, hcc] at h2
  rw [hcc] at h3
  rw [ha] at hTransDegEq
  norm_cast at h1 h2 h3 hTransDegEq
  omega

theorem exists_normality_witness {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (sys2 : PolarizedDynamicalSystem k) {f : sys2.R}
    (hf : f ∉ sys2.I) : ∃ g ∈ Ideal.span {Δ : sys2.R | ∃ (u : Fin sys2.n → sys2.R) (θ : sys2.R) (N : ℕ), GaussianRayAgreement sys2.I u θ Δ N},
      ∀ D, sys2.IsPrimeDivisor D → f ∈ D → g ∉ D := by
  classical
  set T : Set sys2.R := {Δ : sys2.R | ∃ (u : Fin sys2.n → sys2.R) (θ : sys2.R) (N : ℕ), GaussianRayAgreement sys2.I u θ Δ N}
  set Qs : Set (Ideal sys2.R) := {D | D ∈ (sys2.I ⊔ Ideal.span {f}).minimalPrimes ∧ sys2.IsPrimeDivisor D}
  have hQs : Qs.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (sys2.I ⊔ Ideal.span {f})).subset fun D hD => hD.1
  have hnot : ∀ D ∈ Qs, ¬ Ideal.span T ≤ D := by
    intro D hD hle
    obtain ⟨u, θ, Δ, N, hch, hΔ⟩ := exists_gaussian_ray_agreement_avoiding sys2 hD.2
    exact hΔ (hle (Ideal.subset_span ⟨u, θ, N, hch⟩))
  have hav : ∃ g ∈ Ideal.span T, ∀ D ∈ Qs, g ∉ D := by
    by_contra hc
    push Not at hc
    have hsub : (Ideal.span T : Set sys2.R) ⊆ ⋃ D ∈ (hQs.toFinset : Set (Ideal sys2.R)), (id D : Set sys2.R) := by
      intro z hz
      obtain ⟨D, hD, hzMem2⟩ := hc z hz
      exact Set.mem_biUnion (by simpa using hD) hzMem2
    obtain ⟨D, hD, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun D hD _ _ => (by simpa using hD : D ∈ Qs).2.1)).mp hsub
    exact hnot D (by simpa using hD) hle
  obtain ⟨g, hg, hgAvoid⟩ := hav
  exact ⟨g, hg, fun D hD hfMem15 => hgAvoid D ⟨trdeg_quotient_by_nonzero_lt sys2 hf hD hfMem15, hD⟩⟩

theorem prime_quotient_normality_criterion {κ σ : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {Δ : MvPolynomial σ κ}
    (h : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), GaussianRayAgreement J u θ Δ N)
    (c : FractionRing (MvPolynomial σ κ ⧸ J)) (hc : IsIntegral (MvPolynomial σ κ ⧸ J) c) :
    Ideal.Quotient.mk J Δ • c ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
  let y : σ → (FractionRing (MvPolynomial σ κ ⧸ J)) := fun i => algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J (X i))
  have hAeval7 : ∀ P, MvPolynomial.aeval y P = algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J P) := by
    intro P
    have e : (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).comp (Ideal.Quotient.mkₐ κ J) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
    rw [← e]
    rfl
  have hidl : defectIdeal κ y = J := by
    ext P
    rw [defectIdeal, RingHom.mem_ker, hAeval7,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hadj : ∀ z, z ∈ Algebra.adjoin κ (Set.range y) ↔ z ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
    intro z
    rw [Algebra.adjoin_range_eq_range_aeval]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk J P, (hAeval7 P).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨P, hAeval7 P⟩
  have hcF : c ∈ IntermediateField.adjoin κ (Set.range y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (MvPolynomial σ κ ⧸ J)) c
    have hs : ∀ x : (MvPolynomial σ κ ⧸ J), algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) x ∈ IntermediateField.adjoin κ (Set.range y) := fun x =>
      IntermediateField.algebra_adjoin_le_adjoin κ _ ((hadj _).mpr ⟨x, rfl⟩)
    exact div_mem (hs a) (hs b)
  have hcIntegral : IsIntegral (Algebra.adjoin κ (Set.range y)) c := by
    let φ : (MvPolynomial σ κ ⧸ J) →+* Algebra.adjoin κ (Set.range y) :=
      (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).codRestrict (Algebra.adjoin κ (Set.range y)) (fun b => (hadj _).mpr ⟨b, rfl⟩)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id (FractionRing (MvPolynomial σ κ ⧸ J))) (RingHom.ext fun b => rfl) hc
  obtain ⟨n, u, θ, N, hC⟩ := h
  have key := (hC.discriminantBound5 hidl).2 c hcF hcIntegral
  rw [hAeval7] at key
  obtain ⟨b, hb⟩ := (hadj _).mp key
  exact ⟨b, by rw [hb, Algebra.smul_def]⟩

theorem normality_of_finite_family {κ σ ι : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {f g : MvPolynomial σ κ} (hf : f ∉ J)
    (hfC : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), GaussianRayAgreement J u θ f N)
    (s : Finset ι) (a Δ : ι → MvPolynomial σ κ)
    (hΔ : ∀ i ∈ s, ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), GaussianRayAgreement J u θ (Δ i) N)
    (hg : g = ∑ i ∈ s, a i * Δ i)
    (hreg : ∀ b, g * b ∈ J ⊔ Ideal.span {f} → b ∈ J ⊔ Ideal.span {f}) :
    IsIntegrallyClosed (MvPolynomial σ κ ⧸ J) := by
  refine fraction_ring_adjoin_eq (K := FractionRing (MvPolynomial σ κ ⧸ J)) (f := Ideal.Quotient.mk J f) (g := Ideal.Quotient.mk J g)
    (fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun c hc => ⟨prime_quotient_normality_criterion J hfC c hc, ?_⟩) ?_
  · rw [hg, map_sum, Finset.sum_smul]
    refine Subring.sum_mem _ fun i hi => ?_
    obtain ⟨b, hb⟩ := prime_quotient_normality_criterion J (hΔ i hi) c hc
    refine ⟨Ideal.Quotient.mk J (a i) * b, ?_⟩
    rw [map_mul, map_mul, mul_smul, ← hb, Algebra.smul_def]
  · intro x hx
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy
    have h1 : g * x' ∈ J ⊔ Ideal.span {f} := by
      have : g * x' = (g * x' - f * y') + f * y' := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, z, hz, hSumEq⟩ := Submodule.mem_sup.mp (hreg x' h1)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [← hSumEq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, map_mul, mul_comm]

theorem almost_all_reduced_ring_normal : ForAlmostAllResiduePrimes fun V => IsIntegrallyClosed (MvPolynomial S.ι (ResidueField6 V) ⧸ reducedDefiningIdeal S V) := by
  classical
  obtain ⟨θ, f, N, e, hch, -⟩ := local_model_log_estimate S 0
  have hf : f ∉ S.I := hch.ne
  obtain ⟨g, hgMem, hg⟩ := exists_normality_witness S.toPolarizedDynamicalSystem hf
  have hcol := mem_sup_span_singleton_of_mul_mem S.toPolarizedDynamicalSystem hf hg
  obtain ⟨spanSet, hSpanSub, hSpanMem8⟩ := Submodule.mem_span_finite_of_mem_span hgMem
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hSpanMem8
  have hRelExists2 : ∀ t : spanSet, ∃ (u : Fin S.n → S.R) (θ : S.R) (N : ℕ), GaussianRayAgreement S.I u θ (t : S.R) N := fun t => hSpanSub t.2
  choose u θ' N' hSelection4 using hRelExists2
  obtain ⟨m, hm, H⟩ := ((((((almost_all_reduced_ideal_prime S).and10 (almost_all_reduce_not_mem hf)).and10 (GaussianRayAgreement.reduce2 hch)).and10
    (ForAlmostAllResiduePrimes.all fun t : spanSet => GaussianRayAgreement.reduce2 (hSelection4 t))).and10 (ForAlmostAllResiduePrimes.all fun t : spanSet => ForAlmostAllResiduePrimes.has_integral_coeffs (c t))).and10
    (ForAlmostAllResiduePrimes.all fun t : spanSet => ForAlmostAllResiduePrimes.has_integral_coeffs (t : S.R))).and10
    ((almost_all_mul_cancel_mod_ideal (J := S.I ⊔ Ideal.span {f}) (g := g) fun a ha => hcol a ha).and10 (eventually_reduced_ideal_sup_span_singleton S.I f))
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hprime, -, hPrimeAux⟩, hInner4⟩, hLocalProp⟩, hvc⟩, hvt⟩, hreg, hsup⟩ := H p hp hMapMonic4 V hV
  rw [schemeReduction_eq_reducedIdeal] at hprime ⊢
  have hReduceSum : reducePoly V g = ∑ t ∈ spanSet, reducePoly V (c t) * reducePoly V t := by
    rw [← hc]
    simp only [smul_eq_mul]
    exact reduce_sum_mul V spanSet c id (fun t ht => hvc ⟨t, ht⟩) (fun t ht => hvt ⟨t, ht⟩)
  refine normality_of_finite_family (reducedIdeal V S.I) hPrimeAux ⟨_, _, _, _, hInner4⟩ spanSet (fun t => reducePoly V (c t)) (fun t => reducePoly V t)
    (fun t ht => ⟨_, _, _, _, hLocalProp ⟨t, ht⟩⟩) hReduceSum ?_
  rw [← hsup]
  exact hreg
theorem reduce_X {ι : Type} (V : ValuationSubring Qbar) (i : ι) :
    reducePoly V (X i : MvPolynomial ι Qbar) = X i := by
  classical
  have h1 : residueOf V 1 = 1 := by
    unfold residueOf
    split_ifs with h
    exacts [map_one (IsLocalRing.residue V), absurd V.one_mem h]
  unfold reducePoly
  simp only [support_X, Finset.sum_singleton, coeff_X, ↓reduceIte, h1]
  rfl
theorem almost_all_reduced_shift_chain : ForAlmostAllResiduePrimes fun V => ∀ h : GoodReduction5 S V, (reducedSystem S V h).ShiftChainCondition := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := local_model_log_estimate (k := Qbar) S 0
  obtain ⟨m, hm, imported_bound_spec⟩ := (GaussianRayAgreement.reduce2 hc).and10 (ForAlmostAllResiduePrimes.hundred_le_lam (N * S.d ^ S.n))
  refine ⟨m, hm, fun p hp hMapMonic4 V hV hg => ?_⟩
  obtain ⟨hC, hB⟩ := imported_bound_spec p hp hMapMonic4 V hV
  intro q hq hNeBot9 Ω _ _ (y : S.ι → Ω) hy
  have hSpec2 := (hC.discriminantBound5 (Ω := Ω) (y := y) hy).1
  have hFunEq9 : (fun a : Fin S.n => aeval y (reducePoly V ((bind₁ S.F)^[0] (X (Sum.inl a) : MvPolynomial S.ι Qbar)))) =
      fun a => y (Sum.inl a) := by
    funext a
    rw [Function.iterate_zero, id, reduce_X, aeval_X]
  rw [hFunEq9] at hSpec2
  change (IntermediateField.adjoin (ResidueField6 V) (Set.range fun i => y (Sum.inl i))).relfinrank
    (IntermediateField.adjoin (ResidueField6 V) (Set.range y)) * S.d ^ S.n < q
  rw [hSpec2]
  exact hB q hq hNeBot9
theorem coeff_reduction_eq {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (m : σ →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]
    unfold residueOf
    simp only [zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduction_map_coe {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ V) :
    reducePoly V (map (algebraMap V Qbar) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_reduction_eq, coeff_map, coeff_map]
  have hm : algebraMap V Qbar (P.coeff m) ∈ V := (P.coeff m).2
  simp only [residueOf, hm, dite_true]
  rfl

theorem reduction_eq_of_integral_lift {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (h : HasIntegralCoeffs4 V P) :
    ∃ P' : MvPolynomial σ V, map (algebraMap V Qbar) P' = P := by
  have : P ∈ Set.range (map (σ := σ) (algebraMap V Qbar)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem JacobianCondition.reduce2 {δ J} (h : JacobianCondition S.toPolarizedDynamicalSystem δ J) : ForAlmostAllResiduePrimes fun V => HasIntegralCoeffs4 V δ ∧ HasIntegralCoeffs4 V J ∧
    ∀ h' : GoodReduction5 S V, JacobianCondition (reducedSystem S V h') (reducePoly V δ) (reducePoly V J) := by
  obtain ⟨hδ, hIndexJ, N, r, g, c, hGb, hg, hc⟩ := h
  have h1 := almost_all_reduce_not_mem (J := S.I) hδ
  have h2 := almost_all_reduce_not_mem (J := S.I) hIndexJ
  have h3 := ForAlmostAllResiduePrimes.all fun a => ForAlmostAllResiduePrimes.all fun b => ForAlmostAllResiduePrimes.has_integral_coeffs (N a b)
  have h4 := ForAlmostAllResiduePrimes.all fun s => ForAlmostAllResiduePrimes.has_integral_coeffs (g s)
  have h5 := ForAlmostAllResiduePrimes.all fun b => ForAlmostAllResiduePrimes.all fun s => ForAlmostAllResiduePrimes.has_integral_coeffs (c b s)
  have hBLe14 := ForAlmostAllResiduePrimes.all fun i => ForAlmostAllResiduePrimes.has_integral_coeffs (S.F i)
  obtain ⟨m, hm, hq⟩ := ((((h1.and10 h2).and10 h3).and10 h4).and10 h5).and10 hBLe14
  refine ⟨m, hm, fun p hp hMapMonic4 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hDerivVal, hDeltaAux2⟩, hPeriodRel, hNegSymp⟩, hPlaceCast⟩, hModelPoint⟩, hFlatten⟩, hSlopeSum⟩ := hq p hp hMapMonic4 V hV
  refine ⟨hDerivVal, hPeriodRel, fun h' => ⟨hDeltaAux2, hNegSymp, ?_⟩⟩
  obtain ⟨δ', rfl⟩ := reduction_eq_of_integral_lift V _ hDerivVal
  choose N' hN' using fun a b => reduction_eq_of_integral_lift V (N a b) (hPlaceCast a b)
  choose g' hg' using fun s => reduction_eq_of_integral_lift V (g s) (hModelPoint s)
  choose c' hc' using fun b s => reduction_eq_of_integral_lift V (c b s) (hFlatten b s)
  choose F' hF' using fun i => reduction_eq_of_integral_lift V (S.F i) (hSlopeSum i)
  have hNEq : N = (Matrix.of N').map (map (algebraMap V Qbar)) := by
    funext a b
    exact (hN' a b).symm
  have eg : g = fun s => map (algebraMap V Qbar) (g' s) := funext fun s => (hg' s).symm
  have hcEq : c = fun b s => map (algebraMap V Qbar) (c' b s) := funext fun b => funext fun s => (hc' b s).symm
  subst hNEq eg hcEq hGb
  refine ⟨(Matrix.of N').map (map (IsLocalRing.residue V)), r, fun s => map (IsLocalRing.residue V) (g' s),
    fun b s => map (IsLocalRing.residue V) (c' b s), ?_, ?_, ?_⟩
  · rw [show ((Matrix.of N').map (map (algebraMap V Qbar))).det = map (algebraMap V Qbar) (Matrix.of N').det from
      (RingHom.map_det _ _).symm]
    exact (reduction_map_coe V _).trans (RingHom.map_det _ _)
  · intro s
    have hx : reducePoly V (map (algebraMap V Qbar) (g' s)) ∈ reducedDefiningIdeal S V := Ideal.subset_span ⟨_, ⟨hg s, hModelPoint s⟩, rfl⟩
    rw [reduction_map_coe] at hx
    exact hx
  · intro b₀ i₀
    obtain ⟨b, rfl⟩ : ∃ b : Fin S.n, b = b₀ := ⟨b₀, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : S.ι, i = i₀ := ⟨i₀, rfl⟩
    have key := hc b i
    set E' : MvPolynomial S.ι V := δ' * pderiv i (F' (.inl b)) - Sum.elim (fun a => N' a b) (fun _ => 0) i -
      ∑ s, c' b s * pderiv i (g' s) with hRenamed
    have hmem : map (algebraMap V Qbar) E' ∈ S.I := by
      convert key using 1
      rcases i with a | j <;> simp [E', pderiv_map, ← hF']
    have hReduceMem : reducePoly V (map (algebraMap V Qbar) E') ∈ reducedDefiningIdeal S V :=
      Ideal.subset_span ⟨_, ⟨hmem, fun m => by rw [coeff_map]; exact SetLike.coe_mem _⟩, rfl⟩
    rw [reduction_map_coe] at hReduceMem
    have e1 : reducePoly V (map (algebraMap V Qbar) δ') = map (IsLocalRing.residue V) δ' := reduction_map_coe V δ'
    have e2 : reducedCoordinate S V (.inl b) = map (IsLocalRing.residue V) (F' (.inl b)) := by
      rw [reducedCoordinate, ← hF' (.inl b)]
      exact reduction_map_coe V _
    show reducePoly V (map (algebraMap V Qbar) δ') * pderiv i (reducedCoordinate S V (.inl b)) -
      Sum.elim (fun a => ((Matrix.of N').map (map (IsLocalRing.residue V))) a b) (fun _ => 0) i -
      ∑ s, map (IsLocalRing.residue V) (c' b s) * pderiv i (map (IsLocalRing.residue V) (g' s)) ∈ reducedDefiningIdeal S V
    rw [e1, e2]
    convert hReduceMem using 1
    rcases i with a | j <;> simp [E', pderiv_map]
theorem aeval_reduction_compatibility {σ Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W) (P : MvPolynomial σ Qbar) (hP : HasIntegralCoeffs4 V P) (y : σ → Ω) (μ : W.ValueGroup)
    (hμ : 1 ≤ μ) (hy : ∀ i, W.valuation (y i) ≤ μ) : W.valuation (aeval y P) ≤ μ ^ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [Valuation.map_mul]
  have h1 : W.valuation (algebraMap Qbar Ω (P.coeff s)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (hVW _ (hP s))
  have h2 : W.valuation (∏ i ∈ s.support, y i ^ s i) ≤ μ ^ P.totalDegree := by
    rw [map_prod]
    calc ∏ i ∈ s.support, W.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, μ ^ s i := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hy i) _
      _ = μ ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ P.totalDegree := pow_le_pow_right₀ hμ (MvPolynomial.le_totalDegree hs)
  calc W.valuation (algebraMap Qbar Ω (P.coeff s)) * W.valuation (∏ i ∈ s.support, y i ^ s i)
      ≤ 1 * μ ^ P.totalDegree := mul_le_mul' h1 h2
    _ = μ ^ P.totalDegree := one_mul _

theorem valuation_aeval_reduction_bound {σ Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W) (P : MvPolynomial σ Qbar) (hP : HasIntegralCoeffs4 V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    aeval y P ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := aeval_reduction_compatibility V W hVW P hP y 1 le_rfl (fun i => (W.valuation_le_one_iff _).2 (hy i))
  simpa using this

theorem extension_scalar_mem {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W) (y : S.ι → Ω) (hy : S.On2 y) (j : Fin S.M) (e : ℕ)
    (a : ℕ → MvPolynomial (Fin S.n) Qbar) (ha : ∀ k, (a k).IsHomogeneous k) (hav : ∀ k ≤ e, HasIntegralCoeffs4 V (a k))
    (hrel : (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ l ∈ S.I)
    (μ : W.ValueGroup) (hμ : 1 ≤ μ) (hb : ∀ i, W.valuation (y (Sum.inl i)) ≤ μ) : W.valuation (y (Sum.inr j)) ≤ μ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set x := y (Sum.inr j) with hx
  have hz : aeval y ((X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ l) = 0 := hy hrel
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_rename] at hz
  have hvx : 0 < W.valuation x := lt_of_le_of_lt zero_le hlt
  have hsum : W.valuation (∑ l ∈ Finset.range e, aeval (y ∘ Sum.inl) (a (e - l)) * x ^ l) < W.valuation (x ^ e) := by
    refine Valuation.map_sum_lt _ ?_ fun l hl => ?_
    · rw [map_pow]; exact pow_ne_zero _ hvx.ne'
    have hl' : l < e := Finset.mem_range.1 hl
    rw [map_mul, map_pow, map_pow]
    have hA : W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) ≤ μ ^ (e - l) :=
      (aeval_reduction_compatibility V W hVW (a (e - l)) (hav _ (Nat.sub_le _ _)) _ μ hμ fun i => hb i).trans
        (pow_le_pow_right₀ hμ (ha (e - l)).totalDegree_le)
    have hB : μ ^ (e - l) < W.valuation x ^ (e - l) := pow_lt_pow_left₀ hlt zero_le (by omega)
    calc W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) * W.valuation x ^ l
        ≤ μ ^ (e - l) * W.valuation x ^ l := by gcongr
      _ < W.valuation x ^ (e - l) * W.valuation x ^ l := mul_lt_mul_of_pos_right hB (pow_pos hvx _)
      _ = W.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have := Valuation.map_add_eq_of_lt_left W.valuation hsum
  rw [hz, map_zero, map_pow] at this
  exact (pow_ne_zero _ hvx.ne') this.symm

theorem extension_scalar_residue_eq {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) Qbar), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, HasIntegralCoeffs4 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ l ∈ S.I)
    (hZeroSet4 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι Qbar,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, HasIntegralCoeffs4 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι Qbar) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (y : S.ι → Ω) (hy : S.On2 y) (h1 : ∃ a, 1 < W.valuation (y (Sum.inl a))) :
    ∃ b, 1 < W.valuation (S.map_mem2 y (Sum.inl b)) := by
  obtain ⟨a0, ha0⟩ := h1
  have : Nonempty (Fin S.n) := ⟨a0⟩
  obtain ⟨a1, haMax⟩ := Finite.exists_max fun a => W.valuation (y (Sum.inl a))
  set μ := W.valuation (y (Sum.inl a1)) with hMuDef
  have hμ1 : 1 < μ := lt_of_lt_of_le ha0 (haMax a0)
  have imported_bound_spec : ∀ i : S.ι, W.valuation (y i) ≤ μ := by
    intro i
    rcases i with i | j
    · exact haMax i
    · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
      exact extension_scalar_mem S V W hVW y hy j e a ha hav hrel μ hμ1.le haMax
  obtain ⟨N, hNProp, hc⟩ := hZeroSet4
  obtain ⟨c, hch, hcProp, hrel⟩ := hc a1
  by_contra hno
  have hValLe : ∀ b, W.valuation (S.map_mem2 y (Sum.inl b)) ≤ 1 := fun b => not_lt.1 fun hb => hno ⟨b, hb⟩
  have hz : aeval y ((X (Sum.inl a1) : MvPolynomial S.ι Qbar) ^ N - ∑ j, c j * S.F (Sum.inl j)) = 0 := hy hrel
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X] at hz
  have heq : y (Sum.inl a1) ^ N = ∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j)) := sub_eq_zero.1 hz
  have hle : W.valuation (∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) := by
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    have hA : W.valuation (aeval y (c j)) ≤ μ ^ (N - S.d) :=
      (aeval_reduction_compatibility V W hVW (c j) (hcProp j) y μ hμ1.le imported_bound_spec).trans
        (pow_le_pow_right₀ hμ1.le (hch j).totalDegree_le)
    have hB : W.valuation (aeval y (S.F (Sum.inl j))) ≤ 1 := hValLe j
    calc W.valuation (aeval y (c j)) * W.valuation (aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) * 1 := by gcongr
      _ = μ ^ (N - S.d) := mul_one _
  rw [← heq, map_pow] at hle
  have h2 := S.two_le
  have hlt : μ ^ (N - S.d) < μ ^ N := pow_lt_pow_right₀ hμ1 (by omega)
  exact absurd hle (not_le.2 hlt)

theorem extension_valuation_comparison {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) Qbar), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, HasIntegralCoeffs4 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ l ∈ S.I)
    (hZeroSet4 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι Qbar,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, HasIntegralCoeffs4 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι Qbar) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (w : S.ι → Ω) (hw : S.On2 w) (l : ℕ) (ht : ∀ a, S.map_mem2^[l] w (Sum.inl a) ∈ W) : ∀ i, w i ∈ W := by
  have key : ∀ (m : ℕ) (y : S.ι → Ω), S.On2 y → (∃ a, 1 < W.valuation (y (Sum.inl a))) →
      ∃ b, 1 < W.valuation (S.map_mem2^[m] y (Sum.inl b)) := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      rw [Function.iterate_succ_apply]
      exact ih _ (PolarizedDynamicalSystem.On2.map_mem2 hy) (extension_scalar_residue_eq S V W hVW hint hZeroSet4 y hy h)
  have hinl : ∀ a, W.valuation (w (Sum.inl a)) ≤ 1 := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := key l w hw ⟨a, not_le.1 ha⟩
    exact absurd ((W.valuation_le_one_iff _).2 (ht b)) (not_le.2 hb)
  intro i
  rw [← W.valuation_le_one_iff]
  rcases i with i | j
  · exact hinl i
  · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
    exact extension_scalar_mem S V W hVW w hw j e a ha hav hrel 1 le_rfl hinl


theorem iterate_aeval_eq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : PolarizedDynamicalSystem k) (z : T.ι → Ω) (hz : T.On2 z)
    (hi : ∀ Q : MvPolynomial (Fin T.n) k, aeval (fun a => z (Sum.inl a)) Q = 0 → Q = 0) : T.GeneralPosition2 z := by
  have := T.prime
  let _ : Algebra (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) :=
    ((Ideal.Quotient.mk T.I).comp (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom).toAlgebra
  have hA : ∀ Q : MvPolynomial (Fin T.n) k, algebraMap (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) Q =
      Ideal.Quotient.mk T.I (rename Sum.inl Q) := fun Q => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk T.I (C c) = algebraMap (MvPolynomial (Fin T.n) k) _ (C c) := by
        rw [hA, rename_C]
      rw [h]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      rcases i with a | j
      · have h : Ideal.Quotient.mk T.I (X (Sum.inl a)) = algebraMap (MvPolynomial (Fin T.n) k) _ (X a) := by
          rw [hA, rename_X]
        rw [h]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := T.integral j
        refine ⟨χ, hm, ?_⟩
        have h := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom
          (Ideal.Quotient.mk T.I) (X (Sum.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hχ] at h
        rw [RingHom.algebraMap_toAlgebra]
        exact h.symm
  let f : (MvPolynomial T.ι k ⧸ T.I) →+* Ω := Ideal.Quotient.lift T.I (aeval z : MvPolynomial T.ι k →ₐ[k] Ω).toRingHom
    (fun a ha => (RingHom.mem_ker).1 (hz ha))
  have hf : ∀ P, f (Ideal.Quotient.mk T.I P) = aeval z P := fun P => by
    simp only [f, Ideal.Quotient.lift_mk]; rfl
  have hIndexJ : RingHom.ker f = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin T.n) k)
    rw [eq_bot_iff]
    intro Q hQ
    have hQ' : f (algebraMap (MvPolynomial (Fin T.n) k) _ Q) = 0 := (RingHom.mem_ker).1 hQ
    rw [hA, hf, aeval_rename] at hQ'
    exact (Ideal.mem_bot).2 (hi Q hQ')
  refine le_antisymm (fun P hP => ?_) hz
  have h0 : f (Ideal.Quotient.mk T.I P) = 0 := by rw [hf]; exact (RingHom.mem_ker).1 hP
  have h1 : Ideal.Quotient.mk T.I P ∈ RingHom.ker f := (RingHom.mem_ker).2 h0
  rw [hIndexJ, Ideal.mem_bot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1


theorem reduce_scalar_zero_eq (V : ValuationSubring Qbar) : residueOf V 0 = 0 := by
  unfold residueOf
  split_ifs with h
  · exact map_zero _
  · rfl

theorem reduce_coe_eq_residue2 (V : ValuationSubring Qbar) (c : V) : residueOf V (c : Qbar) = IsLocalRing.residue V c := by
  unfold residueOf
  split_ifs with h
  · rfl
  · exact absurd c.2 h

theorem extension_reduce_coe {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : W) :
    residueOrZero4 W (x : Ω) = IsLocalRing.residue W x := by
  unfold residueOrZero4
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem extension_reduce_of_mem {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : Ω) (hx : x ∈ W) :
    residueOrZero4 W x = 0 ↔ W.valuation x < 1 := by
  rw [show x = ((⟨x, hx⟩ : W) : Ω) from rfl, extension_reduce_coe, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]

theorem coeff_reduce_scalar_eq {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar) (m : σ →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, reduce_scalar_zero_eq]

theorem exists_polynomial_residue_lift {σ : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial σ (ResidueField6 V)) :
    ∃ P : MvPolynomial σ Qbar, HasIntegralCoeffs4 V P ∧ reducePoly V P = Q := by
  classical
  have hs : ∀ r : ResidueField6 V, ∃ c : V, IsLocalRing.residue V c = r := fun r => IsLocalRing.residue_surjective r
  choose L hL using hs
  refine ⟨∑ m ∈ Q.support, monomial m ((L (Q.coeff m) : V) : Qbar), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (L _).2
    · exact V.zero_mem
  · ext m
    rw [coeff_reduce_scalar_eq, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [reduce_coe_eq_residue2, hL]
    · rw [reduce_scalar_zero_eq]
      exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem residue_aeval_eq_aeval_reduce {σ Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (φ : ResidueField6 V →+* IsLocalRing.ResidueField W)
    (hφ : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W ∧ φ (residueOf V c) = residueOrZero4 W (algebraMap Qbar Ω c))
    (P : MvPolynomial σ Qbar) (hP : HasIntegralCoeffs4 V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    eval₂ φ (fun i => residueOrZero4 W (y i)) (reducePoly V P) = residueOrZero4 W (aeval y P) := by
  classical
  have hx : aeval y P = ((∑ m ∈ P.support, (⟨algebraMap Qbar Ω (P.coeff m), (hφ _ (hP m)).1⟩ : W) *
      ∏ i ∈ m.support, (⟨y i, hy i⟩ : W) ^ m i : W) : Ω) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    push_cast
    rfl
  rw [hx, extension_reduce_coe]
  unfold reducePoly
  rw [map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, map_prod]
  congr 1
  · exact (hφ _ (hP m)).2.trans (extension_reduce_coe W ⟨_, (hφ _ (hP m)).1⟩)
  · unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ m i) (extension_reduce_coe W ⟨y i, hy i⟩)
theorem good_reduction_point_compatibility (V : ValuationSubring Qbar) (h : GoodReduction5 S V) {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ) (hw : S.On2 w)
    (hG : IsReductionGeneric V W (fun a => S.map_mem2^[l] w (.inl a)))
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) Qbar), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, HasIntegralCoeffs4 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι Qbar) ^ l ∈ S.I)
    (hZeroSet4 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι Qbar,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, HasIntegralCoeffs4 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι Qbar) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I) :
    IsIntegralSpecialization S V W w := by
  classical
  have := residueField_isAlgClosed V
  have hC : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W ∧ (W.valuation (algebraMap Qbar Ω c) < 1 ↔ residueOf V c = 0) := by
    intro c hc
    have hIntC : HasIntegralCoeffs4 V (C c : MvPolynomial (Fin S.n) Qbar) := by
      intro m
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact V.zero_mem
    obtain ⟨h1, h2⟩ := hG _ hIntC
    rw [aeval_C] at h1 h2
    refine ⟨h1, h2.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have := congrArg (fun Q => Q.coeff 0) h0
      simpa [coeff_reduce_scalar_eq] using this
    · ext m
      rw [coeff_reduce_scalar_eq, coeff_C]
      split_ifs
      · simp [h0]
      · simp [reduce_scalar_zero_eq]
  have hVW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W := fun c hc => (hC c hc).1
  have hwMem : ∀ i, w i ∈ W := by
    refine extension_valuation_comparison S V W hVW hint hZeroSet4 w hw l fun a => ?_
    have hIntC : HasIntegralCoeffs4 V (X a : MvPolynomial (Fin S.n) Qbar) := by
      intro m
      rw [show (X a : MvPolynomial (Fin S.n) Qbar) = monomial (Finsupp.single a 1) 1 from rfl, coeff_monomial]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    simpa using (hG _ hIntC).1
  let inclVW : V →+* W := ((algebraMap Qbar Ω).comp V.subtype).codRestrict W fun c => hVW c c.2
  let φ : ResidueField6 V →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) ((IsLocalRing.residue W).comp inclVW) fun c hc => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      refine ((hC c c.2).2).2 ?_
      rw [reduce_coe_eq_residue2, IsLocalRing.residue_eq_zero_iff]
      exact hc
  have hφ : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W ∧ φ (residueOf V c) = residueOrZero4 W (algebraMap Qbar Ω c) := by
    intro c hc
    refine ⟨hVW c hc, ?_⟩
    rw [show c = ((⟨c, hc⟩ : V) : Qbar) from rfl, reduce_coe_eq_residue2]
    rw [show algebraMap Qbar Ω ((⟨c, hc⟩ : V) : Qbar) = ((inclVW ⟨c, hc⟩ : W) : Ω) from rfl, extension_reduce_coe]
    rfl
  let _ : Algebra (ResidueField6 V) (IsLocalRing.ResidueField W) := φ.toAlgebra
  have hEvalMem : ∀ {σ : Type} (P : MvPolynomial σ Qbar), HasIntegralCoeffs4 V P → ∀ y : σ → Ω, (∀ i, y i ∈ W) →
      aeval (fun i => residueOrZero4 W (y i)) (reducePoly V P) = residueOrZero4 W (aeval y P) := by
    intro σ P hP y hy
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    exact residue_aeval_eq_aeval_reduce V W φ hφ P hP y hy
  have hIterMem : ∀ j i, S.map_mem2^[j] w i ∈ W := by
    intro j
    induction j with
    | zero => simpa using hwMem
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact valuation_aeval_reduction_bound V W hVW _ (h.coef i) _ ih
  let T := reducedSystem S V h
  let residuePoint : T.ι → IsLocalRing.ResidueField W := fun i => residueOrZero4 W (w i)
  have hIterEq : ∀ j, T.map_mem2^[j] residuePoint = fun i => residueOrZero4 W (S.map_mem2^[j] w i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact hEvalMem (S.F i) (h.coef i) _ (hIterMem j)
  have hOn : T.On2 residuePoint := by
    show reducedDefiningIdeal S V ≤ defectIdeal (ResidueField6 V) residuePoint
    refine Ideal.span_le.2 ?_
    rintro _ ⟨Q, ⟨hQMem, hImageLe2⟩, rfl⟩
    show aeval (fun i => residueOrZero4 W (w i)) (reducePoly V Q) = 0
    rw [hEvalMem Q hImageLe2 w hwMem, (RingHom.mem_ker).1 (hw hQMem)]
    exact (extension_reduce_of_mem W 0 W.zero_mem).2 (by simp)
  have hIterProp : ∀ j, T.On2 (T.map_mem2^[j] residuePoint) := by
    intro j
    induction j with
    | zero => exact hOn
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact PolarizedDynamicalSystem.On2.map_mem2 ih
  have hGenPosIter : T.GeneralPosition2 (T.map_mem2^[l] residuePoint) := by
    refine iterate_aeval_eq T _ (hIterProp l) fun Q hQ => ?_
    obtain ⟨P, hIntegral82, rfl⟩ := exists_polynomial_residue_lift V Q
    refine ((hG P hIntegral82).2).1 ?_
    have hz := hEvalMem P hIntegral82 (fun a => S.map_mem2^[l] w (.inl a)) fun a => hIterMem l _
    rw [hIterEq l] at hQ
    exact (extension_reduce_of_mem W _ (valuation_aeval_reduction_bound V W hVW P hIntegral82 _ fun a => hIterMem l _)).1 (hz.symm.trans hQ)
  have hGenPos : T.GeneralPosition2 residuePoint := by
    have key : ∀ j (y : T.ι → IsLocalRing.ResidueField W), T.On2 y → T.GeneralPosition2 (T.map_mem2^[j] y) → T.GeneralPosition2 y := by
      intro j
      induction j with
      | zero => intro y _ hy; exact hy
      | succ j ih =>
        intro y hy hg
        rw [Function.iterate_succ_apply] at hg
        exact (PolarizedDynamicalSystem.generalPosition_map T hy).1 (ih _ (PolarizedDynamicalSystem.On2.map_mem2 hy) hg)
    exact key l residuePoint hOn hGenPosIter
  refine ⟨hwMem, fun P hP => ⟨fun hlt => ?_, fun hmem => ?_⟩⟩
  · have h0 : aeval (fun i => residueOrZero4 W (w i)) (reducePoly V P) = 0 := by
      rw [hEvalMem P hP w hwMem]
      exact (extension_reduce_of_mem W _ (valuation_aeval_reduction_bound V W hVW P hP w hwMem)).2 hlt
    have h1 : reducePoly V P ∈ defectIdeal (ResidueField6 V) residuePoint := (RingHom.mem_ker).2 h0
    rw [hGenPos] at h1
    exact h1
  · have h1 : aeval (fun i => residueOrZero4 W (w i)) (reducePoly V P) = 0 := (RingHom.mem_ker).1 (hOn hmem)
    rw [hEvalMem P hP w hwMem] at h1
    exact (extension_reduce_of_mem W _ (valuation_aeval_reduction_bound V W hVW P hP w hwMem)).1 h1

theorem almost_all_point_reduction : ForAlmostAllResiduePrimes fun V => GoodReduction5 S V → ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ),
    S.On2 w → IsReductionGeneric V W (fun a => S.map_mem2^[l] w (.inl a)) → IsIntegralSpecialization S V W w := by
  obtain ⟨_, hRelExists, hRel9⟩ := scheme_satisfies_condition S
  choose e a ha hrel using hRelExists
  obtain ⟨N, hN, hc⟩ := hRel9
  choose c hch hBound2_4 using hc
  have h1 : ForAlmostAllResiduePrimes fun V => ∀ j : Fin S.M, ∀ k : Fin (e j + 1), HasIntegralCoeffs4 V (a j k) :=
    ForAlmostAllResiduePrimes.all (q := fun j V => ∀ k : Fin (e j + 1), HasIntegralCoeffs4 V (a j k)) fun j =>
      ForAlmostAllResiduePrimes.all (q := fun (k : Fin (e j + 1)) V => HasIntegralCoeffs4 V (a j k)) fun k => ForAlmostAllResiduePrimes.has_integral_coeffs _
  have h2 : ForAlmostAllResiduePrimes fun V => ∀ i : Fin S.n, ∀ j : Fin S.n, HasIntegralCoeffs4 V (c i j) :=
    ForAlmostAllResiduePrimes.all (q := fun i V => ∀ j : Fin S.n, HasIntegralCoeffs4 V (c i j)) fun i =>
      ForAlmostAllResiduePrimes.all (q := fun j V => HasIntegralCoeffs4 V (c i j)) fun j => ForAlmostAllResiduePrimes.has_integral_coeffs _
  obtain ⟨m, hm, hq⟩ := ForAlmostAllResiduePrimes.and10 h1 h2
  refine ⟨m, hm, fun p hp hMapMonic4 V hV hVProp Ω _ _ W w l hw hG => ?_⟩
  obtain ⟨hv1, hqRest⟩ := hq p hp hMapMonic4 V hV
  exact good_reduction_point_compatibility S V hVProp W w l hw hG
    (fun j => ⟨e j, a j, ha j, fun k hk => hv1 j ⟨k, by omega⟩, hrel j⟩)
    ⟨N, hN, fun i => ⟨c i, hch i, hqRest i, hBound2_4 i⟩⟩
theorem scalar_reduce_zero (V : ValuationSubring Qbar) : residueOf V 0 = 0 := by
  unfold residueOf
  rw [dif_pos V.zero_mem]
  exact map_zero _

theorem coeff_reduce_apply {ι : Type} (V : ValuationSubring Qbar) (P : MvPolynomial ι Qbar) (m : ι →₀ ℕ) :
    (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  unfold reducePoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, scalar_reduce_zero]

theorem reduce_rename_of_injective {σ τ : Type} (V : ValuationSubring Qbar) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ Qbar) : reducePoly V (rename f P) = rename f (reducePoly V P) ∧ (HasIntegralCoeffs4 V P → HasIntegralCoeffs4 V (rename f P)) := by
  have key : ∀ d : τ →₀ ℕ, (∃ u : σ →₀ ℕ, u.mapDomain f = d ∧ (rename f P).coeff d = P.coeff u ∧
      (rename f (reducePoly V P)).coeff d = (reducePoly V P).coeff u) ∨
      ((rename f P).coeff d = 0 ∧ (rename f (reducePoly V P)).coeff d = 0) := by
    intro d
    by_cases h : ∃ u : σ →₀ ℕ, u.mapDomain f = d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inl ⟨u, rfl, coeff_rename_mapDomain f hf P u, coeff_rename_mapDomain f hf _ u⟩
    · push Not at h
      exact Or.inr ⟨coeff_rename_eq_zero f P d (fun u hu => absurd hu (h u)),
        coeff_rename_eq_zero f _ d (fun u hu => absurd hu (h u))⟩
  refine ⟨?_, ?_⟩
  · ext d
    rw [coeff_reduce_apply]
    rcases key d with ⟨u, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, coeff_reduce_apply]
    · rw [h1, h2, scalar_reduce_zero]
  · intro hP d
    rcases key d with ⟨u, -, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hP u
    · rw [h1]; exact V.zero_mem

theorem IsIntegralSpecialization.reduce_compatible_coordinates {S : Scheme2 Qbar} {V} (h : GoodReduction5 S V) {Ω : Type} [Field Ω] [Algebra Qbar Ω] {W : ValuationSubring Ω}
    (hW : ∀ c ∈ V, algebraMap Qbar Ω c ∈ W) {w : S.ι → Ω} (hw : IsIntegralSpecialization S V W w) : IsReductionGeneric V W fun a => w (.inl a) := by
  intro P hP
  have he : aeval (fun a => w (.inl a)) P = aeval w (rename Sum.inl P) := by
    rw [aeval_rename]; rfl
  obtain ⟨hr, hWitness⟩ := reduce_rename_of_injective V Sum.inl Sum.inl_injective P
  refine ⟨?_, ?_⟩
  · rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hW _ (hP d)) (prod_mem fun i _ => pow_mem (hw.1 _) _)
  · rw [he, hw.2 _ (hWitness hP), hr]
    constructor
    · exact h.indep _
    · intro h0; rw [h0, map_zero]; exact (reducedDefiningIdeal S V).zero_mem
end
end BoundContext
