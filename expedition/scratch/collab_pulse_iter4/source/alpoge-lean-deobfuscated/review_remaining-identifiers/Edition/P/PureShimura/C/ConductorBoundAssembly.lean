/- Reading edition
Derives the conductor bound statement from polynomial closure properties, an integrality
valuation input and the commuting set cardinality bound under the standing definability
assumptions.
-/

import P.PureShimura.C.ConductorFactorizationEstimates
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open E (ComplexSubfield IsMinimalFlat)
open GeometricPointStabilizers (AllIntegral DiagonalTorsion ExplicitAbc respectsWeights HasIntegralScaling IsAnalyticallyIrreducible)
open W (isIrreducibleDatum)
theorem conductor_bound_of_inputs [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] [hzPrimeBound] (hPolyClosure : PureShimura2.PadicLevelBounds.T.polynomialClosureProperties) (hClosureInput : BoundedSplitPrimeForPairs) (hF : ProjectiveEmbeddingFromForms) : PureShimura2.PadicLevelBounds.T.conductorBoundStatement := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := hPolyClosure D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  have hTLogDefect := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hT'.le
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.mem_roots_map_of_eval_eq_zero.1.pt.2.1
  have hN : IsLeast {N | HasIntegralScaling i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have hNNeZero : i.N ≠ 0 := hN.1.1.ne'
  have hFiniteL : FiniteDimensional ℚ s.L := s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.1
  have hFiniteLAlt : FiniteDimensional ℚ s.L' := s.mem_roots_map_of_eval_eq_zero.2.1.pt.2.2.1
  have hSupFinrankLe : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.mem_roots_map_of_eval_eq_zero.2.2
  have hPsiMemL : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨muWitness, -, hMuCond, hMuSpec, -⟩ := s.proj2.1.mu
  let selectedPrimes : Finset pairConsistencyIndicator := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : pairConsistencyIndicator, ∃ (v : Place2 l) (h x E F hw : Vec2 D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ selectedPrimes →
      (killingMatrix2 D.L ℂ).det ≠ 0 ∧ WeightControlled s.R (degreeBlock i.tPrime) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        FieldInequalityAt D.L v.toVal (degreeBlock i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ selectedPrimes
    swap
    · exact ⟨(hClosureInput l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨hMemPrimeFactors, hFilterProp2⟩ := Finset.mem_filter.1 hl
    have hLDvdN : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hMemPrimeFactors)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => not_dvd_both_of_minimal hN l.2 h hLDvdN
    obtain ⟨m, j, k, hm, hint, hEntryCond⟩ := exists_nonintegral_witness hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (hPsiMemL j k)
    obtain ⟨v, hValSpec⟩ := (hClosureInput l).2.2 c (i.N.factorization l - 1) _ (minpoly_degree_le hFiniteL hFiniteLAlt hSupFinrankLe hz) hint hEntryCond
    rw [map_mul, val_natCast_coprime_eq_one v hm, one_mul, Nat.sub_add_cancel hA] at hValSpec
    have hpd := s.pd v.toVal (by have := val_natCast_coprime_eq_one v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := inv_val_eq_pow_factorization v hq.ne'
    have hDetNeZero18 : (killingMatrix2 D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have hValPsiNonneg : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have hPowReassoc : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have hInvValPowLt : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ hValPsiNonneg (not_lt.1 hh) _
      rw [hPowReassoc] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 hFilterProp2
      linarith
    have hP := hC D.L D'.L ℂ (degreeBlock i.𝔱) (degreeBlock i.tPrime) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ muWitness hMuCond hMuSpec j k hInvValPowLt
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have hRPowNonneg : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have hPrimePowSplit : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) hValPsiNonneg) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have hScaledPrimePow : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [hPrimePowSplit, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left hValSpec hRPowNonneg
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [hPowReassoc, one_mul]
      exact le_of_mul_le_mul_right hScaledPrimePow hpos
    obtain ⟨c1, hExponentCond, a0, ha0Spec, hRest⟩ := exponent_choice_bounds l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨hDetNeZero18, htp, ⟨hcop, a0, ?_, hr0, c1, hExponentCond, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (ha0Spec.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : pairConsistencyIndicator → Vec2 D.n ℂ × Vec2 D.n ℂ × Vec2 D.n ℂ × Vec2 D.n ℂ × Vec2 D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have hNProdBound : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ selectedPrimes, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine le_of_factorization_bounds_primes hNNeZero hq.ne' selectedPrimes a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have hMemPrimeFactors : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, hNNeZero⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨hMemPrimeFactors, not_le.1 hh⟩)
  rcases selectedPrimes.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at hNProdBound
    exact hNProdBound.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, hProdSpec⟩ := exists_fiber_prod_bound selectedPrimes ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have hDetNeZero18 := (hs l₀ hl₀).1
  have hsub : selectedPrimes.image ty ⊆ selectedPrimes.image h ×ˢ (selectedPrimes.image x ×ˢ (selectedPrimes.image E ×ˢ (selectedPrimes.image F ×ˢ
      (selectedPrimes.image hw ×ˢ selectedPrimes.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have hCardImageH : (selectedPrimes.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(selectedPrimes.image h)) hDetNeZero18 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.isBounded_iff2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.norm_charpoly_root_le _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hCardImageX : (selectedPrimes.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(selectedPrimes.image x)) hDetNeZero18 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨weightsBounded_mono c2 (hs l hl).2.1.ty.isBounded_iff2.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.norm_charpoly_root_le _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hCardImageHw : (selectedPrimes.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(selectedPrimes.image hw)) hDetNeZero18 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.norm_charpoly_root_le _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hCardImageZ : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using rootData_m_le s.R)
  have hFE : (selectedPrimes.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans hCardImageZ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hCardImageF : (selectedPrimes.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans hCardImageZ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (selectedPrimes.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul hCardImageH (Nat.mul_le_mul hCardImageX (Nat.mul_le_mul hFE (Nat.mul_le_mul hCardImageF
      (Nat.mul_le_mul hCardImageHw (card_finset_prop_le_two _)))))
  have hmem : ∀ l ∈ selectedPrimes.filter (fun l => ty l = ty l₀), l ∈ selectedPrimes ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨hMemPrimeFactors, hFilterProp2⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at hFilterProp2
    exact ⟨hMemPrimeFactors, hFilterProp2.1, hFilterProp2.2.2.2.2.1⟩
  let τ : SeparationBoundData s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, selectedPrimes.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨hPrimeMem, hh, hPrimeCond⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, hPrimeAux, hResidueLift, hQuinticRelation, hQuinticImage, hLarge⟩, -⟩ := hs l hPrimeMem
      refine ⟨p1, p2, hPrimeAux, hResidueLift, hQuinticRelation, hQuinticImage, ?_⟩
      rw [← hh, ← hPrimeCond]
      exact hLarge⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ selectedPrimes.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ selectedPrimes.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ selectedPrimes, l.1 ^ a l) ^ (8 * c ^ 2) := hNProdBound
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ selectedPrimes.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact hProdSpec.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))
end PureShimura2.PadicLevelBounds
