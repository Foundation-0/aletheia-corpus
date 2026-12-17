/- Reading edition
Gathers p-adic valuation facts on integers, minimal integrality denominators and prime
factorization product bounds, then combines polynomial closure and integrality inputs to
prove the conductor bound statement.
-/

import Mathlib
import P.PureShimura.A.ArithmeticGroupCellStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open E (ComplexSubfield IsMinimalFlat)
open GeometricPointStabilizers (AllIntegral DiagonalTorsion ExplicitAbc respectsWeights HasIntegralScaling IsAnalyticallyIrreducible)
open W (isIrreducibleDatum)

theorem weightsBounded_mono {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {c c' : ℕ} {h : Vec2 n K}
    (hc : c ≤ c') (hz : residualTerm2 L c h) : residualTerm2 L c' h := by
  unfold residualTerm2 at *
  rw [eq_top_iff, ← hz]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem rootData_m_le {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) :
    R.m ≤ n := by
  have li : LinearIndependent K R.z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (R.π i).mulVecLin hg
    rw [map_sum, map_zero] at h1
    simp only [map_smul, Matrix.mulVecLin_apply] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(R.consequence_of_common_and_shared j).2.2.1 i (Ne.symm hj), smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), (R.consequence_of_common_and_shared i).2.1] at h1
    exact (smul_eq_zero.1 h1).resolve_right (R.consequence_of_common_and_shared i).1
  have := li.fintype_card_le_finrank
  simpa using this

theorem card_finset_prop_le_two (s : Finset Prop) : s.card ≤ 2 := by
  classical
  have : s ⊆ {True, False} := fun p _ => by
    rcases Classical.propComplete p with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem isIntegral_natCast5 (m : ℕ) : IsIntegral ℤ (m : ℂ) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (m : ℤ)))

theorem exponent_choice_bounds {l r : ℝ} (l1 : 1 < l) (hRPos15 : 0 < r) {c k : ℕ} (c2 : 2 ≤ c) (hk : 1 ≤ k)
    (hK : r ^ (2 * c ^ 2) * l ^ k ≤ 1) {a : ℕ} (ha : a = max 1 (k / (4 * c ^ 2))) :
    r * l ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l ^ a ≤ 1 ∧ 0 < a ∧ a ≤ k ∧ k < 4 * c ^ 2 * (a + 1) := by
  have m0 : 0 < 4 * c ^ 2 := by positivity
  have hdm := Nat.div_add_mod k (4 * c ^ 2)
  have hModLt := Nat.mod_lt k m0
  have hDivLeSelf := Nat.div_le_self k (4 * c ^ 2)
  have a1 : 1 ≤ a := by rw [ha]; exact le_max_left _ _
  have hALeK : a ≤ k := by rw [ha]; exact max_le hk hDivLeSelf
  have ta : k / (4 * c ^ 2) ≤ a := by rw [ha]; exact le_max_right _ _
  have hKLtMul : k < 4 * c ^ 2 * (a + 1) := by
    have : 4 * c ^ 2 * (k / (4 * c ^ 2)) ≤ 4 * c ^ 2 * a := Nat.mul_le_mul_left _ ta
    nlinarith
  have key : 2 * c ^ 2 * (2 * a - 2) < k := by
    rcases Nat.eq_zero_or_pos (k / (4 * c ^ 2)) with h0 | h0
    · have : a = 1 := by rw [ha, h0]; rfl
      subst this; simp; omega
    · have e : a = k / (4 * c ^ 2) := by rw [ha]; exact max_eq_right h0
      have hx : 2 * a - 2 + 2 = 2 * a := by omega
      have h5 : 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 4 * c ^ 2 * a := by
        calc 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 2 * c ^ 2 * (2 * a - 2 + 2) := by ring
          _ = 2 * c ^ 2 * (2 * a) := by rw [hx]
          _ = 4 * c ^ 2 * a := by ring
      rw [← e] at hdm
      omega
  have hOneLtPow : (1 : ℝ) < l ^ k := one_lt_pow₀ l1 (by omega)
  have hRPowPos : 0 < r ^ (2 * c ^ 2) := pow_pos hRPos15 _
  have r1 : r < 1 := by
    by_contra h
    have : 1 ≤ r ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    nlinarith
  refine ⟨?_, ?_, a1, hALeK, hKLtMul⟩
  · by_contra h
    have h2 : 1 ≤ (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    have h3 : l ^ (2 * c ^ 2 * (2 * a - 2)) < l ^ k := pow_lt_pow_right₀ l1 key
    have e : (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) = r ^ (2 * c ^ 2) * l ^ (2 * c ^ 2 * (2 * a - 2)) := by
      rw [mul_pow, ← pow_mul, mul_comm (2 * a - 2)]
    rw [e] at h2
    nlinarith [mul_lt_mul_of_pos_left h3 hRPowPos]
  · have hc3 : 2 * c ^ 2 ≤ c ^ 3 := by
      calc 2 * c ^ 2 ≤ c * c ^ 2 := Nat.mul_le_mul_right _ c2
        _ = c ^ 3 := by ring
    have h4 : r ^ c ^ 3 ≤ r ^ (2 * c ^ 2) := pow_le_pow_of_le_one hRPos15.le r1.le hc3
    have h5 : l ^ a ≤ l ^ k := pow_le_pow_right₀ l1.le hALeK
    calc r ^ c ^ 3 * l ^ a ≤ r ^ (2 * c ^ 2) * l ^ k := mul_le_mul h4 h5 (by positivity) hRPowPos.le
      _ ≤ 1 := hK

theorem val_natCast_eq_padicNorm {l : ℕ} [Fact l.Prime] (v : Place2 l) (m : ℕ) : v.ν (m : ℂ) = ‖(m : ℚ_[l])‖ := by
  rw [← v.nm, map_natCast v.κ]

theorem val_natCast_coprime_eq_one {l : ℕ} [Fact l.Prime] (v : Place2 l) {m : ℕ} (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  rw [val_natCast_eq_padicNorm, show (m : ℚ_[l]) = ((m : ℚ) : ℚ_[l]) from (Rat.cast_natCast m).symm,
    Padic.eq_padicNorm, (padicNorm.nat_eq_one_iff m).2 h]
  simp

theorem inv_val_eq_pow_factorization {l : ℕ} [Fact l.Prime] (v : Place2 l) {q : ℕ} (hq : q ≠ 0) :
    (v.ν (q : ℂ))⁻¹ = (l : ℝ) ^ (q.factorization l) := by
  rw [val_natCast_eq_padicNorm, show (q : ℚ_[l]) = ((q : ℚ) : ℚ_[l]) from (Rat.cast_natCast q).symm,
    Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq), padicValRat.of_nat,
    ← Nat.factorization_def q Fact.out]
  push_cast
  rw [_root_.zpow_neg, inv_inv, zpow_natCast]

theorem not_dvd_both_of_minimal {D D' : Datum2} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | HasIntegralScaling ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (hDvdQ : l ∣ Q) (hDvdN : l ∣ N) : False := by
  obtain ⟨⟨hpos, j, hj⟩, hNCond⟩ := hN
  obtain ⟨N', rfl⟩ := hDvdN
  obtain ⟨Q', rfl⟩ := hDvdQ
  have hN' : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hmem : HasIntegralScaling ψ (l * Q') N' := ⟨hN', j + 1, fun a b => by
    have h := hj a b
    have e : (((N' * (l * Q') ^ (j + 1) : ℕ) : ℂ) • ψ) a b =
        (Q' : ℂ) * ((((l * N') * (l * Q') ^ j : ℕ) : ℂ) • ψ) a b := by
      simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact (isIntegral_natCast5 Q').mul h⟩
  have h1 : l * N' ≤ N' := hNCond hmem
  have h2 : 2 * N' ≤ l * N' := Nat.mul_le_mul_right _ hl.two_le
  linarith

theorem exists_nonintegral_witness {D D' : Datum2} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | HasIntegralScaling ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (hDvdQ : ¬ l ∣ Q) (hA : 1 ≤ N.factorization l) :
    ∃ (m : ℕ) (a : Fin D'.n) (b : Fin D.n), ¬ l ∣ m ∧
      IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1 + 1) * ((m : ℂ) * ψ a b)) ∧
      ¬ IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1) * ((m : ℂ) * ψ a b)) := by
  obtain ⟨⟨hpos, j, hj⟩, hNCond⟩ := hN
  have hNM : l ^ N.factorization l * (N / l ^ N.factorization l) = N := Nat.ordProj_mul_ordCompl_eq_self N l
  have hNotDvdOrdCompl : ¬ l ∣ N / l ^ N.factorization l := Nat.not_dvd_ordCompl hl hpos.ne'
  generalize N / l ^ N.factorization l = M at hNM hNotDvdOrdCompl
  generalize hFactorizationEq : N.factorization l = A at hNM hA ⊢
  have hMPos : 0 < M := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hNM; omega)
  have hll : l * l ^ (A - 1) = l ^ A := by rw [← pow_succ']; congr 1; omega
  have hlt : l ^ (A - 1) * M < N := by
    rw [← hNM, ← hll, mul_assoc]
    have : 0 < l ^ (A - 1) * M := Nat.mul_pos (pow_pos hl.pos _) hMPos
    nlinarith [hl.two_le]
  have hnot : ¬ ∀ a, AllIntegral ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a) := fun h =>
    absurd (hNCond ⟨Nat.mul_pos (pow_pos hl.pos _) hMPos, j, h⟩) (not_le.2 hlt)
  obtain ⟨a, ha⟩ := not_forall.1 hnot
  obtain ⟨b, hb⟩ := not_forall.1 ha
  refine ⟨M * Q ^ j, a, b, fun h => ?_, ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · exact hNotDvdOrdCompl h
    · exact hDvdQ (hl.dvd_of_dvd_pow h)
  · have h0 := hj a b
    have e : (((N * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1 + 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Nat.sub_add_cancel hA, Matrix.smul_apply, smul_eq_mul, ← hNM]; push_cast; ring
    rw [← e]; exact h0
  · intro h0
    have hb' : ¬ IsIntegral ℤ ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b) := hb
    apply hb'
    have e : (((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]; exact h0

theorem minpoly_degree_le {L L' : ComplexSubfield} (hL : FiniteDimensional ℚ L) (hL' : FiniteDimensional ℚ L') {c : ℕ}
    (hc : Module.finrank ℚ ↥(L ⊔ L') ≤ c) {z : ℂ} (hz : z ∈ L) : (minpoly ℚ z).natDegree ≤ c := by
  have hz' : z ∈ L ⊔ L' := (le_sup_left : L ≤ L ⊔ L') hz
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz'⟩ : ↥(L ⊔ L'))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(L ⊔ L') := minpoly.natDegree_le _
    _ ≤ c := hc

theorem prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem prod_pow_factorization_dvd {q : ℕ} (hq : q ≠ 0) (S : Finset ℕ) : ∏ p ∈ S, p ^ q.factorization p ∣ q := by
  classical
  calc ∏ p ∈ S, p ^ q.factorization p ∣ ∏ p ∈ S ∪ q.primeFactors, p ^ q.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        refine (Finset.prod_subset Finset.subset_union_right fun x _ hx => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hx
        simp [hx]
    _ = q := prod_primeFactors_pow hq

theorem le_of_factorization_bounds {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset ℕ) (a : ℕ → ℕ) (hS : S ⊆ N.primeFactors)
    (h1 : ∀ p ∈ N.primeFactors, p ∉ S → N.factorization p ≤ u * q.factorization p)
    (h2 : ∀ p ∈ S, N.factorization p ≤ u * q.factorization p + w * a p) :
    N ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
  classical
  calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (prod_primeFactors_pow hN).symm
    _ ≤ ∏ p ∈ N.primeFactors, ((p ^ q.factorization p) ^ u * (if p ∈ S then (p ^ a p) ^ w else 1)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have l1 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        split_ifs with hpS
        · rw [← pow_mul, ← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right l1 (by have := h2 p hpS; linarith [mul_comm (q.factorization p) u, mul_comm (a p) w])
        · rw [mul_one, ← pow_mul]
          exact Nat.pow_le_pow_right l1 (by have := h1 p hp hpS; linarith [mul_comm (q.factorization p) u])
    _ = (∏ p ∈ N.primeFactors, p ^ q.factorization p) ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_mem, Finset.inter_eq_right.2 hS, Finset.prod_pow]
    _ ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        gcongr
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (prod_pow_factorization_dvd hq _)

theorem le_of_factorization_bounds_primes {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset pairConsistencyIndicator) (a : pairConsistencyIndicator → ℕ)
    (hS : ∀ l ∈ S, l.1 ∣ N) (h1 : ∀ l : pairConsistencyIndicator, l.1 ∣ N → l ∉ S → N.factorization l ≤ u * q.factorization l)
    (h2 : ∀ l ∈ S, N.factorization l ≤ u * q.factorization l + w * a l) :
    N ≤ q ^ u * (∏ l ∈ S, l.1 ^ a l) ^ w := by
  classical
  let e : pairConsistencyIndicator ↪ ℕ := ⟨fun l => l.1, Subtype.val_injective⟩
  let a' : ℕ → ℕ := fun p => if h : p.Prime then a ⟨p, h⟩ else 0
  have ha' : ∀ l : pairConsistencyIndicator, a' l.1 = a l := fun l => by dsimp only [a']; rw [dif_pos l.2]; rfl
  have hProdMapEq : ∏ l ∈ S, l.1 ^ a l = ∏ p ∈ S.map e, p ^ a' p := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun l _ => by rw [← ha' l]; rfl
  rw [hProdMapEq]
  refine le_of_factorization_bounds hN hq (S.map e) a' (fun p hp => ?_) (fun p hp hpS => ?_) (fun p hp => ?_)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    exact Nat.mem_primeFactors.2 ⟨l.2, hS l hl, hN⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    refine h1 ⟨p, hpr⟩ (Nat.dvd_of_mem_primeFactors hp) fun hl => hpS ?_
    exact Finset.mem_map.2 ⟨⟨p, hpr⟩, hl, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    have := h2 l hl
    rw [show e l = l.1 from rfl, ha' l]
    exact this

theorem exists_fiber_prod_bound {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (w : α → ℕ) (hS : S.Nonempty) :
    ∃ t ∈ S.image g, ∏ x ∈ S, w x ≤ (∏ x ∈ S with g x = t, w x) ^ (S.image g).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx)]
  obtain ⟨t, ht, hmax⟩ := (S.image g).exists_max_image (fun t => ∏ x ∈ S with g x = t, w x) (hS.image g)
  exact ⟨t, ht, Finset.prod_le_pow_card _ _ _ hmax⟩


theorem conductor_bound_of_inputs2 (hPolyClosure : polynomialClosureProperties) (hClosureInput : BoundedSplitPrimeForPairs) (hF : ProjectiveEmbeddingFromForms) : conductorBoundStatement := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := hPolyClosure D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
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
    have hDvdN : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hMemPrimeFactors)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => not_dvd_both_of_minimal hN l.2 h hDvdN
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
    obtain ⟨c1, hExponentCond, a0, hALeK, hKLtMul⟩ := exponent_choice_bounds l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨hDetNeZero18, htp, ⟨hcop, a0, ?_, hr0, c1, hExponentCond, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (hALeK.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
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
