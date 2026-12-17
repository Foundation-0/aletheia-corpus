/- Reading edition
Collects basic lemmas on complex valuation subrings, almost-all-primes quantifiers,
homogeneous functions under scalar action, and vanishing conditions, then combines them to
prove the prime-power orbit assembly.
-/

import Mathlib
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart LocalAlgebraicChart SubFamily Control UniformResiduesBelowDepth IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible ResidueProductClosure commonUnitTranslate ReductionSplitData)

theorem valuation_natCast_eq_one_of_not_dvd8 (V : ValuationSubring ℂ) {p d : ℕ} (hp : p.Prime)
    (hV : V.valuation (p : ℂ) < 1) (hd : ¬ p ∣ d) : V.valuation (d : ℂ) = 1 := by
  have hle : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  have hg := Nat.gcd_eq_gcd_ab p d
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have h1 : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p d : ℂ) + (d : ℂ) * (Nat.gcdB p d : ℂ) := by
    exact_mod_cast hg
  have hValLeOne : V.valuation (d : ℂ) ≤ 1 := by simpa using hle d
  by_contra hNonzero
  have hlt : V.valuation (d : ℂ) < 1 := lt_of_le_of_ne hValLeOne hNonzero
  have h2 : V.valuation (1 : ℂ) < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hV
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at h2

theorem mem_valuationSubring_of_isIntegral7 (V : ValuationSubring ℂ) (x : ℂ) (hx : IsIntegral ℤ x) : x ∈ V := by
  have hWitness : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).2 y.2,
      fun r h => ⟨⟨r, (V.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  have h := hWitness.mem_of_integral (IsIntegral.tower_top (A := V) hx)
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 h)

theorem algebraic_mem_valuationSubring_ae (a : ℂ) (ha : a ∈ AlgNumbers) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → a ∈ V := by
  have hq : IsAlgebraic ℚ a := mem_algebraicClosure_iff.1 ha
  have hz : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hpn V hV => ?_⟩
  have hmem : (y : ℂ) * a ∈ V := by
    have := mem_valuationSubring_of_isIntegral7 V _ hyi
    rwa [zsmul_eq_mul] at this
  have hyv : V.valuation (y : ℂ) = 1 := by
    have h := valuation_natCast_eq_one_of_not_dvd8 V hp hV hpn
    rcases Int.natAbs_eq y with hy | hy
    · rw [hy, Int.cast_natCast]; exact h
    · rw [hy, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  have hValEq : V.valuation a = V.valuation ((y : ℂ) * a) := by rw [map_mul, hyv, one_mul]
  exact (V.valuation_le_one_iff a).1 (hValEq ▸ (V.valuation_le_one_iff _).2 hmem)

theorem almostAllPrimes_and3 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : ForAlmostAllPrimes P) (hQ : ForAlmostAllPrimes Q) :
    ForAlmostAllPrimes fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hpd V hV =>
    ⟨h p hp (fun hd => hpd (Dvd.dvd.mul_right hd _)) V hV,
      h' p hp (fun hd => hpd (Dvd.dvd.mul_left hd _)) V hV⟩⟩

theorem almostAllPrimes_forall_fintype {ι : Type} [Fintype ι] {P : ι → ℕ → ValuationSubring ℂ → Prop}
    (h : ∀ i, ForAlmostAllPrimes (P i)) : ForAlmostAllPrimes fun p V => ∀ i, P i p V := by
  choose N hN hP using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hpd V hV i =>
    hP i p hp (fun hd => hpd (hd.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem residueFrobenius_of_le2 {K K' : TriBits} (hle : K ≤ K') (V : ValuationSubring ℂ) (p : ℕ)
    (h : IteratedContraction K' V p) : IteratedContraction K V p := fun a ha hWitness => h a (hle ha) hWitness

theorem splitPrimes_forall_fintype {ι : Type} [Fintype ι] {P : ι → ∀ p, Place2 p → Prop} (h : ∀ i, FunctionalTranscendence (P i)) :
    FunctionalTranscendence fun p v => ∀ i, P i p v := by
  choose K hK hP using h
  have hfin : ∀ i, FiniteDimensional ℚ (K i) := hK
  obtain ⟨N, hN, hh⟩ := almostAllPrimes_forall_fintype (P := fun i p V => ∀ h, IteratedContraction (K i) V p → P i p ⟨V, h⟩) hP
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite, N, hN,
    fun p hp hpd V hV hl hFlag3 i => hh p hp hpd V hV i hl (residueFrobenius_of_le2 (le_iSup K i) V p hFlag3)⟩

theorem splitPrimes_and {P Q : ∀ p, Place2 p → Prop} (hP : FunctionalTranscendence P) (hQ : FunctionalTranscendence Q) :
    FunctionalTranscendence fun p v => P p v ∧ Q p v := by
  have := splitPrimes_forall_fintype (ι := Bool) (P := fun b => if b then P else Q) (by
    intro b; cases b <;> simpa)
  obtain ⟨K, hK, h⟩ := this
  obtain ⟨N, hN, hh⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs =>
    ⟨by simpa using hh p hp hpd V hV hl hs true, by simpa using hh p hp hpd V hV hl hs false⟩⟩

theorem splitPrimes_of_almostAll {P : ∀ p, Place2 p → Prop} (h : HasBoundedProjectiveCoords P) : FunctionalTranscendence P := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨⊥, inferInstance, N, hN, fun p hp hpd V hV hl _ => h p hp hpd V hV hl⟩

theorem almostAll_to_bundled_primes {Q : ℕ → ValuationSubring ℂ → Prop} (h : ForAlmostAllPrimes Q) : HasBoundedProjectiveCoords fun p v => Q p v.V := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV _ => h p hp hpd V hV⟩

theorem coord_valuation_lt_one_of_combination {n : ℕ} (V : ValuationSubring ℂ) (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ)
    (hc : ∀ i, c i ∈ V) (a : Fin n → ℂ) (hg : ∀ i, V.valuation (∑ e, a e * g i e) < 1) (b : Fin n)
    (hsum : ∑ i, c i • g i = Pi.single b 1) : V.valuation (a b) < 1 := by
  have hCoordExpand : a b = ∑ i, c i * ∑ e, a e * g i e := by
    calc a b = ∑ e, a e * (∑ i, c i • g i) e := by rw [hsum]; simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ e, a e * g i e := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hCoordExpand]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))) (hg i)

theorem exists_algebraic_combination_single {n : ℕ} (W : Set (Fin n → ℂ)) (halg : ∀ ξ ∈ W, ∀ b, ξ b ∈ AlgNumbers)
    (hSpanTop5 : Submodule.span ℂ W = ⊤) (b : Fin n) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ),
    (∀ i, c i ∈ AlgNumbers) ∧ (∀ i, g i ∈ W) ∧ ∑ i, c i • g i = Pi.single b 1 := by
  let ι : AlgNumbers →+* ℂ := algebraMap AlgNumbers ℂ
  let up : (Fin n → AlgNumbers) → (Fin n → ℂ) := fun η e => ι (η e)
  let W' : Set (Fin n → AlgNumbers) := {η | up η ∈ W}
  have hmem : (Pi.single b 1 : Fin n → AlgNumbers) ∈ Submodule.span AlgNumbers W' := by
    by_contra hx
    obtain ⟨f, hf, hfMapBot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ e, v e * ι (f (Pi.single e 1))
        map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r v; simp [Finset.mul_sum, mul_assoc] }
    have hF : ∀ η : Fin n → AlgNumbers, F (up η) = ι (f η) := by
      intro η
      have hf' : f η = ∑ e, η e * f (Pi.single e 1) := by
        rw [LinearMap.pi_apply_eq_sum_univ f η]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul]
        congr 2
        ext j; simp [Pi.single_apply, eq_comm]
      show ∑ e, ι (η e) * ι (f (Pi.single e 1)) = ι (f η)
      rw [hf', map_sum]
      simp [map_mul]
    have hW : ∀ ξ ∈ W, F ξ = 0 := by
      intro ξ hξ
      let η : Fin n → AlgNumbers := fun e => ⟨ξ e, halg ξ hξ e⟩
      have hη : up η = ξ := rfl
      have hEtaMem : η ∈ W' := by simpa [W', hη] using hξ
      have : f η = 0 := by
        have : f η ∈ (Submodule.span AlgNumbers W').map f := Submodule.mem_map_of_mem (Submodule.subset_span hEtaMem)
        rw [hfMapBot] at this; simpa using this
      rw [← hη, hF, this, map_zero]
    have hSpanLeKer : Submodule.span ℂ W ≤ LinearMap.ker F := Submodule.span_le.2 fun ξ hξ => hW ξ hξ
    rw [hSpanTop5] at hSpanLeKer
    have h0 : F (up (Pi.single b 1)) = 0 := hSpanLeKer Submodule.mem_top
    rw [hF] at h0
    exact hf (by simpa [ι] using h0)
  obtain ⟨l, c, g, hs⟩ := Submodule.mem_span_set'.1 hmem
  refine ⟨l, fun i => ι (c i), fun i => up (g i), fun i => (c i).2, fun i => (g i).2, ?_⟩
  ext e
  have := congrArg (fun v : Fin n → AlgNumbers => ι (v e)) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, this]
  by_cases h : e = b <;> simp [Pi.single_apply, h]

theorem ev_smul_monomial {T : AuxiliaryBounds} (m : T.termModel) (s : ℂˣ) (x : T.X) (c : m.κ →₀ ℕ) :
    T.ev (s • x) (m.generatorMonomial c) = s.1 ^ c.degree * T.ev x (m.generatorMonomial c) := by
  have hz : ∀ i, T.ev (s • x) (m.z i) = s.1 * T.ev x (m.z i) := fun i => by
    simpa using m.hOneLeZ2 i s x
  simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow, hz, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem valuation_scalar_eq_one_of_reductions {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (x : T.X) (s : ℂˣ)
    (h1 : m.CoordinateFamily V x) (h2 : m.CoordinateFamily V (s • x)) : V.valuation s.1 = 1 := by
  have key : ∀ (y : T.X) (t : ℂˣ), m.CoordinateFamily V y → m.CoordinateFamily V (t • y) → V.valuation t.1 ≤ 1 := by
    intro y t hy ht2
    obtain ⟨c, hc, hcEq⟩ := hy.2
    have hint : T.ev (t • y) (m.generatorMonomial c) ∈ V := by
      simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow]
      exact prod_mem fun i _ => pow_mem (ht2.1 i) _
    have hDegPos5 : 0 < c.degree := by rw [m.mapSub.2 c hc]; exact m.mapSub.1
    rw [ev_smul_monomial] at hint
    have h := (V.valuation_le_one_iff _).2 hint
    rw [map_mul, map_pow, hcEq, mul_one] at h
    by_contra hlt
    exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hlt) hDegPos5.ne'))
  refine le_antisymm (key x s h1 h2) ?_
  have h3 : V.valuation (s⁻¹).1 ≤ 1 := key (s • x) s⁻¹ h2 (by rwa [inv_smul_smul])
  calc (1 : _) = V.valuation (s.1 * (s⁻¹).1) := by simp
    _ = V.valuation s.1 * V.valuation (s⁻¹).1 := map_mul _ _ _
    _ ≤ V.valuation s.1 * 1 := by gcongr
    _ = V.valuation s.1 := mul_one _

theorem vanishesToOrder_smul {T : AuxiliaryBounds} (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (f : T.R) (h : VanishesAtPoint V Δ x f) : VanishesAtPoint V Δ (s • x) f := by
  intro η hη t ht
  have := h η hη (t * s) (by rw [Units.val_mul, map_mul, ht, hs, one_mul])
  rwa [T.stabilizer_proj_eq_of_cond_indep, smul_smul]

theorem lower_smul {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (h : Lower2 m V Δ x) : Lower2 m V Δ (s • x) := by
  intro a ha
  apply h a
  have := vanishesToOrder_smul V Δ (s • x) s⁻¹ (by simp [hs]) a.1 ha
  rwa [inv_smul_smul] at this

theorem homogeneous_mul4 {T : AuxiliaryBounds} {a b : ℕ} {f g : T.R} (hf : T.extendedDegree a f) (hg : T.extendedDegree b g) :
    T.extendedDegree (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem homogeneous_pow8 {T : AuxiliaryBounds} {a : ℕ} {f : T.R} (hf : T.extendedDegree a f) (k : ℕ) : T.extendedDegree (a * k) (f ^ k) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  show T.ev (s • x) (f ^ k) = s.1 ^ (a * k) * T.ev x (f ^ k)
  rw [map_pow, map_pow, h1, mul_pow, pow_mul]

theorem homogeneous_of_mul_eq {T : AuxiliaryBounds} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) {f g P : T.R} {j N : ℕ}
    (hg : T.extendedDegree j g) (hg0 : g ≠ 0) (hP : T.extendedDegree N P) (he : f * g = P) : T.extendedDegree (N - j) f := by
  obtain ⟨L, u, hu, hfu⟩ := T.inducedMap f
  have key : ∀ i ∈ Finset.range L, i + j ≠ N → u i = 0 := by
    intro i hi hNonzero
    have hz : u i * g = 0 := by
      apply hG
      intro x
      let Q : Polynomial ℂ := (∑ i' ∈ Finset.range L, Polynomial.monomial (i' + j) (T.ev x (u i' * g))) -
        Polynomial.monomial N (T.ev x P)
      have hEvalZero2 : ∀ s : ℂˣ, Q.eval s.1 = 0 := by
        intro s
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
        have hs : ∀ i', T.ev (s • x) (u i' * g) = s.1 ^ (i' + j) * T.ev x (u i' * g) := fun i' =>
          homogeneous_mul4 (hu i') hg s x
        have hsP : T.ev (s • x) P = s.1 ^ N * T.ev x P := hP s x
        have h := congrArg (T.ev (s • x)) he
        rw [hfu, Finset.sum_mul, map_sum, hsP] at h
        simp only [hs] at h
        rw [sub_eq_zero]
        simpa [mul_comm] using h
      have hQ : Q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) ?_ (Set.finite_singleton 0).infinite_compl
        intro z hz
        exact hEvalZero2 (Units.mk0 z hz)
      have hc := congrArg (fun q => Polynomial.coeff q (i + j)) hQ
      simpa [Q, Polynomial.coeff_monomial, Polynomial.finset_sum_coeff, hNonzero.symm, hi] using hc
    exact (mul_eq_zero.1 hz).resolve_right hg0
  intro s x
  show T.ev (s • x) f = s.1 ^ (N - j) * T.ev x f
  by_cases hRange20 : j ≤ N ∧ N - j < L
  · have hf' : f = u (N - j) := by
      rw [hfu, Finset.sum_eq_single (N - j)]
      · intro i hi hNonzero; exact key i hi (by omega)
      · intro h; exact absurd (Finset.mem_range.2 hRange20.2) h
    rw [hf']; exact hu (N - j) s x
  · have hfZero : f = 0 := by
      rw [hfu]
      refine Finset.sum_eq_zero fun i hi => key i hi ?_
      intro h; apply hRange20; have := Finset.mem_range.1 hi; constructor <;> omega
    rw [hfZero]; simp

theorem homogeneous_jacobian {T : AuxiliaryBounds} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.termModel) (I : LayeredIndex m) :
    T.extendedDegree (T.k * (T.n + 1) + 1) (m.J I) := by
  have ht : ∀ b : Fin T.n, ∃ t : T.F, T.φ t = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b =>
    (T.mem_const_range_iff _).2 ⟨1, _, _, m.hOneLeZ2 _, m.hOneLeZ2 _, rfl⟩
  choose t ht using ht
  have hj := m.jac I t ht
  obtain ⟨j, f', g', hf', hg', he⟩ :=
    (T.mem_const_range_iff (T.φ ((T.h : T.F) * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))).1 ⟨_, rfl⟩
  have hWitness : T.detPowerForm t = T.ι T.ν * (T.ι f' / T.ι g') := by rw [AuxiliaryBounds.detPowerForm, he]
  by_cases hg0 : g' = 0
  · have h0 : T.ι (m.J I) = 0 := by rw [hj, hWitness, hg0, map_zero, div_zero, mul_zero, mul_zero]
    have hJZero : m.J I = 0 := IsFractionRing.injective T.R T.Ω (by rw [h0, map_zero])
    rw [hJZero]; intro s x; show T.ev (s • x) 0 = _; simp
  · have hNonzero : T.ι g' ≠ 0 := fun h => hg0 (IsFractionRing.injective T.R T.Ω (by rw [h, map_zero]))
    have hP : m.J I * g' = m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f' := by
      apply IsFractionRing.injective T.R T.Ω
      rw [map_mul, hj, hWitness]
      simp only [map_mul, map_pow]
      have hc : T.ι f' / T.ι g' * T.ι g' = T.ι f' := div_mul_cancel₀ _ hNonzero
      linear_combination (T.ι (m.z (I 0)) ^ (T.k * (T.n + 1)) * T.ι T.ν) * hc
    have hDegPos5 : T.extendedDegree (1 * (T.k * (T.n + 1)) + 1 + j) (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f') :=
      homogeneous_mul4 (homogeneous_mul4 (homogeneous_pow8 (m.hOneLeZ2 _) _) T.hNeZeroUnit.2) hf'
    have := homogeneous_of_mul_eq hG hg' hg0 hDegPos5 hP
    have hIndexEq : 1 * (T.k * (T.n + 1)) + 1 + j - j = T.k * (T.n + 1) + 1 := by omega
    rwa [hIndexEq] at this

theorem homogeneous_logHeight {T : AuxiliaryBounds} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.termModel)
    (c : m.κ →₀ ℕ) (I : LayeredIndex m) : T.extendedDegree (c.degree + (1 + (T.k * (T.n + 1) + 1))) (logHeight2 m c I) :=
  homogeneous_mul4 (fun s x => ev_smul_monomial m s x c) (homogeneous_mul4 (m.hOneLeZ2 _) (homogeneous_jacobian hG m I))

theorem ev_ne_zero_of_smul_ne_zero {T : AuxiliaryBounds} {d : ℕ} {h : T.R} (hd : T.extendedDegree d h) (s : ℂˣ) (y : T.X)
    (hNonzero : T.ev (s • y) h ≠ 0) : T.ev y h ≠ 0 := fun h0 => hNonzero (by
  have e : T.ev (s • y) h = s.1 ^ d * T.ev y h := hd s y
  rw [e, h0, mul_zero])

theorem almostAllPrimes_mono {P Q : ℕ → ValuationSubring ℂ → Prop} (h : ForAlmostAllPrimes P) (hPQ : ∀ p V, P p V → Q p V) :
    ForAlmostAllPrimes Q := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV => hPQ p V (h p hp hpd V hV)⟩

theorem splitPrimes_mono {P Q : ∀ p, Place2 p → Prop} (h : FunctionalTranscendence P) (hPQ : ∀ p v, P p v → Q p v) : FunctionalTranscendence Q := by
  obtain ⟨K, hK, N, hN, h⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs => hPQ p ⟨V, hl⟩ (h p hp hpd V hV hl hs)⟩

abbrev AdaptedSubspace {D : Datum2} (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) := {U : RationalSubspace D.n // isAdaptedTripleBlock c 𝔱 U}

theorem prime_power_orbit_assembly : PrimePowerOrbitAssembly := by
  intro hUniformInput hGoodReduction hInputBound2 hBaseInput hLocalTransfer2 hClosed hSizeAux hLowerEstimates hGrowthEstimate3 hKInput hGrowthTransfer
  intro S hS D c 𝔱 M T o m hm hM h3 hIs
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (hGoodReduction T).1
  obtain ⟨hcSpec4, hcAux, -⟩ := hSizeAux D c 𝔱 hm
  have hB := hClosed D (S.C D) M T o m hM h3 hIs
  obtain ⟨x₀, hx0Mem, hxSpec5⟩ := hB.1 c hcSpec4
  have hcMemX : c ∈ D.X := hcSpec4.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c :=
    (o.im.2 _ _).1 ((o.sc c hcMemX).1.trans hx0Mem.symm)
  haveI : Finite (AdaptedSubspace c 𝔱) := hcAux.to_subtype
  haveI : Fintype (AdaptedSubspace c 𝔱) := Fintype.ofFinite _
  obtain ⟨K, hK, N, hN, hL'⟩ := hGrowthTransfer S hS D c 𝔱 M T o m hm hM h3 hIs
  refine ⟨K, hK, N, hN, fun r hr hrN hrCond hVr hl hFlag3 => ?_⟩
  have hLr := hL' r hr hrN hrCond hVr hl hFlag3
  choose W hFinite4 hGeneratorsAlg hCover33 hGraphInput using
    fun (q : AdaptedSubspace c 𝔱 × LayeredIndex m) => hLr q.1.1 q.1.2 x₀ hx0Mem hxSpec5 q.2
  have hAI : ∀ q : LayeredIndex m × Fin (T.n + 1), ForAlmostAllPrimes fun _ V =>
      Submodule.span ℂ (⋃ u : AdaptedSubspace c 𝔱, W (u, q.1)) = ⊤ →
      ∃ (l : ℕ) (a : Fin l → ℂ) (g : Fin l → Fin (T.n + 1) → ℂ), (∀ i, a i ∈ V) ∧
        (∀ i, g i ∈ ⋃ u : AdaptedSubspace c 𝔱, W (u, q.1)) ∧ ∑ i, a i • g i = Pi.single q.2 1 := by
    intro q
    by_cases hSpanTop5 : Submodule.span ℂ (⋃ u : AdaptedSubspace c 𝔱, W (u, q.1)) = ⊤
    · obtain ⟨l, a, g, ha, hg, hs⟩ := exists_algebraic_combination_single _ (fun ξ hξ => by
          obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hξ
          exact hGeneratorsAlg _ ξ hu) hSpanTop5 q.2
      have := almostAllPrimes_forall_fintype (P := fun i _ V => a i ∈ V) fun i => algebraic_mem_valuationSubring_ae (a i) (ha i)
      exact almostAllPrimes_mono this fun p V hV _ => ⟨l, a, g, hV, hg, hs⟩
    · exact ⟨1, one_pos, fun p _ _ V _ h => absurd h hSpanTop5⟩
  have A1 := splitPrimes_forall_fintype hGraphInput
  have A2 := splitPrimes_of_almostAll hB.2
  have hKInputApplied := splitPrimes_of_almostAll (hKInput D (S.C D) M T o m hM h3 hIs)
  obtain ⟨N₄, hN4Spec, hN4Bound⟩ := hS D D
  have hTranslateClosed : FunctionalTranscendence fun p v => ∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v (S.C D) y → inSomeLocalChart v (S.C D) (translateWitt α y) :=
    splitPrimes_of_almostAll ⟨N₄, hN4Spec, fun p hp hpd V hV h => (hN4Bound p hp hpd ⟨V, h⟩).2.1⟩
  have hInputApplied := splitPrimes_of_almostAll (almostAll_to_bundled_primes ((hUniformInput T m m).2 x₀ hxSpec5))
  have JacobianTransfer := splitPrimes_of_almostAll (almostAll_to_bundled_primes (almostAllPrimes_forall_fintype hAI))
  have hCardPos : 0 < Nat.card (GL (Fin D.n) (ZMod r)) := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact Nat.card_pos
  have CanonicalFormConstruction : FunctionalTranscendence fun p (_ : Place2 p) => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)) :=
    splitPrimes_of_almostAll (almostAll_to_bundled_primes (Q := fun p _ => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)))
      ⟨r * Nat.card (GL (Fin D.n) (ZMod r)), Nat.mul_pos hr.pos hCardPos, fun p hp hpd V hV =>
        ⟨fun h => hpd (by rw [h]; exact dvd_mul_right _ _), hpd⟩⟩)
  unfold PrimePowerOrbitLocalSpec
  refine splitPrimes_mono (splitPrimes_and A1 (splitPrimes_and A2 (splitPrimes_and hKInputApplied (splitPrimes_and hTranslateClosed
    (splitPrimes_and hInputApplied (splitPrimes_and JacobianTransfer CanonicalFormConstruction)))))) ?_
  rintro p v ⟨h1, h2, hThird, h4, h5, hExtra, hpr, hcard⟩ Δ x hΔ hxc hAux
  have h2Left := h2.1
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (hx0Mem.trans hxc.symm)
  have hValOne : v.V.valuation s.1 = 1 := valuation_scalar_eq_one_of_reductions m v.V x₀ s h5 (hs ▸ hAux)
  rw [hs]
  refine lower_smul m v.V Δ x₀ s hValOne ?_
  obtain ⟨I, τ, hTauSpec⟩ := (hBaseInput T m v.V p h2Left x₀).1 h5
  have hDeltaProp : PrimeFieldClosure2 m v.V Δ := by
    intro η hη
    obtain ⟨⟨j, hj⟩, -⟩ := (hΔ η).1 hη
    have hcop : Nat.Coprime (r ^ j) p :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes hr h2Left.1).2 (Ne.symm hpr))
    have hPowMem : r ^ j ∈ coprimeLevelSet D.n p := ⟨pow_pos hr.pos j, fun l hl hlCond => by
      have := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow hlCond)
      subst this; exact hcard⟩
    exact hThird h4 (r ^ j) hcop (Or.inl hPowMem) η hj η (Subgroup.mem_zpowers η)
  apply hLocalTransfer2 T m v.V p h2Left Δ x₀ I τ hDeltaProp hTauSpec
  intro j f hfB hDeg hfI hEtaCond b
  obtain ⟨c', hc', hcSpec3⟩ := hTauSpec.2.1
  have hEvNe : T.ev x₀ (logHeight2 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hcSpec3; exact zero_ne_one hcSpec3
  have hNonzero : T.ev (o.sec c) (logHeight2 m c' I) ≠ 0 :=
    ev_ne_zero_of_smul_ne_zero (homogeneous_logHeight hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact hEvNe)
  have hSpanTop5 := hGrowthEstimate3 D (S.C D) M T o m hM h3 hIs c 𝔱 hm c' hc' I hNonzero
  have hSpanTop : Submodule.span ℂ (⋃ u : AdaptedSubspace c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← hSpanTop5, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : AdaptedSubspace c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (hCover33 (⟨U, hU⟩, I) hξ)
  obtain ⟨l, a, g, ha, hg, hsum⟩ := hExtra (I, b) hSpanTop
  refine coord_valuation_lt_one_of_combination v.V l a g ha (fun e => coeff (.single e 1) (τ f)) ?_ b hsum
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨hDelta, Δ', -, hDeltaAux⟩ := (hLowerEstimates D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have hVanish : VanishesAtPoint v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have hEtaMem2 : η ∈ Δ := (hΔ η).2 ((hDeltaAux η).1 hη).1
    have := hEtaCond η hEtaMem2 t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨gFun, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j hDeltaAux f hfB f hfB hDeg hDeg
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) hVanish
  have hGEq : gFun = f := by simpa using hg0
  subst hGEq
  exact hW τ hTauSpec (g i) hu

end PureShimura2.Lattice3
