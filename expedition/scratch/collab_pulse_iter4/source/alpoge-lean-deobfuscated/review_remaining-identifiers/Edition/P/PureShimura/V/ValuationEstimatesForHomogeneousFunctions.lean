/- Reading edition
Proves valuation facts for complex valuation rings, including integers prime to p being
units, Frobenius-fixed residues lying near integers, and automorphisms fixing number
fields with integral residues.
-/

import P.PureShimura.A.AutomorphicFunctionFrameworkInterfaces
import P.PureShimura.A.AdicFamilyCoverAxioms
import P.PureShimura.E.EtaleCoordinateFrameworkStatements
import P.PureShimura.V.ValuationIntegralityCriterion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ThetaModelValuation
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}

theorem eval_smul_homogeneous6 {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous j) (c : ℂ) (x : ι → ℂ) : eval (fun i => c * x i) P = c ^ j * eval x P := by
  simp only [eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d k => by rw [← h.degree_eq_sum_deg_support k]; ring
theorem aeval_apply3 {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def IsLocallyRational2 (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem exists_pow_eval_lower_bound [Finite ι] (o : A ∈ T.Op) (le : A ≤ m.Γ) {y : ι → T.R} (fx : ∀ i, y i ∈ T.fixedPoints A) {k₀ : m.κ} (h : IsLocallyRational2 y (m.z k₀) F) {c}
    (k : c ∈ m.χ) : ∃ (n l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.fixedPoints A) ∧
      ∀ x, T.ev x ((m.generatorMonomial c * m.z k₀) ^ n) * F x = ∑ i, a i * T.ev x (f i) := by
  let Y : ι ⊕ m.κ → T.R := Sum.elim y m.z
  have hYMem : ∀ i, Y i ∈ IsTrivialOn A := by rintro (i | i); exacts [fx i, fun g a => m.z_mem_invariants i g (le a)]
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  let 𝔞 : Ideal (MvPolynomial (ι ⊕ m.κ) ℂ) := ⟨⟨⟨{Q | ∃ P, ε Q * F = ε P}, fun ⟨a, u⟩ ⟨b, v⟩ => ⟨a + b, by
    rw [map_add, add_mul, u, v, map_add]⟩⟩, 0, by simp⟩, fun P Q ⟨a, u⟩ => ⟨P * a, by rw [smul_eq_mul, map_mul, mul_assoc, u, map_mul]⟩⟩
  obtain ⟨n, P, e⟩ : (c.prod fun i j => X (.inr i) ^ j) * X (.inr k₀) ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨x, e⟩ := m.exists_point4 (aeval Y) (aeval ξ) o (fun s => (Algebra.adjoin_le (S := IsTrivialOn A) (Set.range_subset_iff.2 hYMem))
      ((Algebra.adjoin_range_eq_range_aeval AlgNumbers _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ ⟨0, by
        rw [show ε (map (algebraMap AlgNumbers ℂ) s) = 0 from _root_.funext fun x => by
          rw [aeval_apply3, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul, map_zero]⟩))
      (fun i => X (.inr i)) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X (.inr k₀) * rename .inl Q) ⟨X (.inr k₀) * rename .inl P, ?_⟩))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, aeval_apply3, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x (m.z k₀) = 0
      · simp [Y, q]
      · exact (mul_assoc _ _ _).trans (congrArg _ ((mul_comm _ _).trans (b x q)))
  refine ⟨n, _, fun i => P.coeff (P.support.equivFin.symm i), fun i => ∏ l ∈ (P.support.equivFin.symm i).1.support,
    Y l ^ (P.support.equivFin.symm i).1 l, fun i => prod_mem (S := IsTrivialOn A) fun l _ => pow_mem (hYMem l) _, fun x => ?_⟩
  rw [P.support.equivFin.symm.sum_comp fun d => P.coeff d * T.ev x (∏ l ∈ d.1.support, Y l ^ d.1 l),
    Finset.sum_coe_sort _ fun d => P.coeff d * T.ev x (∏ l ∈ d.support, Y l ^ d l)]
  have := (congrFun e x).trans ((aeval_apply3 _ P x).trans ((aeval_def _ _).trans (eval₂_eq _ _ _)))
  simpa [ε, Y, termModel.generatorMonomial, Finsupp.prod] using this
theorem eq_sum_coeff [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : harm j F) (e : ∀ x, F x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    F x = ∑ i, a i * T.ev x ((T.indicatorWeight (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (F x)) (∑ i, .C (a i) * (T.indicatorWeight (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← torusCoaction_eval, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def placeDividesInt (S : Subring T.R) (Z : T.R) : Submonoid T.R where
  carrier := {q | ∃ n : ℕ, ∃ r ∈ S, Z ^ n = q * r}
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  mul_mem' := fun ⟨n, r, a, u⟩ ⟨n', r', b, v⟩ => ⟨n + n', _, mul_mem a b, by rw [pow_add, u, v]; ring⟩
theorem change_support_weight_bound [Finite ι] (invariant_integrality_holds : FrobeniusNorm.invariantIntegralityAtPrimes) (hRelation3 : ModPFrobenius.TaggedIndex m V p) (o : A ∈ T.Op) (le : A ≤ m.Γ) (intervalProjection2 : m.EtaleIdentityChart V A) {y : ι → T.R}
    (fx : ∀ i, y i ∈ T.fixedPoints A) {k₀ : m.κ} (h : IsLocallyRational2 y (m.z k₀) F) (hm : harm 0 F) (pt : ∃ x, m.CoordinateFamily V x ∧ V.valuation (T.ev x (m.z k₀)) = 1)
    (rowSchedule : ∀ x, m.CoordinateFamily V x → V.valuation (T.ev x (m.z k₀)) = 1 → F x ∈ V) {c} (k : c ∈ m.χ) {Z : T.R} (hRule3 : T.extendedDegree j Z)
    (d₀ : m.z k₀ ∈ placeDividesInt (m.A V ⊤) Z) (d₁ : m.generatorMonomial c ∈ placeDividesInt (m.A V ⊤) Z) : ∃ (n r : ℕ) (a : Fin r → V) (b : Fin r → T.R),
      (∀ i, b i ∈ m.B V A ∧ T.extendedDegree (j * n) (b i)) ∧ ∀ x, T.ev x Z ^ n * F x = ∑ i, (a i).1 * T.ev x (b i) := by
  obtain ⟨n, r, c', f, fx, e⟩ := exists_pow_eval_lower_bound o le fx h k
  obtain ⟨N, r, c', f, e'⟩ := invariant_integrality_holds T m V p hRelation3 A o le intervalProjection2 _ (m.z_mem2 V k₀) pt r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.ev_mem_of_coords_mem i.1 _ (pow_mem (mul_mem (m.monomial_mem2 V (K := ⊤) c) (m.z_mem2 V k₀)) n)) (rowSchedule x i z)) c k
  obtain ⟨n', s, q, u⟩ := mul_mem (pow_mem d₁ N) (pow_mem (mul_mem d₁ d₀) n)
  exact ⟨n', r, c', fun i => (T.indicatorWeight (s * f i)).coeff (j * n'), fun i => ⟨coeff_torusConjugate_mem_B (mul_mem (m.A_top_le_B le q) (f i).2) _, coeff_torusCoaction_homogeneous _ _⟩,
    eq_sum_coeff (F := fun x => T.ev x Z ^ n' * F x) (fun t x => by simp only [hRule3 t x, hm t x]; ring) fun x => by
      simp only [map_mul, mul_left_comm _ (T.ev x s)]
      rw [← Finset.mul_sum, ← e', ← e, ← map_pow, u, map_mul, map_mul, map_pow]; ring⟩

theorem valuation_natCast_eq_one_of_not_dvd5 (hp : p.Prime) (lt : V.valuation p < 1) {N : ℕ} (n : ¬ p ∣ N) : V.valuation N = 1 :=
  (valuation_eq_one_iff6 V (natCast_mem V N)).2 fun z => by
    obtain ⟨P, i, k⟩ := exists_prime_of_valuation (Int.castRingHom ℂ) V fun a => by simp
    obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 n)
    exact i.ne_top (P.eq_top_iff_one.2 (s ▸ add_mem (P.mul_mem_left _ ((k _).2 (by simpa))) (P.mul_mem_left _ ((k _).2 (by simpa)))))
theorem valuations_contain_algebraic_family [Finite ι] (a : ι → AlgNumbers) : ForAlmostAllPrimes fun _ V => ∀ i, (a i).1 ∈ V := by
  have : Algebra.IsAlgebraic ℤ AlgNumbers := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨d, d0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Set.finite_range a).toFinset
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p hp n V l i => ?_⟩
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((((h (a i) (by simp)).smul d.sign).map
    AlgNumbers.val.toRingHom.toIntAlgHom).tower_top (A := V))
  have := (V.valuation_le_one_iff _).2 w.2
  rwa [show (w : ℂ) = d.natAbs * (a i).1 from e.trans (by rw [smul_smul, Int.sign_mul_self_eq_natAbs]; simp), map_mul, valuation_natCast_eq_one_of_not_dvd5 hp l n, one_mul,
    V.valuation_le_one_iff] at this
def Upper (m : T.termModel) (V : ValuationSubring ℂ) : Prop := ∀ k, m.z k ≠ 0 → ∃ x, m.CoordinateFamily V x ∧ V.valuation (T.ev x (m.z k)) = 1
theorem upper_of_model (m : T.termModel) (x₀ : T.X) : ForAlmostAllPrimes fun _ V => Upper m V := by
  have : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨c, hc, n⟩ := ((m.periodPoints2 _).1 ⟨x₀, rfl⟩).1
  have : ∀ k, ∃ w : m.κ → AlgNumbers, m.z k ≠ 0 → (∀ i, i = k ∨ i ∈ c.support → w i ≠ 0) ∧ ∃ x, (fun i => (w i).1) = fun i => T.ev x (m.z i) :=
    fun k => by
      by_cases z : m.z k = 0
      · exact ⟨0, fun a => (a z).elim⟩
      have : X k * ∏ i ∈ c.support, X i ∉ (RingHom.ker (aeval (R := AlgNumbers) m.z)).radical := by
        rw [(RingHom.ker_isPrime _).radical, RingHom.mem_ker, map_mul, map_prod]
        exact mul_ne_zero (by simpa) (Finset.prod_ne_zero_iff.2 fun i a q => n i a (by rw [aeval_X] at q; rw [q, map_zero]))
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgNumbers), mem_vanishingIdeal_iff] at this
      push Not at this
      obtain ⟨w, a, b⟩ := this
      simp only [map_mul, map_prod, aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at b
      exact ⟨w, fun _ => ⟨fun i q => q.elim (· ▸ b.1) (b.2 i), (m.periodPoints2 _).2 ⟨⟨c, hc, fun i q => by simpa using b.2 i q⟩, fun P q =>
        (comp_aeval_apply w (Algebra.ofId AlgNumbers ℂ) P).symm.trans (by rw [a P q, map_zero])⟩⟩⟩
  choose w h using this
  obtain ⟨N, n0, a⟩ := valuations_contain_algebraic_family (Sum.elim w.uncurry fun i => (w.uncurry i)⁻¹)
  refine ⟨N, n0, fun p hp n V l k z => ?_⟩
  obtain ⟨b, x, e⟩ := h k z
  have u : ∀ i, i = k ∨ i ∈ c.support → V.valuation (T.ev x (m.z i)) = 1 := fun i q => congrFun e i ▸
    (valuation_eq_one_iff6 V (a p hp n V l (.inl (k, i)))).2 fun r => ((valuation_lt_one_iff5 V).1 r).elim (fun s => b i q (by simpa using s)) fun s =>
      s (by simpa using a p hp n V l (.inr (k, i)))
  exact ⟨x, ⟨fun i => congrFun e i ▸ a p hp n V l (.inl (k, i)), c, hc, by
    simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow]
    exact Finset.prod_eq_one fun i q => by rw [u i (.inr q), one_pow]⟩, u k (.inl rfl)⟩
theorem exists_pow_div_p_in_B (binaryEncode : ModPFrobenius.totalVGram) (hRelation3 : ModPFrobenius.TaggedIndex m V p) {f : T.R} (a : f ∈ m.B V A) (h : ∀ w, m.IsAdaptedValuation2 V w → w.valuation (T.ι f) < 1) :
    ∃ n : ℕ, ∃ g ∈ m.B V A, p * g = f ^ n ∧ ∀ j, T.extendedDegree j f → T.extendedDegree (j * n) g := by
  have k := (binaryEncode T m V p hRelation3).2.1
  obtain ⟨n, e⟩ := (k f).2.2 (m.mem_integral_iff.1 a).2
  have q : p * (algebraMap AlgNumbers T.R (p : AlgNumbers)⁻¹ * f ^ n) = f ^ n := by
    rw [← mul_assoc, ← map_natCast (algebraMap AlgNumbers T.R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hRelation3.1.ne_zero), map_one, one_mul]
  refine ⟨n, _, m.mem_integral_iff.2 ⟨mul_mem (s := IsTrivialOn A) ((IsTrivialOn A).algebraMap_mem _) (pow_mem (m.mem_integral_iff.1 a).1 n), (k _).2.1 fun w u => ?_⟩, q,
    fun j d => by simpa using degree_mul4 (homogeneous_algebraMap _) (extended_degree_pow d n)⟩
  have := e w u (h w u)
  rw [← map_pow, ← map_pow, ← q, map_mul, map_mul, map_natCast] at this
  exact (w.valuation_le_one_iff _).1 (le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm) (by simp [zero_lt_iff, hRelation3.1.ne_zero]))

theorem exists_int_close_of_frobenius_fixed (hp : p.Prime) (lt : V.valuation p < 1) {a : ℂ} (h : a ∈ V) (k : V.valuation (a ^ p - a) < 1) :
    ∃ z : ℤ, V.valuation (a - z) < 1 := by
  have := Fact.mk hp
  have r : ∀ b : V, V.valuation b < 1 ↔ IsLocalRing.residue V b = 0 := fun b => by
    rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  have : CharP (IsLocalRing.ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (r p).1 lt)
  obtain ⟨z, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := IsLocalRing.residue V ⟨a, h⟩)).2
    (by rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact (r _).1 k))
  exact ⟨z, (r (⟨a, h⟩ - z)).2 (by rw [map_sub, map_intCast, e, sub_self])⟩
theorem automorphism_fixes_field_of_residues {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {σ : ℂ ≃+* ℂ} (p0 : p ≠ 0) (c : fiberTranslationCentralizer p V)
    (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V) (i : Support2 V σ) : ∀ a ∈ K, σ a = a := by
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ V → ∃ w ∈ V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a u v => ⟨_, (V.valuation_le_one_iff _).1 (i a v
        ((Algebra.IsAlgebraic.isAlgebraic (⟨a, u⟩ : K)).algHom K.val)).le, by simp⟩
    | succ n r =>
      intro a u v
      obtain ⟨z, e⟩ := h a u v
      obtain ⟨w, b, q⟩ := r _ (div_mem (sub_mem u (intCast_mem K z)) (natCast_mem K p)) e
      refine ⟨w, b, ?_⟩
      rw [pow_succ', mul_assoc, ← q, map_div₀, map_sub, map_natCast, map_intCast]; field_simp; ring
  have k : ∀ a ∈ K, a ∈ V → σ a = a := fun a u v => by
    obtain ⟨w, b, q⟩ := k 0 a u v
    have : (⟨w, b⟩ : V) = 0 := c.toIsHausdorff.haus _ fun n => by
      obtain ⟨w', b', q'⟩ := k n a u v
      rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
      exact ⟨⟨w', b'⟩, Subtype.ext (by simpa using q.symm.trans q')⟩
    simpa [show w = 0 from congrArg Subtype.val this, sub_eq_zero] using q
  exact fun a u => (V.mem_or_inv_mem a).elim (k a u) fun v => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem u) v))
theorem upper_companion {v : normProduct.Place2 p} (h : normProduct.isRulePieceValuation v) (b : ℂ) : ∃ c : AlgNumbers, v.V.valuation (b - c) < 1 := by
  obtain ⟨u, ⟨_, J, hJSpec⟩, e⟩ := h
  obtain ⟨y, c⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (J b) one_pos
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y
  obtain ⟨P, hP⟩ : ∃ P, P = minpoly ℚ_[p] y := ⟨_, rfl⟩
  obtain ⟨a, q⟩ := (DenseRange.piMap fun _ : Fin P.natDegree => Padic.denseRange_ratCast p).exists_mem_open
    (isOpen_lt (f := fun a => ‖y ^ P.natDegree + ∑ l, a l • y ^ l.1‖) (by fun_prop) (continuous_const (y := (1 : ℝ))))
    ⟨fun l => P.coeff l, by
      have := minpoly.aeval ℚ_[p] y
      rw [← hP, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (hP ▸ minpoly.monic i : P.Monic).coeff_natDegree, one_smul,
        add_comm, Finset.sum_range] at this
      simp [this]⟩
  let Q : Polynomial ℚ := .X ^ P.natDegree + ∑ l, .C (a l) * .X ^ l.1
  have hQMonic : Q.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have : ‖((Q.aroots (PadicAlgCl p)).map (y - ·)).prod‖ < 1 := by
    rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hQMonic.map _), Polynomial.eval_map_algebraMap]
    simpa [Q, Algebra.smul_def] using q
  obtain ⟨r, hr, k⟩ : ∃ r ∈ Q.aroots (PadicAlgCl p), ‖y - r‖ < 1 := by_contra fun n => this.not_ge (Multiset.prod_induction (1 ≤ ‖·‖) _
    (fun a b s t => by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le s t) norm_one.ge fun a s => by
      obtain ⟨r, s', rfl⟩ := Multiset.mem_map.1 s
      exact le_of_not_gt fun t => n ⟨r, s', t⟩)
  let g : PadicAlgCl p →+* ℂ := J.symm.toRingHom.comp (algebraMap _ ℂ_[p])
  refine ⟨⟨g r, mem_algebraicClosure_iff.2 (IsAlgebraic.algHom g.toRatAlgHom ⟨Q, hQMonic.ne_zero, (Polynomial.mem_aroots.1 hr).2⟩)⟩,
    (valuation_lt_one_iff5 _).2 ((eq_or_ne _ _).imp_right fun n z => ?_)⟩
  have : ‖J (b - g r)‖ < 1 := by
    rw [map_sub, show J (g r) = r from J.apply_symm_apply _, ← sub_add_sub_cancel _ (y : ℂ_[p])]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (dist_eq_norm (J b) _ ▸ c) (by
      rwa [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub] at k))
  rw [e, hJSpec, map_inv₀, norm_inv] at z
  exact z.not_gt ((one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero J).2 n))).2 this)

end PureShimura2.extendLie.ThetaModelValuation
