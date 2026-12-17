/- Reading edition
Studies invariant subrings integral over the base, shows primes come from valuations, and
proves étaleness of the extension when nontrivial group elements act nontrivially modulo
every relevant valuation.
-/

import P.PureShimura.V.ValuationIntegralityCriterion
import P.PureShimura.V.ValuationNearOneAndInertia

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MatrixGroup.AuxiliaryBounds.termModel
open PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.termModel} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem mem_B_top_of_invariant (a : f ∈ T.fixedPoints A) : f ∈ m.B ⊤ A := m.mem_integral_iff.2 ⟨a, m.isIntegral_over_A_top f⟩
theorem CoordinateFamily.smul (h : m.CoordinateFamily V x) (a : g ∈ m.Γ) : m.CoordinateFamily V (g • x) := by
  have : ∀ f ∈ T.fixedPoints m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.ev_smul_action g f x, k g a]
  simpa only [CoordinateFamily, this _ (m.z_mem_invariants _), this _ (m.mem_invariants_of_mem_A (m.monomial_mem2 V (K := ⊤) _))] using h
theorem ev_mem (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem h) (m.mem_integral_iff.1 a).2
theorem exists_coordinate_polynomial (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.toFamily2 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := exists_prime_of_valuation ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.ev_mem_of_coords_mem h _ b.2
  exact (e a).1 ((show m.toFamily2 V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem isAlgebraic_ev (h : m.CoordinatesIn AlgNumbers x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.isIntegral_over_A_top f).map_of_comp_eq (T := AlgNumbers) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgNumbers fun a => m.aLeM
    (S := AlgNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ AlgNumbers by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem logT.linear_combination_not_torsion (l : m.logT A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.fixedPoints A, T.ρ g b - b ∈ Q) : m.generatorMonomial c ∈ Q := by
  have := m.radius2 l.op ((fun b => T.ρ g b - b) '' T.fixedPoints A) (Set.image_subset_iff.2 fun b r => (IsTrivialOn A).sub_mem
    (m.mem_integral_iff.1 (l.diagonal_equalizer_stable ⊤ a (mem_B_top_of_invariant r))).1 r) (IsTrivialOn A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.mem_of_ev_invariant l.op l.le (inv_mem a)
      fun b r => (ev_rho g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def curve_valuation_ratio_cases (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.A_top_le_B le)).toAlgebra
theorem inclusion_val {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem algebraMap_eq2 (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := curve_valuation_ratio_cases V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.A_top_le_B le a.2⟩ := inclusion_val _ a
theorem mem_under_iff (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := curve_valuation_ratio_cases V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.A_top_le_B le a.2⟩ ∈ q := Ideal.mem_comap
theorem logT.is_galois_of_algebraic_alg_closed (l : m.logT A) (i : ∀ f ∈ T.fixedPoints m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := curve_valuation_ratio_cases V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.diagonal_equalizer_stable V g.2 b.2⟩ := by
  letI := curve_valuation_ratio_cases V l.le
  obtain ⟨G, _, _, _, q, unitaryLieAlgebra, k, cd, scaleChain⟩ := l.embedInterval V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((scaleChain ⟨g, a⟩ b).symm.trans (k _))) (m.mem_integral_iff.1 b.2).2⟩, rfl⟩⟩,
    ⟨unitaryLieAlgebra.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, unitaryLieAlgebra, k, cd, scaleChain⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [algebraMap_eq2]; exact (scaleChain g _).trans (Subtype.ext (m.mem_invariants_of_mem_A a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem logT.localization_properties (l : m.logT A) (i : ∀ f ∈ T.fixedPoints m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.diagonal_equalizer_stable V r b.2⟩ - b ∈ q) → ⟨_, m.A_top_le_B l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.A_top_le_B l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.A_top_le_B l.le)) a).Finite := by
  letI := curve_valuation_ratio_cases V l.le
  obtain ⟨G, _, _, _, _, _, _, q, unitaryLieAlgebra, o, -, scaleChain⟩ := l.is_galois_of_algebraic_alg_closed i
  exact awayMap_etale_finite (G := G) a (unitaryLieAlgebra.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => scaleChain g b ▸ e b)
theorem exists_valuation_of_prime3 (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := exists_valuationSubring_of_prime (f := T.ι.comp (m.B V A).subtype) (iota_injective.comp Subtype.val_injective) q
theorem logT.etale_chart_of_tame_assumption (l : m.logT A) : m.EtaleIdentityChart ⊤ A := ⟨m.A_top_le_B l.le, fun c k a e => l.localization_properties (fun _ r _ => m.mem_top_of_mem r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := exists_valuation_of_prime3 q
  obtain ⟨Q, _, j⟩ := exists_prime_of_valuation T.ι w fun f => m.mem_of_isIntegral T.ι w (fun a b => (u ⟨a, m.A_top_le_B l.le b⟩).1) (m.isIntegral_over_A_top f)
  exact (u _).2.1 ((j _).1 (e ▸ l.linear_combination_not_torsion r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, mem_B_top_of_invariant t⟩))))⟩

namespace Good
variable (h : m.Good V K π s p) (hp : p.Prime)
include h
theorem natCast_p_mem_maxIdeal : (p : m.A V ⊤) ∈ m.toFamily2 V ⊤ := mem_ideal_of_const_valuation_lt_one (c := p) (by simpa using h.exists_poly_derivation_extends.1) _ (by simp)
theorem valuation_lt_one_of_mem_proper (c : AlgNumbers) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap AlgNumbers T.R c, m.algebraMap_mem5 r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.algebraMap_mem5 (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem exists_translate_close_in_subgroup (l : m.logT A) (c : m.sameValueAt V m.Γ x x') : ∃ g ∈ m.Γ, m.sameValueAt V A (g • x) x' := by
  let e (x : T.X) (a : m.CoordinateFamily V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => ev_mem a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.mem_integral_iff.2 ⟨r, (m.mem_integral_iff.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => ev_rho g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem exists_p_pow_mul_mem_B (a : f ∈ T.fixedPoints A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.mem_integral_iff.2 ⟨(IsTrivialOn A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem le_of_p_mem_prime (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.toFamily2 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : AlgNumbers) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := norm_le_of_scaled_bound2 hp V h.exists_poly_derivation_extends.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.algebraMap_mem5 (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap AlgNumbers T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem linear_combination_not_torsion (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.EtaleIdentityChart V A) (a : g ∈ m.Γ) (c : m.sameValueAt V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.ev_smul_action g f x, m.mem_invariants_of_mem_A k g a]
  let φ (x : T.X) (a : m.CoordinateFamily V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => ev_mem a.1 b.2
  let t := Subring.inclusion l ⟨_, m.monomial_mem2 V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have hPhiIsUnit : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.monomial_mem2 V d))).trans u)
  have := etale_hom_eq_of_congruent (etale_comp_of_awayMap (e d k ⟨_, m.monomial_mem2 V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t hPhiIsUnit) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [inclusion_val]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.mem_of_ev_invariant (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.exists_p_pow_mul_mem_B hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem etaleChart_of_inertia_trivial (l : m.logT A) (u : ∀ g ∈ m.Γ, ∀ w, m.IsAdaptedValuation2 V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.EtaleIdentityChart V A := by
  letI := curve_valuation_ratio_cases V l.le
  haveI := h.paired_common_condition_proof
  obtain ⟨G, _, _, _, _, _, _, κ, unitaryLieAlgebra, hKappaSpec, -, scaleChain⟩ := l.is_galois_of_algebraic_alg_closed fun _ => h.inv2
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.toFamily2 V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := exists_valuation_of_prime3 r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.A_top_le_B l.le a.2⟩).1, (k ⟨_, m.A_top_le_B l.le a.2⟩).2.trans (by rw [← e, mem_under_iff])⟩) fun b t =>
      (k _).2.2 (scaleChain g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.toFamily2 V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := unitaryLieAlgebra g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.toFamily2 V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.paired_common_condition_proof.ne_top)).1 ((hKappaSpec g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have hProdNotMem : ∏ g, t g ∉ m.toFamily2 V ⊤ := fun z => let ⟨g, _, z⟩ := h.paired_common_condition_proof.prod_mem_iff.1 z; t1 g z
  refine ⟨m.A_top_le_B l.le, fun c k a e => l.localization_properties (fun _ => h.inv2) a fun g r n q hq i => by_contra fun z => ?_⟩
  have hPrimeCondition : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.diagonal_equalizer_stable V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := exists_valuation_of_prime3 q
    have p1 : w.valuation (T.ι p) = 1 := (valuation_eq_one_iff6 w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := exists_prime_of_valuation T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.mem_of_isIntegral T.ι w (fun a b => (v ⟨a, m.A_top_le_B l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (mem_under_iff l.le).2 <| (v ⟨_, m.A_top_le_B l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.linear_combination_not_torsion r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.exists_p_pow_mul_mem_B hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.le_of_p_mem_prime hp (q.under (m.A V ⊤)) ((hPrimeCondition g r n q hq i).resolve_right (mt (mem_under_iff l.le).1 z))
  obtain ⟨N, b, hGenEq⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.z_mem2 V (I 0)) (m.A_le_A_top (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((mem_under_iff l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.A_le_A_top (b I).2⟩ * J I from Subtype.ext (by simp [J, e, hGenEq])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, hYSpec, y2, hYAux⟩ := exists_prime_inertia_lift (B := m.B V A) (Subring.inclusion (m.constantLift_le_coordRing V)) (fun b => ⟨_, m.z_mem2 V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.toFamily2 V ⊤) q (h.intervalProjection2 ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.localization_properties (fun _ => h.inv2) _ fun g r n q hq i => (mem_under_iff l.le).1 <| (hPrimeCondition g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.localization_properties (fun _ => h.inv2) _ fun g r n q _ i => (mem_under_iff l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [scaleChain]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (hKappaSpec _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => hProdNotMem (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : AlgNumbers)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap AlgNumbers T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.mem_integral_iff.2 ⟨(IsTrivialOn A).smul_mem (m.mem_integral_iff.1 b.2).1 _, h.binaryEncode fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : AlgNumbers)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [algebraMap_eq2, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.mem_integral_iff.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.eq_one_of_unit hProdNotMem, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (mem_ideal_of_const_valuation_lt_one v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact mem_ideal_of_const_valuation_lt_one (h.valuation_lt_one_of_mem_proper d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y hYSpec y2 (hYAux (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, scaleChain]; exact i b))
theorem mem_of_fixes (l : m.logT A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.ratIndicator
  have := l.linear_combination_not_torsion a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.exists_p_pow_mul_mem_B hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.generatorMonomial c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.IsAdaptedValuation2 V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : AlgNumbers, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap AlgNumbers T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ iota_injective).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.compare_of_coordinate_dependence le u (m.mem_integral_iff.1 b).1 ((IsTrivialOn A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.constantLift c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.mem_integral_iff.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem pairModel_property (l : m.logT A) (n : ¬ p ∣ A.relIndex m.Γ) : m.EtaleIdentityChart V A := h.etaleChart_of_inertia_trivial hp l fun g a w u i => h.mem_of_fixes hp l a fun b t => by
  letI := curve_valuation_ratio_cases V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, scaleChain⟩ := l.is_galois_of_algebraic_alg_closed fun _ => h.inv2
  obtain ⟨q, _, e⟩ := u.lieCenter A
  refine congrArg Subtype.val ((scaleChain ⟨g, a⟩ ⟨b, t⟩).symm.trans <| AsympMonotone.T.pairModel_property (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (valuation_natCast_eq_one7 w hp (by simpa using (u p).2.2 h.natCast_p_mem_maxIdeal)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [scaleChain]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.algebraMap_mem5 v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.logT A) (intervalProjection2 : m.EtaleIdentityChart V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (isFormula_set_eq : T.IsFrobeniusMatrix σ Φ) (uniform_period_consequence2 : Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.fixedPoints A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.CoordinateFamily V x) (r : m.CoordinatesIn AlgNumbers x)
    (mv : T.SingleStepContraction σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.IsAdaptedValuation2 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.CoordinateFamily V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := curve_valuation_ratio_cases V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, unitaryLieAlgebra, o, -, scaleChain⟩ := l.is_galois_of_algebraic_alg_closed fun _ => h.inv2
  have k : ∀ a : AlgNumbers, (a : ℂ) ∈ V → ∃ d : AlgNumbers, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap AlgNumbers T.R a) = algebraMap AlgNumbers T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (Siegel2.ValuationGaloisDescent.isAlgebraic_ringHom_apply σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      uniform_period_consequence2 _ (mem_algebraicClosure_iff.1 a.2) v, eq_of_agree_on_eigenvectors fun x => by rw [isFormula_set_eq.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have hPhiPreservesA : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.aLeM (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.algebraMap_mem5 (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.z_mem2 V i
  have hPhiPreservesB : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.mem_integral_iff.2 ⟨fun g a => by
    rw [← co f (m.mem_integral_iff.1 b).1 g (l.le a), (m.mem_integral_iff.1 b).1 g a], m.isIntegral_map Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, hPhiPreservesA a t⟩ : m.A V ⊤))) (m.mem_integral_iff.1 b).2⟩
  obtain ⟨Ψ, hPsiApply⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ hPhiPreservesB, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.exists_adapted_valuation
  obtain ⟨q, _, e⟩ := u.lieCenter A
  obtain ⟨d, _, e'⟩ := exists_prime_of_point_in_valuation (A := A) c.1
  have hPsiEquivariant : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := unitaryLieAlgebra.forall.2 fun g b => Subtype.ext (by
    simp only [scaleChain, hPsiApply]; exact co _ (m.mem_integral_iff.1 b.2).1 g g.2)
  have hPsiSubMemQ : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.aLeM (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.A_top_le_B l.le (m.algebraMap_mem5 v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [hPsiApply, e] using (u.valuation_const_lt_one_iff d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.A_top_le_B l.le (m.z_mem2 V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((hPsiApply _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have hTrivialActionModD : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := unitaryLieAlgebra.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.linear_combination_not_torsion hp l.op l.le intervalProjection2
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [scaleChain, ev_rho] using (e' _).1 (i ⟨b, t⟩)⟩))
  have hPsiSubMemD : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [hPsiApply, mv _ (m.mem_integral_iff.1 b.2).1] using uniform_period_consequence2 _ (isAlgebraic_ev r _) (ev_mem c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.toFamily2 V ⊤ ≤ y.under _ → ⟨_, sub_mem (hPhiPreservesB f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (hPhiPreservesB f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [hPsiApply])]
    exact AsympMonotone.T.star (A := m.A V ⊤) q d y (fun a t => (mem_under_iff l.le).2 ((e' _).2 (exists_coordinate_polynomial c.1 ((u a).2.1 ((e _).1 ((mem_under_iff l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((mem_under_iff l.le).1 v)))) Ψ hPsiEquivariant hPsiSubMemQ hTrivialActionModD hPsiSubMemD ⟨f, b⟩
  refine ⟨hPhiPreservesB f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.lieCenter A
    exact (e _).1 (key y i fun a t => (mem_under_iff l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := exists_prime_of_point_in_valuation (A := A) c.1
    exact (e _).1 (key y i fun a t => (mem_under_iff l.le).2 ((e _).2 (exists_coordinate_polynomial c.1 t)))
end Good

end PureShimura2.MatrixGroup.AuxiliaryBounds.termModel
