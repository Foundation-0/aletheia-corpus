/- Reading edition
Uses étale localizations to show ring maps agreeing on a base and modulo a proper ideal
coincide, and that jet coefficients stay in the valuation ring, yielding integrality of
jets for integral invariant functions.
-/

import P.PureShimura.I.InvariantRingJetRigidity
import P.PureShimura.I.IntegralPowerSeriesValuations

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.P
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}

theorem framework_mem_of_intertwine (inj : GoodPointStatement) : exists_adapted_valuation_of_chart := by
  intro T m V p G x I τ c
  haveI := NoZeroDivisors.to_isDomain (productCoeff T (IsLocalRing.ResidueField V))
  let r := (reduce2 V _).comp (τ.toRingHom.restrict ((integralPowerSeries2 V _).comap τ.toRingHom) (integralPowerSeries2 V _) fun _ h => h)
  haveI := RingHom.ker_isPrime r
  obtain ⟨w, h⟩ := exists_valuationSubring_of_prime (f := T.ι.comp (Subring.subtype _)) (iota_injective.comp Subtype.val_injective) (RingHom.ker r)
  have k : ∀ f, rescaleRange V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ Condition V (τ f)) := fun f a =>
    (h ⟨f, mem_integralPowerSeries_iff.2 a⟩).imp_right fun e => e.trans (reduce_eq_zero_iff6 _)
  exact ⟨w, fun a => have := (inj T m V p G x).2 I τ c a; (k _ this.1).imp_right fun e => e.trans this.2, k⟩
section
variable {R B L : Type} [CommRing R] [CommRing B] [CommRing L] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
include h
theorem exists_pow_mul_mem5 (W : Subring L) (φ : B →+* L) (k : ∀ b, φ b ∈ W) (δ : B →+ L) (l : ∀ x y, δ (x * y) - (φ x * δ y + φ y * δ x) ∈ W)
    (z : ∀ x, δ (f x) ∈ W) (b : B) : ∃ N : ℕ, φ (f s ^ N) * δ b ∈ W := by
  let := Module.compHom (L ⧸ (1 : Submodule W L)) (φ.codRestrict W k)
  have e : ∀ y : L, y ∈ (1 : Submodule W L) ↔ y ∈ W := fun y => Submodule.mem_one.trans ⟨fun ⟨t, q⟩ => q ▸ t.2, fun q => ⟨⟨y, q⟩, rfl⟩⟩
  exact (exists_poly_derivation_extends f _ (etale_comp_of_awayMap h).formallyUnramified ((1 : Submodule W L).mkQ.toAddMonoidHom.comp δ)
    (fun x y => (Submodule.Quotient.eq _).2 ((e _).2 (l x y))) (fun x => (Submodule.Quotient.mk_eq_zero _).2 ((e _).2 (z x))) b).imp
    fun N q => (e _).1 ((Submodule.Quotient.mk_eq_zero _).1 q)
theorem hom_eq_of_agree_mod_ideal [IsDomain L] {𝔪 : Ideal L} (n : 𝔪 ≠ ⊤) {a b : B →+* L} (e : ∀ y, a (f y) = b (f y)) (u1 : IsUnit (a (f s)))
    (d : ∀ y, a y - b y ∈ 𝔪) : a = b := by
  have hUnit : IsUnit (b (f s)) := e s ▸ u1
  have := etale_hom_eq_of_congruent (etale_comp_of_awayMap h) _ n (IsLocalization.Away.lift (f s) u1) (IsLocalization.Away.lift (f s) hUnit) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext e) fun y => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers (f s)) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun y => Ideal.Quotient.eq.2 (d y))) y)
  rw [← IsLocalization.Away.lift_comp (S := Localization.Away (f s)) (f s) u1, this, IsLocalization.Away.lift_comp]
end
theorem coeff_mem_of_etale {R B σ : Type} [CommRing R] [CommRing B] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
    (τ : B →+* MvPowerSeries σ ℂ) (k : ∀ b, constantCoeff (τ b) ∈ V) (u : V.valuation (constantCoeff (τ (f s))) = 1)
    (z : ∀ a, rescaleRange V (τ (f a))) (b : B) (μ : σ →₀ ℕ) : coeff μ (τ b) ∈ V := by
  induction μ using WellFoundedLT.induction generalizing b with
  | ind μ ih =>
    obtain rfl | hMuNe4 := eq_or_ne μ 0
    · exact k b
    obtain ⟨N, q⟩ := exists_pow_mul_mem5 h V.toSubring (constantCoeff.comp τ) k (.mk' (fun f => coeff μ (τ f)) fun f g => by rw [map_add, map_add])
      (fun f g => by
        have := computable_nat_mul V.toSubring.toAddSubgroup (τ f) (τ g) hMuNe4 fun a s b t => V.toSubring.mul_mem (ih a s f) (ih b t g)
        rwa [← map_mul, sub_sub] at this) (fun a => z a μ) b
    rw [map_pow] at q
    replace q : constantCoeff (τ (f s)) ^ N * coeff μ (τ b) ∈ V := q
    rwa [← V.valuation_le_one_iff, map_mul, map_pow, u, one_pow, one_mul, V.valuation_le_one_iff] at q
theorem inclusion_val {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : (Subring.inclusion l a).1 = a.1 := rfl
theorem integral_jet_of_mem_integral (inj : GoodPointStatement) (G : TaggedIndex m V p) (e : m.EtaleIdentityChart V A) (c : IsGoodPoint4 m V x I τ) {f : T.R} (r : f ∈ m.B V A) : rescaleRange V (τ f) := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.1.2
  obtain ⟨θ, q⟩ : ∃ θ : m.B V A →+* productCoeff T ℂ, ∀ b, θ b = τ b.1 := ⟨τ.toRingHom.comp (m.B V A).subtype, fun _ => rfl⟩
  have := coeff_mem_of_etale (e d k ⟨_, m.monomial_mem2 V d⟩ rfl).1 θ (fun b => by rw [q, c.2.2.1]; exact ev_mem c.1.1 b.2)
    (by rw [q, c.2.2.1, inclusion_val]; exact u) (fun a => by rw [q, inclusion_val]; exact ((inj T m V p G x).2 I τ c a).1) ⟨f, r⟩
  rwa [q] at this
theorem etale_integrality_holds (inj : GoodPointStatement) : integral_expansion_and_rigid_ring_maps := by
  refine fun T m V p G A _ _ e => ⟨fun x I τ c f r => integral_jet_of_mem_integral inj G e c r, ?_⟩
  rintro L _ _ 𝔪 a b n h ⟨c, k, u⟩ d
  obtain ⟨l, e⟩ := e
  exact hom_eq_of_agree_mod_ideal (e c k ⟨_, m.monomial_mem2 V c⟩ rfl).1 n (fun y => h _ (by rw [inclusion_val]; exact y.2)) (u _ (inclusion_val l _)) d
def bilinearSubring (A : Subgroup T.G) : Subring (T.G → T.R) where
  carrier := {φ | ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (a b : ι → T.R), (∀ i, a i ∈ T.fixedPoints A ∧ b i ∈ T.fixedPoints A ∧ T.extendedDegree (d i) (a i)) ∧
    ∀ γ, ∑ i, a i * T.ρ γ (b i) = φ γ}
  mul_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι × ι', inferInstance, fun i => d i.1 + d' i.2,
    fun i => a i.1 * a' i.2, fun i => b i.1 * b' i.2, fun i => ⟨(IsTrivialOn A).mul_mem (h _).1 (h' _).1, (IsTrivialOn A).mul_mem (h _).2.1 (h' _).2.1,
      degree_mul4 (h _).2.2 (h' _).2.2⟩, fun γ => by
      rw [Pi.mul_apply, ← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [map_mul, mul_mul_mul_comm]⟩
  one_mem' := ⟨Unit, inferInstance, 0, 1, 1, fun _ => ⟨(IsTrivialOn A).one_mem, (IsTrivialOn A).one_mem, fun _ _ => by simp⟩, by simp⟩
  add_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι ⊕ ι', inferInstance, Sum.elim d d', Sum.elim a a',
    Sum.elim b b', Sum.forall.2 ⟨h, h'⟩, fun γ => by simp [e, e']⟩
  zero_mem' := ⟨Empty, inferInstance, 0, 0, 0, (·.elim), by simp⟩
  neg_mem' := fun ⟨ι, _, d, a, b, h, e⟩ => ⟨ι, inferInstance, d, a, -b, fun i => ⟨(h i).1, (IsTrivialOn A).neg_mem (h i).2.1, (h i).2.2⟩,
    fun γ => by simp [← e]⟩
theorem exists_galois_extension_containing : exists_invariant_sum_detecting_subgroup := by
  intro T m A l c k
  replace l := affineLineGrading l
  have c1 : ∀ a ∈ T.fixedPoints A, (fun _ => a) ∈ bilinearSubring A := fun a h => ⟨Fin ((T.indicatorWeight a).natDegree + 1), inferInstance, (·.1), ((T.indicatorWeight a).coeff ·.1),
    1, fun i => ⟨coeff_torusCoaction_mem_invariants h _, (IsTrivialOn A).one_mem, coeff_torusCoaction_homogeneous _ _⟩, fun γ => by
      simp only [Pi.one_apply, map_one, mul_one]; rw [Fin.sum_univ_eq_sum_range, ← eq_sum_homogeneous_parts]⟩
  have c2 : ∀ b ∈ T.fixedPoints A, (T.ρ · b) ∈ bilinearSubring A := fun b h =>
    ⟨Unit, inferInstance, 0, 1, fun _ => b, fun _ => ⟨(IsTrivialOn A).one_mem, h, fun _ _ => by simp⟩, by simp⟩
  have key : ∀ g : m.Γ, ∃ t ∈ bilinearSubring A, ∃ N : ℕ, t 1 = m.generatorMonomial c ^ N ∧ (g.1 ∉ A → t g = 0) := fun g => by
    by_cases n : g.1 ∈ A
    · exact ⟨1, one_mem _, 0, by simp, fun h => absurd n h⟩
    let J : Ideal (m.B ⊤ A) := ⟨⟨⟨{b | ∃ t ∈ bilinearSubring A, t 1 = b.1 ∧ t g = 0}, fun ⟨t, a, b, c⟩ ⟨t', a', b', c'⟩ =>
      ⟨t + t', add_mem a a', by simp [b, b'], by simp [c, c']⟩⟩, 0, zero_mem _, rfl, rfl⟩, fun y _ ⟨t, a, b, c⟩ =>
      ⟨_, mul_mem (c1 _ (m.mem_integral_iff.1 y.2).1) a, by simp [b], by simp [c]⟩⟩
    obtain ⟨N, t, a, b, d⟩ : ⟨_, m.A_top_le_B l.le (m.monomial_mem2 ⊤ c)⟩ ∈ J.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {q} ⟨i, _⟩ => ?_
      obtain ⟨w, u⟩ := exists_valuation_of_prime3 q
      obtain ⟨Q, _, j⟩ := exists_prime_of_valuation T.ι w fun f => m.mem_of_isIntegral T.ι w (fun a b => (u ⟨a, m.A_top_le_B l.le b⟩).1) (m.isIntegral_over_A_top f)
      refine (u _).2.1 ((j _).1 (l.linear_combination_not_torsion g.2 n k Q fun b r => (j _).2 ((u ((⟨_, l.diagonal_equalizer_stable ⊤ g.2 (mem_B_top_of_invariant r)⟩ : m.B ⊤ A) - ⟨b, mem_B_top_of_invariant r⟩)).2.2 (i
        ⟨_, sub_mem (c1 _ (m.mem_integral_iff.1 (l.diagonal_equalizer_stable ⊤ g.2 (mem_B_top_of_invariant r))).1) (c2 b r), by simp, by simp⟩))))
    exact ⟨t, a, N, b, fun _ => d⟩
  choose t t0 N t1 t2 using key
  haveI := m.levelQuotient_finite l.op
  haveI := Fintype.ofFinite (m.IsCompatible7 A)
  have inv : ∀ s ∈ bilinearSubring A, ∀ γ, ∀ a ∈ A, s (γ * a) = s γ := fun s ⟨_, _, _, _, _, h, e⟩ γ a r => by
    rw [← e, ← e]; exact Finset.sum_congr rfl fun i _ => by rw [rho_mul_apply, (h i).2.1 a r]
  obtain ⟨ι, _, d, a, b, h, e⟩ := prod_mem (t := Finset.univ) fun (q : m.IsCompatible7 A) _ => t0 q.out
  let E := (Fintype.equivFin ι).symm
  refine ⟨∑ q : m.IsCompatible7 A, N q.out, _, d ∘ E, a ∘ E, b ∘ E, fun i => h _, fun γ r => (E.sum_comp fun i => a i * T.ρ γ (b i)).trans ?_⟩
  rw [e, Finset.prod_apply]
  split_ifs with s
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => by rw [← t1, ← inv _ (t0 _) 1 γ s, one_mul]
  · obtain ⟨y, q⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
    refine Finset.prod_eq_zero (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : m.IsCompatible7 A)) ?_
    rw [q, ← inv _ (t0 _) γ y.1.1 y.2]
    exact t2 _ fun z => s ((A.mul_mem_cancel_right y.2).1 z)

end PureShimura2.Lattice3.P
