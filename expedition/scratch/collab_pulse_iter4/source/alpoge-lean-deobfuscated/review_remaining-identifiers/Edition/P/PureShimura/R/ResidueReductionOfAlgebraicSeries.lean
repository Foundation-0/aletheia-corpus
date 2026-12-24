/- Reading edition
Constructs reduction of algebraic integers and of power series with integral algebraic
coefficients to the residue field of a valuation ring. Relates vanishing to valuation
below one and controls derivations through chart coordinates.
-/

import P.PureShimura.S.SameValueRelationUnderGroupAction
import P.PureShimura.P.PowerSeriesOrderAndDerivationCriteria
import P.PureShimura.I.IntegralPowerSeriesResidueReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3 MvPowerSeries IsLocalRing
open scoped Classical
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x y : T.X} {g : T.G} {p : ℕ} {f : T.R} {a b : ℂ}
  {I : LayeredIndex m} {τ : ExponentVector T} {σ : Type} {F : MvPowerSeries σ ℂ} {v : T.R →+ ℂ}

theorem copyIndex {A κ L : Type} [CommRing A] [Field κ] [Field L] (r : A →+* κ) (h : ∀ b, ∃ a a', b = r a / r a') (t : A →+* L)
    (z : ∀ a, r a = 0 ↔ t a = 0) : ∃ θ : κ →+* L, ∀ a, θ (r a) = t a := by
  let _ := r.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ κ).2 r.kerLift_injective
  have := IsFractionRing.of_field (A ⧸ RingHom.ker r) κ fun b => (h b).elim fun a ⟨a', e⟩ => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a', e⟩
  exact ⟨_, fun a => IsFractionRing.lift_algebraMap (K := κ) (RingHom.lift_injective_of_ker_le_ideal (RingHom.ker r)
    (fun a => (z a).1) fun a => (z a).2) (Ideal.Quotient.mk _ a)⟩
theorem residueField_isAlgClosed8 {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun f u i => by
  obtain ⟨g, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective f) u
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K g (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨g, q, e⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at e
  exact ⟨_, (Polynomial.eval_map_apply _ y).trans ((congrArg _ e).trans (map_zero _))⟩
variable (V)
abbrev algebraicValuationSubring := V.comap (algebraMap AlgNumbers ℂ)
abbrev residueField5 := ResidueField (algebraicValuationSubring V)
def valuationEmbedding : algebraicValuationSubring V →+* ℂ := (algebraMap AlgNumbers ℂ).comp (algebraicValuationSubring V).subtype
def reduce2 (a : ℂ) : residueField5 V := if h : a ∈ V ∧ a ∈ AlgNumbers then residue _ ⟨⟨a, h.2⟩, h.1⟩ else 0
def integralSeries (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map (valuationEmbedding V)).range
instance : IsAlgClosed (residueField5 V) := have := IsAlgClosure.isAlgClosed ℚ (K := AlgNumbers); residueField_isAlgClosed8 _
variable {V}
theorem reduce_embed_eq_residue (w : algebraicValuationSubring V) : reduce2 V (valuationEmbedding V w) = residue _ w := dif_pos ⟨w.2, w.1.2⟩
theorem mem_embed_range_iff : a ∈ (valuationEmbedding V).range ↔ a ∈ V ∧ a ∈ AlgNumbers := ⟨fun ⟨w, e⟩ => e ▸ ⟨w.2, w.1.2⟩, fun h => ⟨⟨⟨a, h.2⟩, h.1⟩, rfl⟩⟩
theorem residue_eq_zero_iff10 (w : algebraicValuationSubring V) : residue _ w = 0 ↔ V.valuation (valuationEmbedding V w) < 1 :=
  (residue_eq_zero_iff w).trans (((algebraicValuationSubring V).valuation_lt_one_iff w).trans (by rw [AsympMonotone.T.valuation_comap_lt_one_iff2]; rfl))
theorem reduce_eq_zero_iff5 (h : a ∈ (valuationEmbedding V).range) : reduce2 V a = 0 ↔ V.valuation a < 1 := by obtain ⟨w, rfl⟩ := h; rw [reduce_embed_eq_residue, residue_eq_zero_iff10]
theorem decomp_eq_reduce (h : a ∈ (valuationEmbedding V).range) (k : b ∈ (valuationEmbedding V).range) : reduce2 V a = reduce2 V b ↔ V.valuation (a - b) < 1 := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨w', rfl⟩ := k
  rw [reduce_embed_eq_residue, reduce_embed_eq_residue, ← map_sub, ← residue_eq_zero_iff10, map_sub, sub_eq_zero]
theorem residueField_algebraic_over_zmod [Fact p.Prime] (l : V.valuation p < 1) : ∃ _ : Algebra (ZMod p) (residueField5 V), Algebra.IsAlgebraic (ZMod p) (residueField5 V) := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue (algebraicValuationSubring V)) p).symm.trans ((residue_eq_zero_iff10 _).2 (by rwa [map_natCast])))
  let _ := ZMod.algebra (residueField5 V) p
  refine ⟨_, ⟨fun b => ?_⟩⟩
  obtain ⟨w, rfl⟩ := residue_surjective b
  obtain ⟨f, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 w.1.2)
  refine ⟨f.primPart.map (algebraMap ℤ _), fun o => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (f.isPrimitive_primPart _
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      ((Polynomial.coeff_map (algebraMap ℤ (ZMod p)) i).symm.trans (by rw [o]; rfl)))), ?_⟩
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := residueField5 V) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_map_algebraMap]
  refine (Polynomial.aeval_algHom_apply (residue (algebraicValuationSubring V)).toIntAlgHom w _).trans ((residue_eq_zero_iff10 _).2 ?_)
  exact (congrArg _ ((Polynomial.aeval_algHom_apply (valuationEmbedding V).toIntAlgHom w _).symm.trans
    (Polynomial.aeval_primPart_eq_zero z e))).trans_lt ((map_zero _).trans_lt zero_lt_one)
theorem limitForm {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ a, φ a ∈ (valuationEmbedding V).range) : ∃ t : R →+* residueField5 V, ∀ a, t a = reduce2 V (φ a) :=
  (branchSelector (valuationEmbedding V) (Subtype.val_injective.comp Subtype.val_injective) φ).elim fun e q => ⟨(residue _).comp (e.comp ((RingHom.id R).codRestrict _ h)),
    fun a => (reduce_embed_eq_residue _).symm.trans (congrArg _ (q ⟨a, h a⟩))⟩
theorem mem_integralSeries_iff : F ∈ integralSeries V σ ↔ ∀ μ, coeff μ F ∈ (valuationEmbedding V).range :=
  ⟨fun ⟨G, e⟩ μ => ⟨coeff μ G, congrArg (coeff μ) e⟩, fun h => ⟨fun μ => (h μ).choose, MvPowerSeries.ext fun μ => (h μ).choose_spec⟩⟩
theorem exists_series_reduction : ∃ t : integralSeries V σ →+* MvPowerSeries σ (residueField5 V), ∀ F μ, coeff μ (t F) = reduce2 V (coeff μ F.1) :=
  (branchSelector (map (σ := σ) (valuationEmbedding V)) (fun _ _ e => MvPowerSeries.ext fun μ => Subtype.ext (Subtype.ext (congrArg (coeff μ) e))) (.id _)).elim
    fun e q => ⟨(map (residue _)).comp e, fun F μ => (reduce_embed_eq_residue _).symm.trans (congrArg (reduce2 V <| coeff μ ·) (q F))⟩
def project2 : integralSeries V σ →+* MvPowerSeries σ (residueField5 V) := exists_series_reduction.choose
theorem coeff_reduceSeries (F : integralSeries V σ) (μ : σ →₀ ℕ) : coeff μ (project2 F) = reduce2 V (coeff μ F.1) := exists_series_reduction.choose_spec F μ
theorem series_eq_zero_iff (F : integralSeries V σ) : project2 F = 0 ↔ Condition V F.1 := MvPowerSeries.ext_iff.trans (forall_congr' fun μ => by
  rw [coeff_reduceSeries, map_zero, reduce_eq_zero_iff5 (mem_integralSeries_iff.1 F.2 μ)])
theorem mem_family (exists_theta_specialSet : expansion_coeff_algebraic_and_equivariant) (G : TaggedIndex m V p) (c : IsGoodPoint4 m V y I τ) (r : m.CoordinatesIn AlgNumbers y) (h : rescaleRange V (τ f)) : τ f ∈ integralSeries V _ :=
  mem_integralSeries_iff.2 fun μ => mem_embed_range_iff.2 ⟨h μ, (exists_theta_specialSet T m V p G y I τ c).1 r f μ⟩
theorem ev_mem_embed_range (r : m.CoordinatesIn AlgNumbers y) (h : T.ev y f ∈ V) : T.ev y f ∈ (valuationEmbedding V).range := mem_embed_range_iff.2 ⟨h, mem_algebraicClosure_iff.2 (termModel.isAlgebraic_ev r f)⟩
theorem smul7 {t : ℂˣ} (u : V.valuation t.1 = 1) (h : m.CoordinateFamily V y) : m.CoordinateFamily V (t • y) :=
  ⟨fun i => (show T.ev (t • y) (m.z i) = t.1 ^ 1 * T.ev y (m.z i) from m.hOneLeZ2 i t y).symm ▸
    mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i), h.2.imp fun c q => ⟨q.1, by
    rw [show T.ev (t • y) _ = _ from m.monomial_homogeneous c t y, map_mul, map_pow, u, one_pow, one_mul, q.2]⟩⟩
theorem valuation_mul_lt_one9 (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 :=
  (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt h)
theorem automorph_action_conj {s : ℂˣ} {Φ : IsIntegralAutomorph T} (h : encodedChartWitness s g Φ) (a : T.G) (f : T.R) : Φ (T.ρ a f) = T.ρ (g⁻¹ * a * g) (Φ f) := eq_of_agree_on_eigenvectors fun x => by
  rw [h, ev_rho, ev_rho, h, T.stabilizer_proj_eq_of_cond_indep, ← mul_smul, ← mul_smul g, show g * (g⁻¹ * a * g)⁻¹ = a⁻¹ * g by group]
theorem valuation_map_eq_one2 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s Φ φ} (h : CongruenceData p s g Φ r r φ) (c : IsGoodPoint4 m V y I τ) (q : m.CoordinateFamily V (s • g • y)) :
    IsCongruenceCompatible Φ r r φ τ := h.reg 1 (one_mem _) 1 (one_mem _) Φ y I τ (by simpa using h.pb) c (by simpa using q)

theorem outputMatrix (h : f ∈ T.fixedPoints A) (γ : m.Γ) : T.ρ (QuotientGroup.mk γ : m.IsCompatible7 A).out.1 f = T.ρ γ.1 f := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) γ
  rw [e, Subgroup.coe_mul, rho_mul_apply, h a.1.1 a.2]
theorem component_bounds_assembly [Fintype (m.IsCompatible7 A)] (h : f ∈ T.fixedPoints A) : ∑ q : m.IsCompatible7 A, T.ρ q.out.1 f ∈ T.fixedPoints m.Γ ∧ ∏ q : m.IsCompatible7 A, T.ρ q.out.1 f ∈ T.fixedPoints m.Γ := by
  have k : ∀ (γ : m.Γ) (q : m.IsCompatible7 A), T.ρ γ.1 (T.ρ q.out.1 f) = T.ρ (γ • q).out.1 f := fun γ q => by
    rw [← MulAction.Quotient.mk_smul_out, outputMatrix h, ← rho_mul_apply]; rfl
  exact ⟨fun γ a => (map_sum _ _ _).trans (Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩)),
    fun γ a => (map_prod _ _ _).trans (Fintype.prod_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩))⟩
theorem exists_separating_function4 (G : TaggedIndex m V p) (l : logT m A) (e : m.EtaleIdentityChart V A) (h : m.CoordinateFamily V y) (r : m.CoordinatesIn AlgNumbers y) : ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧
    ∀ γ ∈ m.Γ, γ ∉ A → V.valuation (T.ev y (T.ρ γ u)) < 1 := by
  obtain ⟨_, _, _, -, hRelation3⟩ := G.2
  have := m.levelQuotient_finite l.1
  have := Fintype.ofFinite (m.IsCompatible7 A)
  choose u u1 hLeMul3 hLeU using fun q : m.IsCompatible7 A => show ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧ (q.out.1 ∉ A → T.ev y (T.ρ q.out.1 u) = 0) from
    (em (q.out.1 ∈ A)).elim (fun a => ⟨1, one_mem _, by simp, absurd a⟩) fun a => by
      have s := h.smul (inv_mem q.out.2)
      obtain ⟨f, b⟩ := not_forall.1 fun c => a (inv_mem_iff.1 (hRelation3.linear_combination_not_torsion G.1 l.1 l.2.1 e (inv_mem q.out.2) (symm7 ⟨h, s, c⟩)))
      obtain ⟨b, c⟩ := Classical.not_imp.1 b
      obtain ⟨w, d⟩ := ev_mem_embed_range (smul8 r _) (termModel.ev_mem s.1 b)
      have k : ∀ x, T.ev x (f - algebraMap AlgNumbers T.R w.1) = T.ev x f - T.ev (q.out.1⁻¹ • y) f := fun x => by
        rw [map_sub, AlgHom.commutes, ← d]; rfl
      exact ⟨_, sub_mem b (m.A_top_le_B l.2.1 (m.algebraMap_mem5 w.2)), (k y).symm ▸ ((V.valuation_le_one_iff _).2
        (sub_mem (termModel.ev_mem h.1 b) (termModel.ev_mem s.1 b))).eq_of_not_lt c, fun _ => by rw [ev_rho, k, sub_self]⟩
  refine ⟨∏ q, u q, prod_mem fun q _ => u1 q, by simp only [map_prod, hLeMul3, Finset.prod_const_one], fun γ a b => ?_⟩
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩)) ((congrArg _ (outputMatrix (m.mem_integral_iff.1 (u1 _)).1
    ⟨γ, a⟩).symm).trans (hLeU _ fun c => b ((A.mul_mem_cancel_left (inv_mem c)).1
      ((QuotientGroup.eq (s := A.subgroupOf m.Γ) (b := ⟨γ, a⟩)).1 (QuotientGroup.out_eq' _))))), map_zero]
  exact zero_lt_one
theorem exists_nontrivial_relation (G : TaggedIndex m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (u : ι → T.R) (h : ∀ i, u i ∈ T.fixedPoints A)
    (l : A.relIndex m.Γ < Fintype.card ι) : ∃ c : ι → m.A V ⊤, ∑ i, (c i).1 * u i = 0 ∧ ∃ i, c i ∉ m.toFamily2 V ⊤ := by
  obtain ⟨_, _, _, -, hRelation3⟩ := G.2
  have := m.levelQuotient_finite o
  have := Fintype.ofFinite (m.IsCompatible7 A)
  obtain ⟨c, e, i, z⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent T.R fun i (q : m.IsCompatible7 A) => T.ρ q.out.1 (u i) =>
    l.not_ge (q.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨B, hBLe, hBAction⟩ := m.level_bound c
  have := m.levelQuotient_finite hBLe.op
  have := Fintype.ofFinite (m.IsCompatible7 B)
  obtain ⟨n, q⟩ := Finset.dvd_prod_of_mem (fun q : m.IsCompatible7 B => T.ρ q.out.1 (c i)) (Finset.mem_univ (QuotientGroup.mk 1))
  have n1 := (component_bounds_assembly (m := m) (hBAction i)).2
  have n0 : c i * n ≠ 0 := by
    simpa [outputMatrix (hBAction i)] using q.symm.trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero_iff _ (T.ρ _).injective).2 z)
  rw [q, outputMatrix (hBAction i), OneMemClass.coe_one, map_one, AlgEquiv.one_apply] at n1
  have hNMem : n ∈ T.fixedPoints B := fun γ a => mul_left_cancel₀ z (by rw [← n1 γ (hBLe.le a), map_mul, hBAction i γ a])
  choose s t t1 t2 using fun j => hRelation3.exists_smul_eq2 (component_bounds_assembly (m := m) ((IsTrivialOn B).mul_mem (hBAction j) hNMem)).1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, k⟩ := Finite.exists_max fun j => V.valuation (s j).1
  have s0 : (s j).1 ≠ 0 := fun o => by
    have := t2 i
    rw [show s i = 0 from Subtype.ext (V.valuation.zero_iff.1 (le_zero_iff.1 ((k i).trans_eq (by rw [o, map_zero])))), zero_smul,
      Finset.sum_congr rfl fun q _ => n1 _ q.out.2, Finset.sum_const, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) n0 this
  have s1 : s j ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  refine ⟨fun i => ⟨_, m.algebraMap_mem5 (c := s i / s j) ((V.valuation_le_one_iff _).1 ((map_div₀ V.valuation (s i).1 (s j).1).trans_le
    (div_le_one_of_le₀ (k i) zero_le')))⟩ * t i, ?_, j, fun o => t1 j (Set.mem_of_eq_of_mem (Subtype.ext (by simp [div_self s1])) o)⟩
  simp only [Subring.coe_mul, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, ← t2, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q _ => ?_, smul_zero]
  have := congrArg (T.ρ q.out.1 <| n * · (QuotientGroup.mk q.out⁻¹)) e
  simp only [Finset.sum_apply, Pi.smul_apply, outputMatrix (h _), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Subgroup.coe_inv, rho_rho_inv,
    Pi.zero_apply, mul_zero, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring).trans this

theorem pre_finiteness_statement_holds {R : Type} [CommRing R] (i : σ) (F G : MvPowerSeries σ R) : coeff (.single i 1) (F * G) =
    constantCoeff F * coeff (.single i 1) G + constantCoeff G * coeff (.single i 1) F := by
  simpa [← coeff_zero_eq_constantCoeff_apply (pderiv i _), coeff_pderiv, -Derivation.leibniz] using
    congrArg constantCoeff ((pderiv i).leibniz F G)
theorem finiteness_statement_holds {R : Type} [CommRing R] (i j : σ) (a : R) : coeff (.single i 1) (C a + X j) = if i = j then 1 else 0 := by
  simp [coeff_C, coeff_X, Finsupp.single_left_inj]
variable (y v) in
def isChartPlace : Prop := (∀ f g, v (f * g) = T.ev y f * v g + T.ev y g * v f) ∧ ∀ a, v (algebraMap AlgNumbers T.R a) = 0
variable (τ) in
def linearPart2 (ξ : Fin (T.n + 1) → ℂ) : T.R →+ ℂ := .mk' (fun f => ∑ b, ξ b * coeff (.single b 1) (τ f)) fun f g => by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
theorem tangentFunctional_apply (ξ : Fin (T.n + 1) → ℂ) (f : T.R) : linearPart2 τ ξ f = ∑ b, ξ b * coeff (.single b 1) (τ f) := rfl
theorem tangentFunctional_isDerivation (h : InputCodeIndex m y I τ) (ξ : Fin (T.n + 1) → ℂ) : isChartPlace y (linearPart2 τ ξ) ∧ ∀ b, linearPart2 τ ξ (m.z (I b)) = ξ b := by
  refine ⟨⟨fun f g => ?_, fun a => (tangentFunctional_apply ξ _).trans (Finset.sum_eq_zero fun b _ => by
    rw [AlgHom.commutes, algebraMap_eq_C7, coeff_C, if_neg (by simp), mul_zero])⟩, fun b => ?_⟩
  · simp only [tangentFunctional_apply, map_mul, pre_finiteness_statement_holds, h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [tangentFunctional_apply, h.2, finiteness_statement_holds]
    simp
theorem isChartPlace.comp (h : isChartPlace y v) (Φ : IsIntegralAutomorph T) (e : ∀ f, T.ev y (Φ f) = T.ev x f) : isChartPlace x (v.comp Φ) :=
  ⟨fun f g => (congrArg v (map_mul Φ f g)).trans (by rw [h.1, e, e]; rfl), fun a => (congrArg v (Φ.commutes a)).trans (h.2 a)⟩
theorem shiftDerivation (G : TaggedIndex m V p) (c : IsGoodPoint4 m V y I τ) (h : isChartPlace y v) (f : T.R) : v f = ∑ b, v (m.z (I b)) * coeff (.single b 1) (τ f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  obtain ⟨k, k'⟩ := tangentFunctional_isDerivation c.2.2 fun b => v (m.z (I b))
  let _ := Module.compHom ℂ (T.ev y : T.R →+* ℂ)
  obtain ⟨N, q⟩ := (parameterCoord T m V p G d e I ℂ).1 (v - linearPart2 τ fun b => v (m.z (I b))) (fun f g => by
    simp only [AddMonoidHom.sub_apply]
    change _ = T.ev y f * _ + T.ev y g * _
    rw [h.1, k.1]; ring) (fun a => sub_eq_zero.2 ((h.2 a).trans (k.2 a).symm)) (fun b => sub_eq_zero.2 (k' b).symm) f
  exact (sub_eq_zero.1 ((mul_eq_zero.1 (show T.ev y (logHeight2 m d I ^ N) * (v f - linearPart2 τ _ f) = 0 from q)).resolve_left
    ((map_pow _ _ _).trans_ne (pow_ne_zero N (hNonzero u).1)))).trans (tangentFunctional_apply _ f)
theorem integral_of_inputs (G : TaggedIndex m V p) (c : IsGoodPoint4 m V y I τ) (h : isChartPlace y v) (i : rescaleRange V (τ f)) : ((∀ b, v (m.z (I b)) ∈ V) → v f ∈ V) ∧
    ((∀ b, V.valuation (v (m.z (I b))) < 1) → V.valuation (v f) < 1) := by
  rw [shiftDerivation G c h f]
  exact ⟨fun q => sum_mem fun b _ => mul_mem (q b) (i _), fun q => V.valuation.map_sum_lt one_ne_zero fun b _ => valuation_mul_lt_one9 (q b) (i _)⟩

end PureShimura2.keyEstimate
