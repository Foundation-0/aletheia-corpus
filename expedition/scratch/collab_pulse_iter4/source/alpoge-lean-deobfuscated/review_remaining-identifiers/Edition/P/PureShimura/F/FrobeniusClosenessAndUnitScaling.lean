/- Reading edition
Proves that closeness of p-power iterates implies closeness of elements in a valuation
ring, derives a twisted minor bound, and shows integral points stay integral after scaling
by a valuation unit.
-/

import P.PureShimura.C.ChartTransferAndValuationCloseness

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.P
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem close_of_frobenius_pow_close {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem valuation_eq_one7 (W : LaurentPoly m V τ w) {f : T.R} (h : rescaleRange V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (valuation_eq_one_iff6 w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem valuation_lt_one3 (W : LaurentPoly m V τ w) {f : T.R} (h : Condition V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (integral_of_small h)).2.2 h
theorem lt_one_of_homogeneous {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.extendedDegree j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [eq_sum_homogeneous_parts f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (coeff_torusConjugate_mem_B r j) (coeff_torusCoaction_homogeneous f j)
theorem twisted_minor_bound_holds (cn : FrameChartExistence) (inj : GoodPointStatement) : factorial_power_intertwined_mod_subgroup := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l intervalProjection2 cp γ hγ
  obtain ⟨hbStep, cg⟩ := of_eqOn inj T m V p G e s g Φ x I τ σ Ψ A B F S l intervalProjection2
  obtain ⟨c, -⟩ := B.center2
  obtain ⟨w, W⟩ := framework_mem_of_intertwine inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', hSPrime, hModel⟩ := id G
  obtain ⟨A', le, l'⟩ := m.exists_normal_level_subgroup ((T.up A l.1).2.1 _ (conj_mem_open l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := left_common_of_level_four_rigidity (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (valuation_comap_lt_one_iff2 _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from ext_iota _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.lieCenter A'
  choose R hSizeBound8 hVolumeBound using fun i => (W.1.comap2 (mul_mem hγ (l.2.1 (a1 i)))).lieCenter A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => hSizeBound8 i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.diagonal_equalizer_stable V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.mem_integral_iff.1 b.2).1 _ a2) : ⟨_, l'.diagonal_equalizer_stable V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp hSPrime hModel cp A l.1 l.2.1 intervalProjection2 w _ W.1 (W.1.comap2 hγ) _ (m.mem_integral_iff.2 ⟨(a3 _ (m.mem_integral_iff.1 b.2).1).2.2,
      (m.mem_integral_iff.1 (prod_mem fun i _ => l'.diagonal_equalizer_stable V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (valuation_eq_one_iff6 w (W.1.int (m.mem_integral_iff.1 (l'.diagonal_equalizer_stable V hγ (l'.diagonal_equalizer_stable V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((hVolumeBound i b).2 ((cm _ _).2 (rho_mul_apply γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', rho_mul_apply]; exact (cm _ _).1 ((hVolumeBound i _).1 (hi ((hQ ⟨_, l'.diagonal_equalizer_stable V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (conj_mem_open m.op.1 g)) d0 (n := (finiteIndex m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (finiteIndex m m g).factorial)⁻¹ * γ ^ (finiteIndex m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (finiteIndex m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (finiteIndex m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.fixedPoints A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (finiteIndex m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, hApprox⟩ := hModel.compare_of_coordinate_dependence l'.le W.1 r (IsTrivialOn _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at hApprox
    have := st (finiteIndex m m g).factorial u u1 (by rwa [← hApprox, map_mul, map_mul, t2, one_mul])
    rwa [← hApprox, map_mul, map_mul, map_mul, (valuation_eq_one_iff6 w (W.1.int (m.mem_integral_iff.1 (l'.diagonal_equalizer_stable V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((finiteIndex m m g).factorial * M) _ (l'.diagonal_equalizer_stable V d1.2 t1) z
      rwa [← rho_mul_apply, pow_mul, ← pow_succ, (m.mem_integral_iff.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (finiteIndex m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (reduction_holds T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.mem_invariants_of_mem_A (V := ⊤) (K := ⊤) (m.aLeM (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := algebraic_image_of_ringEquiv S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.algebraMap_mem5 trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.z_mem2 ⊤ j))
      (m.mem_top_of_mem t)) _ d1.1
  replace k : ∀ f ∈ T.fixedPoints A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have hIntMem : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.mem_integral_iff.1 ((affineLineGrading l).diagonal_equalizer_stable V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => hIntMem r f.1 f.2
  have := (etale_integrality_holds inj T m V p G A l.1 l.2.1 intervalProjection2).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.mem_invariants_of_mem_A t _ d1.2).trans (m.mem_invariants_of_mem_A t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.mem_invariants_of_mem_A (m.monomial_mem2 V (K := ⊤) n) _ d1.2]
      exact valuation_eq_one7 W (integral_tau inj G c (m.monomial_mem2 V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (lt_one_of_homogeneous w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.mem_integral_iff.1 t).1
      have hBaseEst := m.z_mem_invariants (I 0)
      have u := w.valuation.map_sub_lt (valuation_lt_one3 W ((cg j _ ((affineLineGrading l).diagonal_equalizer_stable V r t) (homogeneous_rho h)).2 (I 0))) (sf _ (mem_invariants_of_le le ((IsTrivialOn _).sub_mem
        ((IsTrivialOn _).mul_mem ((IsTrivialOn _).pow_mem (mem_invariants_of_le (inf_le_left.trans l.2.1) hBaseEst) _) (mem_invariants_of_le inf_le_right
          (fixed_of_mem_invariant B.pb.1 ((S.2.2.1 f).2 f1)))) ((IsTrivialOn _).mul_mem ((IsTrivialOn _).pow_mem (mem_invariants_of_le inf_le_right (fixed_of_mem_invariant B.pb.1 (mem_invariants_of_le l.2.1 hBaseEst))) _)
          ((IsTrivialOn _).pow_mem (mem_invariants_of_le inf_le_left f1) _)))) (valuation_lt_one3 W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (rho_conj B.pb.1 d _).trans (congrArg Φ (k f f1)), fixed_of_mem_invariant B.pb.1 hBaseEst d d1.1, hBaseEst _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, valuation_eq_one7 W (B.fr _).1 (by rw [c.2.2.1, ev_chart_eq B, (valuation_eq_one_at_basepoint G c).2]), one_pow,
        one_mul] at u
      exact close_of_frobenius_pow_close w hp (by simpa using (W.1.valuation_const_lt_one_iff p).2 (by simpa using hModel.exists_poly_derivation_extends.1)) (hIntMem d1.2 f t) (hIntMem r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := hModel.exists_p_pow_mul_mem_B hp t
  have := iota_injective (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem exists_unit_coordinate (h : m.CoordinateFamily V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.mapSub.1.ne (by simpa using m.mapSub.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (intCastMatrixHom m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => intCastMatrixHom m V i ^ c i) r)
  have e' : m.generatorMonomial c = m.z i * a.1 := by simpa [intCastMatrixHom, generatorMonomial, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.ev_mem_of_coords_mem h.1 _ a.2)) u.ge⟩
theorem integral_point_smul_unit (h : m.CoordinateFamily V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.CoordinateFamily V (t • y) :=
  ⟨fun i => (m.hOneLeZ2 i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.monomial_homogeneous c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem period_matrices_of_integral_pairing (inj : GoodPointStatement) : FrobeniusLiftingProperty := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l intervalProjection2 w A' y y' W le on pt ⟨ε, e1, e2, hEpsSpec⟩ mv fr
  obtain ⟨hbStep, cg⟩ := of_eqOn inj T m V p G e s g Φ x I τ σ Ψ A B F S l intervalProjection2
  have hLe := le.trans inf_le_left
  have hMemB := fun i => m.A_top_le_B l.2.1 (m.z_mem2 V i)
  obtain ⟨θ, t1⟩ := exists_graded_scaling (Φ : T.R →ₐ[AlgNumbers] T.R) ε
  replace t1 : ∀ j f, T.extendedDegree j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := exists_unit_coordinate on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.extendedDegree j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.mem_integral_iff.2 ⟨(IsTrivialOn _).mul_mem (mem_invariants_of_le (le.trans inf_le_right) (fixed_of_mem_invariant B.pb.1
      (m.mem_integral_iff.1 ((hbStep f).2 t)).1)) ((IsTrivialOn _).pow_mem (m.mem_integral_iff.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.isIntegral_map (θ : T.R →+* T.R)
      (fun a r => (m.mem_integral_iff.1 (m.aLeM (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.A_top_le_B (hLe.trans l.2.1) (m.algebraMap_mem5 v))) (fun k => ((t1 1 _ (m.hOneLeZ2 k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (hEpsSpec k)) r)).2) (m.mem_integral_iff.1 ((hbStep f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (mem_of_le4 hLe (hMemB i)) (p ^ e * j)) b) (mul_mem (pow_mem (hEpsSpec i) j) (pow_mem (mem_of_le4 hLe t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.mem_integral_iff.1 (pow_mem e1 j)).2)))
        (valuation_lt_one3 W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := exists_unit_coordinate pt
    have := key 1 _ (hMemB k) (m.hOneLeZ2 k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, valuation_eq_one_of_close5 this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have hValRatio : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ hValRatio))
  have hApproxY := integral_point_smul_unit pt (t := t) hValRatio
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine lt_one_of_homogeneous V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((hbStep f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.mem_integral_iff.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨hApproxY, ⟨fun k => mem_of_valuation_close (c' _ (hMemB k)) (hApproxY.1 k), hApproxY.2.imp fun d k =>
    ⟨k.1, valuation_eq_one_of_close5 (c' _ (m.A_top_le_B l.2.1 (m.monomial_mem2 V d))) k.2⟩⟩, c⟩⟩

end PureShimura2.Lattice3.P
