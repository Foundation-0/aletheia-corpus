/- Reading edition
Develops valuations separating invariant functions on the model. It covers substitution
into integral power series, factoring ring maps through fields, integrality from
conjugates, coset representatives and transport of adapted valuations.
-/

import P.PureShimura.T.TwistedLinearRelationsAndCosetBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open MvPowerSeries IsLocalRing PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : IsIntegralAutomorph T} {x y : T.X} {I : LayeredIndex m} {τ : ExponentVector T}

theorem integral_of_mul_of_unit_constantCoeff {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : rescaleRange V E) (u : V.valuation (constantCoeff E) = 1) (k : rescaleRange V (E * F)) :
    rescaleRange V F := hElim2 (mem_of_mul_mem_of_valuation_eq_one3 u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact integral_sub6 (integral_mul3 a h) k, u⟩
theorem subst_mem_of_integral {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ integralDerivationSubring V σ') {F : MvPowerSeries σ ℂ}
    (k : rescaleRange V F) : subst a F ∈ integralDerivationSubring V σ' := ⟨(subst_preserves_integral_small s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact valuation_mul_lt_one_right (k n) ((prod_mem (S := integralDerivationSubring V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem exists_residue_hom {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => residue_eq_zero_iff8 _⟩
theorem exists_field_factorization_by_fractions {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem mem_top_of_mem_bot (G : TaggedIndex m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.fixedPoints m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.inv2 a (mem_B_bot_iff_isIntegral.1 h)
theorem isIntegral_of_conjugates_mem (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  exact AsympMonotone.T.isIntegral_of_monic_coeffs_mem2 _ a (fun n => G.mem_hom_iff_intertwines u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem out_not_mem_of_ne_one {q : densityProperty m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure SeparatedByPoints : Prop where
  hModel14 : m.IsAdaptedValuation2 V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.extendedDegree k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem isAdmissible.sector_and_auxiliary_inputs (d : isAdmissible m V w A) (u : m.IsAdaptedValuation2 V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, SeparatedByPoints m V e w A := by
  classical
  have := finite_quotient_of_open (m := m) le_rfl o
  have := Fintype.ofFinite (densityProperty m.Γ A)
  choose k θ a b c l using fun q : densityProperty m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.extendedDegree k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using homogeneous_algebraMap 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => valuation_lt_one_of_ne_one (mem_of_integral3 u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, isHomogeneous_prod2 _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : densityProperty m.Γ A)), map_mul, map_mul]
  refine small (rho_out_eq_of_invariant (m.mem_integral_iff.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (mem_of_integral3 u (rho_mem_B_bot r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace SeparatedByPoints
variable (S : SeparatedByPoints m V e w A) (G : TaggedIndex m V p)
include S G
theorem scale2 (binaryEncode : totalVGram) (a : f ∈ T.fixedPoints A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((binaryEncode T m V p G).2.1 e).2.2 (m.mem_integral_iff.1 S.mem).2
  obtain ⟨n, r⟩ := ((binaryEncode T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.fixedPoints A := (IsTrivialOn A).mul_mem ((IsTrivialOn A).pow_mem (m.mem_integral_iff.1 S.mem).1 _) a
  refine ⟨N * n, m.mem_integral_iff.2 ⟨b, isIntegral_of_conjugates_mem G S.hModel14 fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (mem_of_valuation_eq_one2 S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine mem_scaledBoxBudget_iff.1 ?_
  convert mul_mem (pow_mem (coordWeight ((map_pow (scaledBoxBudget (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (adapted_rho_transport S.hModel14 l) (valuation_scaled_lt_one_iff.2 (S.off γ l c))))) n) ((adapted_rho_transport S.hModel14 l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem point2 (k : m.CoordinateFamily V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← valuation_mul_of_valuation_eq_one u, ← map_mul]
  refine empty2 G S.hModel14 (mul_mem (mem_B_bot S.mem) (rho_mem_B_bot l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← rho_mul_apply]
  by_cases c : a ∈ A
  exacts [valuation_mul_lt_one_right (mem_of_integral3 S.hModel14 (rho_mem_B_bot b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (mem_of_integral3 S.hModel14 (rho_mem_B_bot (mul_mem b l) S.mem))]
theorem integral_and_block_of_mem (binaryEncode : totalVGram) (hInjective28 : GoodPointStatement) (c : IsGoodPoint4 m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.fixedPoints A) (h : T.ι f ∈ w) :
    rescaleRange V (τ f) ∧ (w.valuation (T.ι f) < 1 → Condition V (τ f)) := by
  classical
  have := finite_quotient_of_open (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (densityProperty m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → rescaleRange V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine hElim2 (t _ ▸ mem_of_valuation_eq_one2 v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : densityProperty m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← rho_one_coset_out (H := m.Γ) (m.mem_integral_iff.1 b).1, rho_one_coset_out (H := m.Γ) (m.mem_integral_iff.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* productCoeff T ℂ) Finset.univ
        (fun q : densityProperty m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : densityProperty m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : densityProperty m.Γ A)), rho_one_coset_out (m.mem_integral_iff.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine integral_iff_mem.2 (sum_mem fun n _ => mul_mem (integral_iff_mem.1 ((hInjective28 T m V p G y).2 I τ c ⟨_, mem_top_of_mem_bot G ?_ (coeff_orbit_poly_mem_invariants (m.mem_integral_iff.1 b).1 n)⟩).1)
        (pow_mem (integral_iff_mem.1 k) n))
      rw [show (∏ q : densityProperty m.Γ A, _) = (∏ q : densityProperty m.Γ A, (Polynomial.X + Polynomial.C (⟨_, rho_mem_B_bot q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => valuation_eq_one_of_sub_lt_one v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.point2 G c.1 u q.out.2 (out_not_mem_of_ne_one (Finset.ne_of_mem_erase n))) (termModel.ev_mem c.1.1 (rho_mem_B_bot q.out.2 a))
  have h0 : rescaleRange V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, rescaleRange V (τ (e ^ N * f)) → rescaleRange V (τ f) := fun N f k => integral_of_mul_of_unit_constantCoeff (E := τ e ^ N) (integral_iff_mem.2 (pow_mem (integral_iff_mem.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.fixedPoints A, T.ι f ∈ w → rescaleRange V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.scale2 G binaryEncode a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := integral_sub6 (h1 _ (add_mem k (one_mem _)) (valuation_eq_one_of_sub_lt_one (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact valuation_lt_one_of_ne_one (termModel.ev_mem c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, b1, b2, hBRelation⟩ := exists_small_scalar_rescale G S.hModel14 l
  rw [hBRelation, map_mul, AlgHom.commutes]
  exact small_mul_integral (block_C_of_valuation_lt_one b1) (h3 _ ((IsTrivialOn A).mul_mem ((IsTrivialOn A).algebraMap_mem _) a) b2)
theorem translateWitt (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := finite_quotient_of_open (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (densityProperty m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, mem_top_of_mem_bot G (sum_mem fun q _ => rho_mem_B_bot q.out.2 b) (sum_orbit_mem_invariants (m.mem_integral_iff.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : densityProperty m.Γ A)), rho_one_coset_out (m.mem_integral_iff.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (out_not_mem_of_ne_one (Finset.ne_of_mem_erase n))) (mem_of_integral3 S.hModel14 (rho_mem_B_bot q.out.2 a))
theorem exists_homogeneous_approximation (hProd5 : GaloisEquivThetaRatios) (c : IsGoodPoint4 m V x I τ) (a : f ∈ m.B V A) (d : T.extendedDegree j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.extendedDegree k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, hRhoProperty⟩ := exists_residue_hom (T.ι.comp (m.B V A).subtype) w fun a => mem_of_integral3 S.hModel14 a.2
  have hRhoEqIffValLtOne : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, hRhoProperty, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := exists_field_factorization_by_fractions (ρ.comp (Subring.inclusion (m.A_top_le_B S.lv.2)))
  have e3 : ∀ a, i (r a) = ρ ⟨a.1, m.A_top_le_B S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : LevelFunction r := ⟨fun a => by rw [← map_eq_zero i, e3, hRhoProperty]; exact (S.hModel14 a).2, e2⟩
  obtain ⟨u, u1, hURelation⟩ := S.translateWitt G a
  obtain ⟨v, v1, v2⟩ := S.translateWitt G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, e3, e3, (hRhoEqIffValLtOne ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (hRhoEqIffValLtOne ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 hURelation, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((hRhoProperty ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, hLRelation⟩ := c.2.1
  obtain ⟨N, h, k⟩ := hProd5 T m m V p _ _ r r G G R R l l1 I ⟨_, monomial_mem3 G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, hPMonic, hPEvalZero⟩ := (m.mem_integral_iff.1 a).2
    refine AsympMonotone.T.mem_valuation_subring_of_integral3 (R := m.A V ⊤) ⟨P, hPMonic, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, hRhoProperty, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) hPEvalZero).trans_lt (by simp)
  have b := pow_mem (monomial_mem3 G l I) (N + 1)
  obtain ⟨n, t⟩ := exists_coeff_valuation_eq_one (T.ev x : T.R →+* ℂ) (fun n => m.ev_mem_of_coords_mem c.1.1 _ (m.coeff_torusCoaction_mem_A b n)) (by simp [hLRelation])
  refine ⟨_, _, m.coeff_torusCoaction_mem_A h.2 (n + j), _, m.coeff_torusCoaction_mem_A b n, coeff_torusCoaction_homogeneous _ _, t, ?_⟩
  have := grw S.hModel14 (sub_mem (mul_mem (m.A_top_le_B S.lv.2 b) a) (m.A_top_le_B S.lv.2 h.2)) (by
    rw [map_sub]
    exact (hRhoEqIffValLtOne (⟨_, m.A_top_le_B S.lv.2 (monomial_mem3 G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.A_top_le_B S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← e3 h, ← k, map_mul, map_pow, e3])) (n + j)
  rwa [co, map_sub T.indicatorWeight, Polynomial.coeff_sub, show (T.indicatorWeight _).coeff _ = _ from coeff_mul_homogeneous d _ n] at this
end SeparatedByPoints
theorem exists_valuation_eval_eq_one (h : m.CoordinateFamily V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (termModel.membership_iff.1 h).2; (termModel.support_nonempty4 k).imp e
theorem valuation_eq_one_of_frobenius_congr {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (valuation_eq_one_of_mul_eq_one5 u (pow_mem v p) (valuation_eq_one_of_sub_lt_one (by simp [u', v']) h)).imp_right fun z => modular_uniform_below_budget v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem sum_product_of_injective_placement (G : TaggedIndex m V p) (b : encodedChartWitness s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.CoordinateFamily V y ∧ m.CoordinateFamily V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (frobeniusCrossTerm p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.toFamily2 V ⊤) :
    ∃ w, IsFrobeniusLiftAt m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using valuation_mul_lt_one_right (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.ev_mem_of_coords_mem (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.toFamily2 V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.paired_common_condition_proof.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨a * b, K.paired_common_condition_proof.mul_notMem a1 b1, fun y k u => by
        have := valuation_eq_one_of_mul_eq_one5 (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, b2 y k this.2]⟩ }
  obtain ⟨q, _, hQPrime, hQDisjoint⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => valuation_lt_one_of_ne_one (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := AsympMonotone.T.exists_valuationSubring_of_prime (f := T.ι.comp C.subtype) (iota_injective.comp Subtype.val_injective) q
  have u : m.IsAdaptedValuation2 V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 hQDisjoint z ⟨a, n, fun _ _ => id⟩, fun z => hQPrime fun y l => termModel.exists_coordinate_polynomial (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := exists_coordinate_valuation_eq_one G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, modular_uniform_below_budget (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 hQDisjoint ((k ⟨_, φ i⟩).2.1 n)
    ⟨intCastMatrixHom m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => mem_of_valuation_lt_one ((h y t).2.2 i l)⟩).2.2
      (hQPrime fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => termModel.ev_mem (h y l).1.1 a⟩).2.2
        (hQPrime fun y l => valuation_lt_one_of_ne_one (termModel.ev_mem (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := exists_valuation_eval_eq_one (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (valuation_eq_one_of_frobenius_congr G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem adapted_of_equivariant_transport (G : TaggedIndex m V p) (i : m.EquivariantBasisChanges V m g) (u : m.IsAdaptedValuation2 V w) : m.IsAdaptedValuation2 V (scaledBoxBudget (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ scaledBoxBudget (T.ρ g) w := fun a => mem_scaledBoxBudget_iff.2 (mem_of_integral3 u ((i.1 _).2 (m.A_top_le_B bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, hCRelation⟩ := exists_small_scalar_rescale G u (valuation_scaled_lt_one_iff.1 l)
    obtain ⟨e, e1, e2, e3⟩ := exists_valuation_one_mul_mem G bot_le u mem_invariants_bot2 c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using hCRelation))]; exact zero_mem _)
    have := mem_of_integral3 u ((i.1 _).2 (mem_B_bot_iff_isIntegral.2 (K.binaryEncode (f := T.ρ g⁻¹ (algebraMap AlgNumbers T.R c⁻¹ * e)) fun v t => mem_of_mul_mem_of_valuation_eq_one3 (t.eq_one_of_unit n)
      (map_mul T.ι _ _ ▸ mem_of_integral3 t ((i.1 _).1 (by rw [map_mul, rho_rho_inv]; convert e3 using 1; ring))))))
    have := small ((u.valuation_const_lt_one_iff c).2 c1) this
    rw [rho_rho_inv, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := AsympMonotone.T.exists_prime_of_valuation (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.toFamily2 V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (valuation_scaled_lt_one_iff.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.valuation_const_lt_one_iff c).2 l))
theorem ev_smul_of_mem_invariants (a : f ∈ T.fixedPoints A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.ev_smul_action γ f x)
theorem chart_smul (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (l : γ ∈ m.Γ) : IsGoodPoint4 m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (ev_smul_of_mem_invariants (m.mem_invariants_of_mem_A (monomial_mem3 G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using ev_rho γ⁻¹ x f), fun b =>
      (congrArg τ (m.z_mem_invariants _ _ (inv_mem l))).trans ((ev_smul_of_mem_invariants (m.z_mem_invariants (I b)) l x).symm ▸ c.2.2.2 b)⟩

end PureShimura2.hwLe
