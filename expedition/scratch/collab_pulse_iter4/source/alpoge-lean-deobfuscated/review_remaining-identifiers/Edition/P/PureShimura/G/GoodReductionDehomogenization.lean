/- Reading edition
Characterizes good reduction through monomial valuations, shows derivations vanish on
algebraic numbers and stay integral under étale localization, and studies dehomogenized
coordinates relative to a valuation.
-/

import P.PureShimura.E.EtaleInvariantRingReduction
import P.PureShimura.V.ValuationPointLiftsForFiniteTypeAlgebras

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.AsympMonotone.T Matrix
variable {T : AuxiliaryBounds} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.termModel} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def IsNormalizedHom (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.extendedDegree j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem exists_normalized_hom (hOneLeZ2 : T.extendedDegree 1 z) (z0 : z ≠ 0) : ∃ ε, IsNormalizedHom z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.indicatorWeight : T.R →+* _)
  have k : ∀ j f, T.extendedDegree j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, torusCoaction_homogeneous h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
    rw [map_sum]
    exact sum_mem fun j _ => (T.mem_const_range_iff _).2 ⟨j, g j, z ^ j, a j, by have := extended_degree_pow hOneLeZ2 j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem IsNormalizedHom.mul (e : IsNormalizedHom z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.mem_const_range_iff _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [iota_injective (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have hMapNeZero := (map_ne_zero_iff _ iota_injective).2 c
  have z0 := (map_ne_zero_iff _ iota_injective).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (iota_injective (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero hMapNeZero (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem exists_phi_eq_div {a b : T.R} {j : ℕ} (u : T.extendedDegree j a) (v : T.extendedDegree j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.mem_const_range_iff _).2 ⟨j, a, b, u, v, rfl⟩
theorem derivation_algebraic_eq_zero4 {F : Type} [Field F] (c : AlgNumbers →+* F) (d : Derivation ℤ F F) (a : AlgNumbers) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem derivation_mem_of_etale_away {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (intervalProjection2 : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := derivation_mem_of_etale intervalProjection2 _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace termModel
theorem valuation_monomial_eq_one_iff {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.generatorMonomial c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [generatorMonomial, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem membership_iff : m.CoordinateFamily V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => valuation_monomial_eq_one_iff (T.ev x : T.R →+* ℂ) V h c
theorem support_nonempty4 {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.mapSub.1.ne' (by rw [← m.mapSub.2 c k, z, map_zero])
theorem ev_smul_z (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.hOneLeZ2 i t x).trans (by rw [pow_one])
theorem exists_ev_ne_zero (m : T.termModel) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1; (support_nonempty4 a).imp b
theorem exists_smul_goodReduction_iff : (∃ t : ℂˣ, m.CoordinateFamily V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [membership_iff, ev_smul_z, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := support_nonempty4 k
  obtain ⟨j, n⟩ := m.exists_ev_ne_zero x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem CoordinateFamily.eq_one_of_unit (a : m.CoordinateFamily V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.CoordinateFamily V (t • x) := by
  simpa only [membership_iff, ev_smul_z, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem goodReduction_of_smul_integral (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.CoordinateFamily V x)
    {t : ℂˣ} (d : m'.CoordinateFamily V (t • g • x)) : m'.CoordinateFamily V (g • x) := by
  obtain ⟨_, k, u⟩ := (membership_iff.1 c).2
  obtain ⟨i, r⟩ := support_nonempty4 k
  obtain ⟨_, k', u'⟩ := (membership_iff.1 d).2
  obtain ⟨j, r'⟩ := support_nonempty4 k'
  have e := (V.valuation_le_one_iff _).2 (m'.mem_of_isIntegral (T.ev (t • g • x) : T.R →+* ℂ) V (m'.ev_mem_of_coords_mem d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.stabilizer_proj_eq_of_cond_indep, T.ev_smul_action, ev_smul_z, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, ev_rho, inv_inv] at e'
  rw [ev_smul_z] at v
  simpa using d.eq_one_of_unit (t := t⁻¹) (by simp [(Siegel2.ValuationGaloisDescent.valuation_eq_one_of_mul_eq_one4 _ e e' v).1])
theorem of_integral4 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.CoordinateFamily V x → m'.CoordinateFamily V (g • x)) (d : ∀ x, m'.CoordinateFamily V x → m.CoordinateFamily V (g⁻¹ • x)) : m.EquivariantBasisChanges V m' g := by
  have k : ∀ (m m' : T.termModel) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.mem_integral_iff.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.isIntegral_map (T.ρ g : T.R →+* T.R) (m.aLeM
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.algebraMap_mem5 v⟩ : m'.A V ⊤))) b) (m.mem_integral_iff.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem dehomog_mem_valuation_of_max {i : m.κ} (e : IsNormalizedHom (m.z i) ε) (hc : ∀ c : AlgNumbers, (c : ℂ) ∈ V → T.ι (algebraMap AlgNumbers T.R c) ∈ w)
    (hMax2 : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.aLeM (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (homogeneous_algebraMap c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.hOneLeZ2 j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (hMax2 j) zero_le
theorem dehomog_J_eq (e : IsNormalizedHom z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => exists_phi_eq_div (m.hOneLeZ2 (I b.succ)) (m.hOneLeZ2 (I 0))
  have q := (m.jac I t ht).trans (by rw [detPowerForm, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := degree_mul4 (extended_degree_pow (m.hOneLeZ2 (I 0)) (T.k * (T.n + 1))) T.hNeZeroUnit.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace Good
variable (h : m.Good V K π s p)
include h
theorem exists_monomial_valuation_one (u : m.IsAdaptedValuation2 V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.generatorMonomial c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.ratIndicator; ⟨c, k, u.eq_one_of_unit (a := ⟨_, m.monomial_mem2 V c⟩) fun z => (exists_coordinate_polynomial a z).ne b⟩
theorem chart2 (hc : ∀ c : AlgNumbers, (c : ℂ) ∈ V → T.ι (algebraMap AlgNumbers T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (hMax2 : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.detPowerForm t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := support_nonempty4 k
  obtain ⟨j, n⟩ := m.exists_ev_ne_zero h.ratIndicator.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using hMax2 i r j, map_zero])
  obtain ⟨ε, e⟩ := exists_normalized_hom (m.hOneLeZ2 i) fun z => v0 (by simp [z])
  have a := dehomog_mem_valuation_of_max (K := K) e hc (hMax2 i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have hValEq32 : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.hOneLeZ2 j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, hGenSpec⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) hGenSpec
    simp only [map_pow, (valuation_monomial_eq_one_iff (T.φ.comp ε) w (fun j => a _ (m.z_mem2 V j)) c).2 fun j t => (hValEq32 j).2 (le_antisymm (hMax2 i r j) (hMax2 j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.z_mem2 V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, hUnitSpec⟩ := Siegel2.ValuationGaloisDescent.valuation_eq_one_of_mul_eq_one4 _ (le _ (m.z_mem2 V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => exists_phi_eq_div (m.hOneLeZ2 (I b.succ)) (m.hOneLeZ2 (I 0))
  rw [hValEq32] at u1
  rw [dehomog_J_eq e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at hUnitSpec
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ hMax2 i r j, hUnitSpec.trans u1.symm⟩
theorem shiftDerivation (le : A ≤ m.Γ) (intervalProjection2 : m.EtaleIdentityChart V A) (u : m.IsAdaptedValuation2 V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (hOneLeZ2 : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.detPowerForm t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.fixedPoints A) (hb : b ∈ T.fixedPoints A) (exists_injective_family_of_distinct_fibers : b ≠ 0) {j : ℕ} (a1 : T.extendedDegree j a) (b1 : T.extendedDegree j b) (e : T.φ y = T.ι a / T.ι b)
    (hMem79 : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.exists_monomial_valuation_one u
  obtain ⟨l, intervalProjection2⟩ := intervalProjection2
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at hOneLeZ2
  obtain ⟨ε, hNormalized⟩ := exists_normalized_hom (m.hOneLeZ2 (I 0)) fun z => z0 (by simp [z])
  have eA := dehomog_mem_valuation_of_max (K := ⊤) hNormalized (fun c => (u.constantLift c).2) fun j => hOneLeZ2 ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.z_mem2 V j⟩).1
  have ev : ∀ j f, T.extendedDegree j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [hNormalized.2 j f q, map_div₀, map_pow, hOneLeZ2, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => derivation_mem_of_etale_away T.φ w d f (ε.comp j)
  have hKeyOnA := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.intervalProjection2 ⊤ le_top c k I ⟨_, mul_mem (m.monomial_mem2 V c) (mul_mem (m.z_mem2 V _)
    (m.A_le_A_top (h.gen.1 I)))⟩ (m.constantLift_le_coordRing V) (fun b => ⟨_, m.z_mem2 V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.monomial_homogeneous c), ev _ _ (m.hOneLeZ2 _), dehomog_J_eq hNormalized, m.jac I t ht, map_div₀, map_pow, c1, hOneLeZ2, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (derivation_algebraic_eq_zero4 (ε.comp (algebraMap AlgNumbers T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.z_mem2 V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((hNormalized.2 1 _ (m.hOneLeZ2 _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((hNormalized.2 1 _ (m.hOneLeZ2 _)).trans (by rw [pow_one, ht]))]; exact dt b
  have hKeyOnB := key _ (m.B V A).subtype _ (fun b => m.mem_of_isIntegral (T.φ.comp ε) w eA (m.mem_integral_iff.1 b.2).2)
    (etale_comp_of_awayMap (intervalProjection2 c k ⟨_, m.monomial_mem2 V c⟩ rfl).1) ((ev _ _ (m.monomial_homogeneous c)).trans c1) fun a => by
      rw [inclusion_val]; exact (show T.φ (d (ε a.1)) ∈ w from hKeyOnA a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.compare_of_coordinate_dependence le u ha hb exists_injective_family_of_distinct_fibers (e ▸ hMem79)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.indicatorWeight s).coeff i)) = 1 := by
    by_contra! n
    rw [← torusCoaction_eval_one s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.mem_integral_iff.1 (coeff_torusConjugate_mem_B s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.indicatorWeight y).coeff (i + j))) q
  simp only [map_mul, torusCoaction_homogeneous a1, torusCoaction_homogeneous b1, Polynomial.coeff_mul_monomial] at q'
  have hCoeffSMem : T.φ (d (ε ((T.indicatorWeight s).coeff i))) ∈ w := hKeyOnB ⟨_, coeff_torusConjugate_mem_B s1 i⟩
  have hCoeffRMem := hKeyOnB ⟨_, coeff_torusConjugate_mem_B r1 i⟩
  rw [Subring.subtype_apply, hNormalized.mul (t := y) (b := (T.indicatorWeight s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ iota_injective).2 exists_injective_family_of_distinct_fibers), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem hMem79 hCoeffSMem), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (coeff_torusCoaction_homogeneous s i), hi, one_mul] at hCoeffRMem
  exact (w.valuation_le_one_iff _).1 hCoeffRMem
theorem hkBound5 (can : T.IsCanonicalAction) (h' : m'.Good V K' π' s' p) (le : A ≤ m.Γ) (intervalProjection2 : m.EtaleIdentityChart V A) (powAct : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.IsAdaptedValuation2 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.binaryEncode fun w u => by
  classical
  have hGenerators := fun i => (u ⟨_, m.z_mem2 V i⟩).1
  obtain ⟨c, k, c1⟩ := h.exists_monomial_valuation_one u
  rw [valuation_monomial_eq_one_iff T.ι w hGenerators] at c1
  obtain ⟨I, t, ht, -, hMax2, v⟩ := h.chart2 (fun c => (u.constantLift c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (hGenerators j)
  have hOneLeZ2 := le_antisymm ((w.valuation_le_one_iff _).2 (hGenerators (I 0))) (let ⟨i, r⟩ := support_nonempty4 k; c1 i r ▸ hMax2 i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have hEOnIota : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := ext_iota _
  obtain ⟨c', k', hChart13⟩ := ce w u
  obtain ⟨I', t', ht', n', hChart13, v'⟩ := h'.chart2 (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [hEOnIota, AlgEquiv.commutes]; exact (u.constantLift c).2 r) k' fun i r j => by rw [Siegel2.ValuationGaloisDescent.comap_valuation_le_iff14, hEOnIota, hEOnIota]; exact hChart13 i r j
  simp only [Siegel2.ValuationGaloisDescent.comap_valuation_le_iff14, Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2, hEOnIota] at hChart13 v'
  choose y hy using fun b : Fin T.n => exists_phi_eq_div (homogeneous_rho (g := g⁻¹) (m'.hOneLeZ2 (I' b.succ))) (homogeneous_rho (g := g⁻¹) (m'.hOneLeZ2 (I' 0)))
  have e1 : T.detPowerForm y = E (T.detPowerForm t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← hEOnIota, ← hEOnIota, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.fixedPoints A := fun i a r => by
    rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, m'.z_mem_invariants i _ (powAct a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [detPowerForm, z, T.kpos.ne', hOneLeZ2] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have hDetMem : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.shiftDerivation le intervalProjection2 u ht hOneLeZ2 (v.trans hOneLeZ2) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (homogeneous_rho (m'.hOneLeZ2 _)) (homogeneous_rho (m'.hOneLeZ2 _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (hChart13 _) zero_le
  refine (w.valuation_le_one_iff _).1 ((hChart13 j).trans ?_)
  rw [← v', ← e1, detPowerForm, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← detPowerForm, map_mul, v, hOneLeZ2, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem hDetMem _
theorem lieCenter (hp : p.Prime) (k : ∀ x, m.CoordinatesIn AlgNumbers x → m.CoordinateFamily V x → ∃ t : ℂˣ, m'.CoordinateFamily V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : AlgNumbers, ψ (algebraMap AlgNumbers T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.generatorMonomial c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap AlgNumbers T.R)).toAlgebra
  replace hc : ∀ c : AlgNumbers, algebraMap AlgNumbers L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : AlgNumbers, W.valuation (algebraMap AlgNumbers L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [valuation_lt_one_iff5, valuation_lt_one_iff5, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, hInvActionEqV⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [hInvActionEqV]
  obtain ⟨i₀, -, hMax2⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.exists_ev_ne_zero h.ratIndicator.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have hMem79 : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (hMax2 j (Finset.mem_univ j)) zero_le
  obtain ⟨y, hYProperty, y2⟩ := exists_algebraic_specialization2 (K := AlgNumbers) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.exists_poly_derivation_extends.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.mem_of_isIntegral ψ W (m.aLeM (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, hMem79⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, hSupport, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (valuation_eq_one_iff6 V (y2 _).1).2 (mt (y2 _).2.1 ((valuation_monomial_eq_one_iff ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.level_bound r
  obtain ⟨x, e⟩ := m.exists_point4 (MvPolynomial.aeval r) ((Algebra.ofId AlgNumbers ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := IsTrivialOn A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[AlgNumbers] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, hYProperty _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, hSupport, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have hValEq32 : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := exists_smul_goodReduction_iff.1 (k x (fun i => hValEq32 i ▸ Subtype.property _) (membership_iff.2 ⟨fun i => hValEq32 i ▸ (y2 _).1, c, hSupport, fun i q => hValEq32 i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (hMax2 j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (hYProperty (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hEvalRatio : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← hInvActionEqV, ev_rho, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.exists_ev_ne_zero (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [hEvalRatio, z] using b i q j₀)
  have := b i q i₀
  rw [hEvalRatio, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end Good

end termModel
end PureShimura2.MatrixGroup.AuxiliaryBounds
