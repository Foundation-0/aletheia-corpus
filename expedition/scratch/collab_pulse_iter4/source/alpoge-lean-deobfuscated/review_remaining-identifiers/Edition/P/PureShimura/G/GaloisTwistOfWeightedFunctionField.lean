/- Reading edition
Shows that a field automorphism compatible with a point correspondence induces a unique
ring endomorphism of the weighted function field, respecting sums, products, algebraic
constants, and the twisted generators.
-/

import P.PureShimura.W.WeightedCoordinateModelAssembly
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.FrobeniusNorm.W
namespace WeightedMaximum
open MvPolynomial Set Function PureShimura2.DerivationTools PureShimura2.MatrixGroup Matrix
open Siegel2 (NonzeroScalarProportional)
variable {a : gramBoundConstant} {k j w e N : ℕ} {f g f' g' : a.H} {S : WeightedMaximum a k} {x x' z z' : S.F} {κ : Type} [Fintype κ] {θ : κ → a.H} {v : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {σ : ℂ ≃+* ℂ} {Λ : ℕ → Subgroup a.G} {ℛ : ℕ → a.Y → a.Y → Prop}

theorem thetaProducts_sqLeCube {𝒯} (b : a.IsFreeSeparatingTheta Γ w θ 𝒯) (u : ∀ i, S.isWeightedLift w (v i) (θ i)) (hk : k = w * (e + 1)) {χ} (hχ : ∀ c, c ∈ χ ↔
    c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l) [Fintype (Fin (e + 1) → κ)] :
    WeightedCoordinateModel (fun I : Fin (e + 1) → κ => ∏ l, θ (I l)) (fun I => ∏ l, v (I l)) Γ (Fintype.card κ + 1) χ := by
  classical
  have cn : ∀ i l, ∏ r : Fin (e + 1), θ (Fin.cons (α := fun _ => κ) i (fun _ => l) r) = θ i * θ l ^ e := fun i l => by
    simp [Fin.prod_univ_succ]
  refine ⟨fun I => ?_, ⟨b.op.1, b.idx⟩, fun I γ m => ?_, fun j f m => ?_, b.free, b.hOrderAux, fun y => ?_,
    ⟨Nat.succ_pos _, fun c m => ((hχ c).1 m).1⟩, fun y => ?_, fun x ⟨c, m, n⟩ r => ?_⟩
  · rw [isWeightedLift, map_prod, Finset.prod_congr rfl fun l _ => u (I l), mul_one, congrArg (S.ω ^ ·) hk]
    simp [Finset.prod_mul_distrib, pow_mul]
  · exact Eq.trans (by simp [hk, Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun l _ => automorphic_of_expansion b.toExpansionTermIndex (I l) γ m)
  · obtain ⟨P, p, rfl⟩ := (b.full (j * (e + 1)) f).1 (by convert m using 1; rw [hk]; ring)
    exact (hVertical p).imp fun Q q => ⟨q.1, (q.2 _ θ).symm⟩
  · obtain ⟨I, n⟩ := b.wz y
    rw [map_mul, mul_ne_zero_iff] at n
    have z : θ (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
    choose t ht using S.embed2 b.toExpansionTermIndex z
    refine ⟨fun i => Fin.cons (I i) fun _ => I 0, by simp [cn, n.1, -map_prod], ?_⟩
    rw [show a.firstJetDet _ = (θ (I 0) ^ e) ^ (a.n + 1) * a.firstJetDet (θ ∘ I) from S.inj (by
      rw [S.wronskian_eq_pow_mul (u := fun i => t (I i)) (by simp [cn, z]) fun i => by simp only [Function.comp_apply, cn, map_mul, ← ht (I i), mul_assoc],
        map_mul, S.wronskian_eq_pow_mul (f := θ ∘ I) z fun i => ht (I i)]
      simp only [Function.comp_apply, cn, map_mul, map_pow]
      ring)]
    simp [n.1, n.2]
  · obtain ⟨A, m, n⟩ := b.model.ratIndicator y trivial
    obtain ⟨l, n'⟩ := ne_iff.1 (b.model.ne y trivial)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (A.card_le_univ.trans (Nat.le_add_right _ 1))
    refine ⟨∑ i ∈ A, Finsupp.single (fun _ => i) 1 + Finsupp.single (fun _ => l) r, (hχ _).2
      ⟨by simp [hr], A, m, fun i h => ⟨fun _ => i, Finsupp.mem_support_iff.2 fun z => ?_, 0, rfl⟩⟩, fun I h => ?_⟩
    · rw [Finsupp.add_apply, Nat.add_eq_zero_iff, Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at z
      simpa using z.1 i h
    obtain h | h := Finset.mem_union.1 (Finsupp.support_add h)
    · obtain ⟨i, h, h'⟩ := Finsupp.mem_support_finsetSum _ h
      simpa [Finset.mem_singleton.1 (Finsupp.support_single_subset h')] using Finset.prod_ne_zero_iff.1 n i h
    · simpa [Finset.mem_singleton.1 (Finsupp.support_single_subset h)] using n'
  obtain ⟨d, A, m, q⟩ := (hχ c).1 m
  obtain ⟨I, h⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 from fun z => by simp [z] at d)
  have hp : ∀ α : Fin (e + 1) → Fin (e + 1) → κ, (∏ i, MvPolynomial.X (α i) : MvPolynomial _ ℂ).IsHomogeneous (e + 1) :=
    fun α => by simpa using IsHomogeneous.prod .univ (fun i => MvPolynomial.X (α i)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _
  have hProdXEqOfProdThetaEq : ∀ α β : Fin (e + 1) → Fin (e + 1) → κ, ∏ i, ∏ l, θ (α i l) = ∏ i, ∏ l, θ (β i l) → ∏ i, x (α i) = ∏ i, x (β i) :=
    fun α β t => by simpa [sub_eq_zero] using r _ _ ((hp α).sub (hp β)) (by simpa [sub_eq_zero] using t)
  have x0 := pow_ne_zero e (Finset.prod_ne_zero_iff.1 ((hProdXEqOfProdThetaEq (fun i _ => I i) (fun _ => I) Finset.prod_comm).trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => n I h)) 0 (Finset.mem_univ _))
  have r2 : ∀ J, ∏ i, x (Fin.cons (J i) fun _ => I 0) = x J * x (fun _ => I 0) ^ e := fun J =>
    (hProdXEqOfProdThetaEq _ (Fin.cons J fun _ _ => I 0) (by
      rw [Fin.prod_univ_succ (fun i => ∏ l, θ (Fin.cons (α := fun _ => Fin (e + 1) → κ) J (fun _ _ => I 0) i l))]
      simp [cn, Finset.prod_mul_distrib, ← pow_mul, mul_comm])).trans (by simp [Fin.prod_univ_succ])
  have x1 := fun J (t : J ∈ c.support) i => Finset.prod_ne_zero_iff.1 ((r2 J).trans_ne (mul_ne_zero (n J t) x0)) i
    (Finset.mem_univ _)
  obtain ⟨y, -, s, s0, t⟩ := b.model.image (fun i => x (Fin.cons i fun _ => I 0)) (ne_iff.2 ⟨_, x1 I h 0⟩)
    ⟨A, m, Finset.prod_ne_zero_iff.2 fun l t => by
      obtain ⟨J, t', i, rfl⟩ := q l t
      exact x1 J t' i⟩ fun j P p t => (aeval_rename _ _ _).symm.trans (r j _ p.rename_isHomogeneous (by
      rw [aeval_rename, comp_def]
      simp only [cn]
      rw [aeval_mul_const_of_homogeneous p, eq_zero_of_ev_eq_zero fun y => (comp_aeval_apply θ (a.ev y) P).trans (t y trivial), zero_mul]))
  refine ⟨(Units.mk0 _ (div_ne_zero (pow_ne_zero (e + 1) s0) x0), y), fun J => mul_right_cancel₀ x0 ?_⟩
  rw [← r2, Finset.prod_congr rfl fun i _ => congrFun t (J i), pow_one, mul_assoc]
  exact Eq.trans (by simp [Finset.prod_mul_distrib, mul_comm]) (congrArg _ (div_mul_cancel₀ _ x0).symm)

def HasProportionalTwistedEval (σ : ℂ ≃+* ℂ) (ℛ : a.Y → a.Y → Prop) (f g f' g' : a.H) : Prop :=
  ∀ y y', ℛ y y' → ∃ c, c ≠ 0 ∧ a.ev y' f' = c * σ (a.ev y f) ∧ a.ev y' g' = c * σ (a.ev y g)
def UniformPowerComparison (σ : ℂ ≃+* ℂ) (ℛ : ℕ → a.Y → a.Y → Prop) (x x' : S.F) : Prop := ∃ N, 0 < N ∧ ∃ f g f' g', g ≠ 0 ∧ g' ≠ 0 ∧
  S.ψ x * S.ι g = S.ι f ∧ S.ψ x' * S.ι g' = S.ι f' ∧ HasProportionalTwistedEval σ (ℛ N) f g f' g'
theorem eq_symm_mul_of_eq {c s t : ℂ} (n : c ≠ 0) (h : s = c * σ t) : t = σ.symm c⁻¹ * σ.symm s := by
  rw [← map_mul, h, inv_mul_cancel_left₀ n, σ.symm_apply_apply]
theorem UniformPowerComparison.symm (h : UniformPowerComparison σ ℛ x x') : UniformPowerComparison σ.symm (fun N => flip (ℛ N)) x' x :=
  let ⟨N, n, f, g, f', g', p, q, r, s, t⟩ := h
  ⟨N, n, f', g', f, g, q, p, s, r, fun y' y u => (t y y' u).elim fun c u => ⟨_, by simp [u.1], eq_symm_mul_of_eq u.1 u.2.1, eq_symm_mul_of_eq u.1 u.2.2⟩⟩
theorem galois_map_mem_algebraic (σ : ℂ ≃+* ℂ) {c : ℂ} (h : c ∈ AlgNumbers) : σ c ∈ AlgNumbers :=
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem algebraic_constants_compatible (c : AlgNumbers) : UniformPowerComparison (S := S) σ ℛ (algebraMap AlgNumbers _ c) (algebraMap AlgNumbers _ ⟨_, galois_map_mem_algebraic σ c.2⟩) :=
  ⟨1, one_pos, _, 1, _, 1, one_ne_zero, one_ne_zero, by simpa [isWeightedLift] using (S.weighted_algebraMap c).symm,
    by simpa [isWeightedLift] using (S.weighted_algebraMap ⟨_, galois_map_mem_algebraic σ c.2⟩).symm, fun _ _ _ => ⟨1, one_ne_zero, by simp, by simp⟩⟩
variable (m : a.CombinedMaskIndex σ Λ ℛ)
include m
theorem symm_relation_data : a.CombinedMaskIndex σ.symm Λ fun N => flip (ℛ N) := ⟨m.cof, fun N n => ⟨(m.tot N n).2.1, (m.tot N n).1, fun y' y u =>
  ((m.tot N n).2.2 y y' u).imp_left Iff.symm⟩, fun N n => by
    obtain ⟨w, r, θ, B, b, d, p⟩ := m.lin N n
    refine ⟨w, r, θ, σ.symm.toRingHom.mapMatrix B⁻¹, b, by rw [← RingHom.map_det]; simp [d], fun y' y u => ?_⟩
    obtain ⟨c, c0, t⟩ := p y y' u
    refine ⟨σ.symm c⁻¹, by simp [c0], _root_.funext fun i => eq_symm_mul_of_eq c0 ?_⟩
    have := congrFun (congrArg (B⁻¹ *ᵥ ·) t) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, mulVec_smul] at this
    simpa [mulVec, dotProduct] using this⟩
theorem compatible_second_relation (h : UniformPowerComparison σ ℛ x x') (n : 0 < N) (p : S.ψ x * S.ι g = S.ι f) (t : HasProportionalTwistedEval σ (ℛ N) f g f' g') :
    S.ψ x' * S.ι g' = S.ι f' := by
  obtain ⟨L, l, f₁, g₁, f₂, g₂, -, q, r, s, t'⟩ := h
  have e : f₁ * g = f * g₁ := S.inj (by rw [map_mul, map_mul, ← p, ← r]; ring)
  refine mul_right_cancel₀ (S.discriminant_ne_zero_of_adjoint q) ?_
  rw [mul_right_comm, s, ← map_mul, ← map_mul]
  refine congrArg _ (sub_eq_zero.1 (eq_zero_of_ev_eq_zero fun y' => ?_))
  obtain ⟨y, u⟩ := (m.tot _ (mul_pos n l)).2.1 y'
  replace u := ((m.tot _ (mul_pos n l)).2.2 y y' u).2
  obtain ⟨c, -, c1, c2⟩ := t y y' (u _ (dvd_mul_right _ _))
  obtain ⟨d, -, d1, d2⟩ := t' y y' (u _ (dvd_mul_left _ _))
  have := congrArg (fun f => σ (a.ev y f)) e
  simp only [map_mul, map_sub, c1, c2, d1, d2] at this ⊢
  linear_combination c * d * this
theorem comparison_unique2 (h : UniformPowerComparison σ ℛ x x') (h' : UniformPowerComparison σ ℛ x z') : x' = z' :=
  let ⟨_, n, _, _, _, _, _, q, r, s, t⟩ := h'
  S.ψ.injective (mul_right_cancel₀ (S.discriminant_ne_zero_of_adjoint q) ((compatible_second_relation m h n r t).trans s.symm))
theorem compatible_add_mul (h : UniformPowerComparison σ ℛ x x') (h' : UniformPowerComparison σ ℛ z z') : UniformPowerComparison σ ℛ (x + z) (x' + z') ∧ UniformPowerComparison σ ℛ (x * z) (x' * z') := by
  obtain ⟨N, n, f, g, f', g', p, q, r, s, t⟩ := h
  obtain ⟨L, l, f₁, g₁, f₂, g₂, p', q', r', s', t'⟩ := h'
  refine ⟨⟨_, mul_pos n l, f * g₁ + g * f₁, _, f' * g₂ + g' * f₂, _, mul_ne_zero p p', mul_ne_zero q q', ?_, ?_, ?_⟩,
    ⟨_, mul_pos n l, f * f₁, _, f' * f₂, _, mul_ne_zero p p', mul_ne_zero q q', ?_, ?_, ?_⟩⟩
  all_goals first
    | intro y y' u
      replace u := ((m.tot _ (mul_pos n l)).2.2 y y' u).2
      obtain ⟨c, c0, c1, c2⟩ := t y y' (u _ (dvd_mul_right _ _))
      obtain ⟨d, d0, d1, d2⟩ := t' y y' (u _ (dvd_mul_left _ _))
      refine ⟨c * d, mul_ne_zero c0 d0, ?_, ?_⟩ <;> simp only [map_mul, map_add, c1, c2, d1, d2] <;> ring
    | simp only [map_mul, map_add, ← r, ← s, ← r', ← s']
      ring
theorem exists_supported_translate_relation (n : 0 < N) (u : a.HasAutomorphyWeight (Λ N) w f) (u' : a.HasAutomorphyWeight (Λ N) w g) : ∃ l w' f' g', Λ N ∈ a.Op ∧ a.HasAutomorphyWeight (Λ N) w' f' ∧
    a.HasAutomorphyWeight (Λ N) w' g' ∧ HasProportionalTwistedEval σ (ℛ N) (f * g ^ l) (g * g ^ l) f' g' := by
  obtain ⟨l, r, θ, B, b, -, p⟩ := m.lin N n
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have q : ∀ f, a.HasAutomorphyWeight (Λ N) w f → ∃ f', a.HasAutomorphyWeight (Λ N) ((l + 1) * w) f' ∧ ∀ y y' (c : ℂ), (B *ᵥ fun i => a.ev y' (θ i)) =
      c • (fun i => σ (a.ev y (θ i))) → a.ev y' f' = c ^ w * σ (a.ev y (f * g ^ l)) := fun f u => by
    obtain ⟨P, p1, p2⟩ := (b.full w (f * g ^ l)).1 (by convert homogeneousCoefficients_mul u (homogeneousCoefficients_pow u' l) using 1; ring)
    refine ⟨_, automorphic_aeval_homogeneous (θ := fun i => ∑ t, B i t • θ t) (fun i γ h => by
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, automorphic_of_expansion b _ γ h]) (p1.map σ.toRingHom), fun y y' c h => ?_⟩
    rw [p2, comp_aeval_apply, comp_aeval_apply, show σ (aeval _ P) = aeval _ (map σ.toRingHom P) from map_eval σ.toRingHom _ P,
      mul_comm, ← aeval_mul_const_of_homogeneous (p1.map _)]
    exact congrArg (aeval · _) (_root_.funext fun i => by simpa [mulVec, dotProduct, mul_comm c] using congrFun h i)
  obtain ⟨f', a1, a2⟩ := q f u
  obtain ⟨g', hGPrimeSpec, hGPrimeRelation⟩ := q g u'
  exact ⟨l, _, f', g', b.op.1, a1, hGPrimeSpec, fun y y' h => (p y y' h).elim fun c h =>
    ⟨_, pow_ne_zero w h.1, a2 y y' c h.2, hGPrimeRelation y y' c h.2⟩⟩
theorem exists_compatible_image (x : S.F) : ∃ x', UniformPowerComparison σ ℛ x x' := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨N, n, l⟩ := m.cof A u.1.1
  obtain ⟨l, w', f', g', o, a1, a2, t⟩ := exists_supported_translate_relation m n (homogeneousCoefficients_of_le u.2.1 l) (homogeneousCoefficients_of_le u.1.2.1 l)
  have hMulPowNeZero := mul_ne_zero u.1.2.2 (pow_ne_zero l u.1.2.2)
  have g1 : g' ≠ 0 := fun z => hMulPowNeZero (eq_zero_of_ev_eq_zero fun y => ((m.tot N n).1 y).elim fun y' r => (t y y' r).elim fun c h => by
    simpa [z, h.1, -map_mul] using h.2.2)
  refine ((S.mem (S.ι f' / S.ι g')).2 ⟨_, w', f', g', ⟨⟨o, a2, g1⟩, a1, fun y' h => ?_⟩, div_mul_cancel₀ _ (S.discriminant_ne_zero_of_adjoint g1)⟩).imp
    fun x' h => ⟨N, n, _, _, f', g', hMulPowNeZero, g1, by rw [map_mul, map_mul, ← e, mul_assoc], by rw [h, div_mul_cancel₀ _ (S.discriminant_ne_zero_of_adjoint g1)], t⟩
  obtain ⟨y, r⟩ := (m.tot N n).2.1 y'
  obtain ⟨c, c0, c1, c2⟩ := t y y' r
  rw [c1, c2, mul_div_mul_left _ _ c0, ← map_div₀]
  exact galois_map_mem_algebraic σ ((u.mul (descent_self ⟨u.1.1, homogeneousCoefficients_pow u.1.2.1 l, pow_ne_zero l u.1.2.2⟩)).2.2 y (((m.tot N n).2.2 y y' r).1.2 h))
theorem exists_compatible_ringHom : ∃ π : S.F →+* S.F, ∀ x, UniformPowerComparison σ ℛ x (π x) := by
  choose π p using exists_compatible_image (S := S) m
  exact ⟨.mk' ⟨⟨π, comparison_unique2 m (p 1) ⟨1, one_pos, 1, 1, 1, 1, one_ne_zero, one_ne_zero, by simp, by simp,
    fun _ _ _ => ⟨1, by simp⟩⟩⟩, fun x z => comparison_unique2 m (p _) (compatible_add_mul m (p x) (p z)).2⟩
    fun x z => comparison_unique2 m (p _) (compatible_add_mul m (p x) (p z)).1, p⟩
variable {χ : Finset (κ →₀ ℕ)} (b : WeightedCoordinateModel θ v Γ e χ) (p : ∀ x, UniformPowerComparison σ ℛ x (π x)) (fx : ∀ i, π (v i) * S.base_scale_input π ^ k = v i)
include b p fx
omit m p in
theorem twisted_map_fixes_generator (i : κ) : slotDegree π (b.re i).toMonomial.1 = (b.re i).toMonomial.1 := (twistMap_monomial _ _ _ 1).trans (congrArg _ (by rw [pow_one, fx]))
theorem diagonal_equalizer_stable : ∀ P ∈ S.R, slotDegree π P ∈ S.R := fun P u => by
  let ψ : S.T.R →+* Polynomial S.F := (slotDegree π).comp S.R.val.toRingHom
  exact mem_of_isIntegral5 ((b.hFinMod.isIntegral_over_A_top ⟨P, u⟩).map_of_comp_eq ((ψ.comp (b.hFinMod.A ⊤ ⊤).subtype).codRestrict S.R fun y => b.hFinMod.aLeM
    (S := S.R.toSubring.comap ψ) (fun c _ => (congrArg (· ∈ S.R) ((slotDegree_algebraMap c).trans (congrArg _
      (comparison_unique2 m (p _) (algebraic_constants_compatible c))))).mpr (S.R.algebraMap_mem _)) (fun i => (congrArg (· ∈ S.R) (twisted_map_fixes_generator b fx i)).mpr (b.re i).toMonomial.2)
      y.2) ψ rfl)
theorem modularAction {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = slotDegree π P.1) (n : 0 < N) (l : Λ N ≤ Γ) {y y' : S.X} (r : ℛ N y.2 y'.2) {c : ℂ}
    (q : ∀ i, a.ev y'.2 (θ i) = c * σ (a.ev y.2 (θ i))) (s : c * y'.1.1 = σ y.1.1) (f : S.R) (u : ∀ γ ∈ Λ N, S.liftedEquations2 γ f = f) :
    ev y' (Φ f) = σ (ev y f) := by
  rw [eq_sum_range_shear f, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨I, z, -⟩ := b.wz y.2
  have z0 : θ (I 0) ≠ 0 := fun t => z (by rw [t, map_zero])
  have r1 := (mul_one k ▸ b.re (I 0) :).pow j
  obtain ⟨l, -, f', g', -, -, -, t⟩ := exists_supported_translate_relation m n (coefficient_modular_of_invariant u j) (homogeneousCoefficients_pow (mul_one k ▸ homogeneousCoefficients_of_le (b.coordForm (I 0)) l :) j)
  have e1 := compatible_second_relation m (p (f.1.coeff j / v (I 0) ^ j)) n (by
    rw [map_mul, map_mul, ← mul_assoc, (weighted_coeff f j).isBetweenAt_of_affine r1 (pow_ne_zero _ z0)]) t
  have e2 := (h (weighted_coeff f j).toMonomial).trans (twistMap_monomial _ _ _ j)
  have r2 := weighted_coeff (Φ (weighted_coeff f j).toMonomial) j
  rw [e2, Polynomial.coeff_monomial_same] at r2
  obtain ⟨d, d0, d1, d2⟩ := t _ _ r
  have hEvalCoeffEq := congrArg (a.ev y'.2) (S.inj (show S.ι ((S.r (Φ (weighted_coeff f j).toMonomial)).coeff j * g') = S.ι (f' * θ (I 0) ^ j) by
    have hMappedCoeffMulPow : π (f.1.coeff j) * (S.base_scale_input π ^ k) ^ j = π (f.1.coeff j / v (I 0) ^ j) * v (I 0) ^ j := by
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero π).2 (mt r1.z.2 (pow_ne_zero _ z0))), map_pow, mul_assoc,
        ← mul_pow, mul_comm (S.base_scale_input π ^ k), fx]
    rw [map_mul, map_mul, ← e1, r1, r2, hMappedCoeffMulPow, map_mul]
    ring))
  rw [ev_monomial3 r2 e2, ev_monomial3 (weighted_coeff f j) rfl, map_mul, map_pow, ← s]
  refine mul_right_cancel₀ (d2.trans_ne (mul_ne_zero d0 (by simp [z]))) ?_
  rw [mul_right_comm, ← map_mul, hEvalCoeffEq]
  simp only [map_mul, map_pow, d1, d2, q]
  ring
end WeightedMaximum

theorem bigraded_power_criterion : ExistsFieldConstruction := fun a k c => by
  classical
  obtain ⟨S⟩ := nonempty_weighted_data c
  refine ⟨S.T, rfl, ⟨⟨.refl _, .refl _, fun _ _ _ => rfl, fun γ y => ⟨S.modular_uniform_below_budget γ y, Prod.ext (mul_div_cancel _ _).symm rfl, rfl⟩,
    fun _ => Iff.rfl, ⟨fun γ => S.semilinear_of_twist (fun _ => rfl) fun c => ⟨c, rfl, WeightedMaximum.pi_algebraMap γ c⟩, rfl⟩,
    fun b => ⟨(S.r b).eval 1, fun y => (Polynomial.eval₂_at_one (a.ev y).toRingHom).symm⟩, fun A o i f m => ?_,
    fun Γ w κ _ θ 𝒯 e b hk => ?_⟩⟩⟩
  · obtain ⟨l, c, x, h, q, rfl⟩ := S.exists_invariant_basis_decomposition o m
    exact ⟨l, c, fun t => (q t).1.toMonomial, fun t => ⟨WeightedMaximum.degree4.2 ⟨_, _, (q t).1, rfl⟩, fun γ g => Subtype.ext ((S.action_monomial γ rfl).trans
      (congrArg _ ((q t).2 γ g)))⟩, fun y => (map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => (map_smul _ _ _).trans
        (congrArg _ ((WeightedMaximum.ev_monomial3 (q t).1 rfl (1, y)).trans ((congrArg _ (one_pow i)).trans (mul_one _))).symm))⟩
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, E, fx⟩ := S.standardProductBasis b.toExpansionTermIndex
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := WeightedMaximum.thetaProducts_sqLeCube b u hk hχ
  refine ⟨m.hFinMod, .refl _, fun _ => Iff.rfl, fun y i => (WeightedMaximum.ev_monomial3 (m.re i) rfl (1, y)).trans ((congrArg _ (one_pow 1)).trans
    ((mul_one _).trans (map_prod _ _ _))), fun A _ => A.card_le_univ.trans (Nat.le_succ _), hχ, E, fun σ Λ ℛ s r l p => ?_⟩
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.CombinedMaskIndex σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      Siegel2.NonzeroScalarProportional (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ π : S.F →+* S.F, (∀ x, WeightedMaximum.UniformPowerComparison σ ℛ x (π x)) ∧
        ∀ I : Fin (e + 1) → κ, π (∏ l, v (I l)) * S.base_scale_input π ^ k = ∏ l, v (I l) := fun σ ℛ s r p =>
    (WeightedMaximum.exists_compatible_ringHom r).imp fun π q => ⟨q, fun I => Eq.trans (by
      rw [congrArg (S.base_scale_input π ^ ·) hk]; simp [Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun t _ => fx π
      (fun c h => (WeightedMaximum.comparison_unique2 r (q _) (WeightedMaximum.algebraic_constants_compatible c)).trans (congrArg _ (Subtype.ext (s c h)))) (fun i j x n h => WeightedMaximum.comparison_unique2 r (q x)
        ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z =>
          ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩) (I t))⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (WeightedMaximum.symm_relation_data r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], funext fun i => WeightedMaximum.eq_symm_mul_of_eq z.1 (congrFun z.2 i)⟩
  refine ⟨WeightedMaximum.isAut_unipotent_real (fun x => WeightedMaximum.comparison_unique2 r (q _) (q' x).symm) (fun x => WeightedMaximum.comparison_unique2 (WeightedMaximum.symm_relation_data r) (q' _) (q x).symm)
    (WeightedMaximum.diagonal_equalizer_stable r m q f) (WeightedMaximum.diagonal_equalizer_stable (WeightedMaximum.symm_relation_data r) m q' f'), S.semilinear_of_twist (fun _ => rfl) fun c => ⟨_, rfl, WeightedMaximum.comparison_unique2 r (q _) (WeightedMaximum.algebraic_constants_compatible c)⟩,
    fun i => Subtype.ext (WeightedMaximum.twisted_map_fixes_generator m f i), fun N A n h y y' t t' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p y y' (((r.tot N n).2.2 y y' z).2 1 (one_dvd N))
  have c1 := mul_ne_zero (pow_ne_zero (e + 1) c0) t'.ne_zero
  refine ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 t.ne_zero) c1), fun g z' => WeightedMaximum.modularAction r m q f (fun _ => rfl) n (l N)
    (y := (t, y)) (c := c ^ (e + 1)) z (fun I => ?_) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g
    fun γ o => z' γ (h γ o)⟩
  show a.ev y' _ = _ * σ (a.ev y _)
  simp [fun i => show a.ev y' (θ i) = c * σ (a.ev y (θ i)) from congrFun d i, Finset.prod_mul_distrib]

end PureShimura2.FrobeniusNorm.W
