/- Reading edition
Constructs functions with prescribed local orders and derivations with controlled orders,
then relates missing pole orders and simple poles to a function field invariant.
-/

import P.AdditionalResults.D.DerivationsAndCanonicalDegree
import P.AdditionalResults.M.MinimalPoleFunctionsUnderExtensions
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [OneVariableFunctionField k Φ]
  [Field E] [Algebra k E] [OneVariableFunctionField k E] [Field L] [Algebra k L] [OneVariableFunctionField k L]

theorem exists_linear_map_preserving_units [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : IndexSet k L) (w : L), w ≠ 0 → v.ord2 w = 0 →
    (∀ v', v' ≠ v → upper_companion (IsScalarTower.toAlgHom k E L) v' = upper_companion (IsScalarTower.toAlgHom k E L) v → v'.OrderGE w 1) →
      T w ≠ 0 ∧ v.ord2 (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = growthRate (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ extDegree_pos _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : OneVariableFunctionField k M := by
    obtain ⟨t, h1, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
    have := (essFiniteType_and_trdeg_le_one (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, finiteDimensional_of_trdeg_le_one ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact essFiniteType_and_trdeg_le_one.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w w0 h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.exists_const_order_sub_ge_one ((dominatesIterates_iff_le_of_nonpos v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.ordGe_iff_le_ord w0] at hc
    omega
  obtain ⟨W, rfl⟩ := upper_companion_surjective (ψ 1) v
  have h1 := IndexSet.OrderGE.sum2 (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if upper_companion (ψ σ) W = upper_companion (ψ 1) W then c else 0))) fun σ _ => (ordGe_one_map_iff _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← ramification_index_comp, ← ramification_index_comp, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, ordGe_one_map_iff, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => upper_companion (ψ σ) W = upper_companion (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ IndexSet.ord2 _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (upper_companion (ψ 1) W).OrderGE (algebraMap E L t) 1 := fun e =>
    h3 ((upper_companion (ψ 1) W).ordGe_one_algebraMap_iff.1 (by simpa only [sub_sub_cancel] using e.sub2 h1))
  have h5 := (dominatesIterates_iff_le_of_nonpos _ le_rfl).1 (DerivationPlaces.ordGe_zero_of_close_const h1)
  rw [IndexSet.ordGe_iff, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : IndexSet k Φ} {a b x : Φ}
theorem reduce2 (hb : b ≠ 0) (h : O.OrderGE a (O.ord2 b)) : ∃ c : k, O.OrderGE (a - c • b) (O.ord2 b + 1) := by
  obtain ⟨α, hα⟩ := O.exists_const_order_sub_ge_one (u := a * b⁻¹) (by simpa using h.mul (O.ordGe_ord_self b⁻¹))
  have h2 := hα.mul (O.ordGe_ord_self b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem weightedSimplex.le (h : weightedSimplex O a) : O.ord2 a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem weightedSimplex.mul (h : weightedSimplex O a) (h' : weightedSimplex O b) : weightedSimplex O (a * b) := fun v hWitness => (h v hWitness).mul (h' v hWitness)
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem weightedSimplex.pow (h : weightedSimplex O a) (n : ℕ) : weightedSimplex O (a ^ n) := fun v hWitness => by simpa using (h v hWitness).pow n
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem MinimalPoleFunction.sub2 (h : MinimalPoleFunction O x) (c : k) : MinimalPoleFunction O (x - algebraMap k Φ c) ∧ O.ord2 (x - algebraMap k Φ c) = O.ord2 x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.affine_transform one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem MinimalPoleFunction.clear (h : MinimalPoleFunction O x) (u : Φ) : ∃ p, p ≠ 0 ∧ weightedSimplex O p ∧ weightedSimplex O (p * u) ∧ O.ord2 x ∣ O.ord2 p := by
  classical
  choose! c hc using fun v (hWitness : v ≠ O) => v.exists_const_order_sub_ge_one (h.reg v hWitness)
  have hPowNe := fun v => pow_ne_zero (-v.ord2 u).toNat (h.sub2 (c v)).2.2
  have hProdMem : ∀ (s : Finset (IndexSet k Φ)), weightedSimplex O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.ord2 u).toNat) := fun s v hWitness => by
    simpa using IndexSet.OrderGE.abelianProd (s := s) (n := fun _ => 0) fun w _ => (h.sub2 (c w)).1.reg.pow _ v hWitness
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => hPowNe v, hProdMem (finite_ord_ne_zero u).toFinset, fun v hWitness => ?_, ?_⟩
  · by_cases e : v.ord2 u = 0
    · exact (hProdMem _ v hWitness).mul ((dominatesIterates_iff_le_of_nonpos v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((finite_ord_ne_zero u).mem_toFinset.2 e)]
    exact ((((hc v hWitness).pow _).mul (hProdMem _ v hWitness)).mul (v.ordGe_ord_self u)).mono (by omega)
  · rw [O.order_prod _ _ fun v _ => hPowNe v]
    exact Finset.dvd_sum fun v _ => by rw [O.order_pow_mul, (h.sub2 _).2.1]; exact dvd_mul_left _ _
theorem MinimalPoleFunction.rescaleUnit (h : MinimalPoleFunction O x) {v : IndexSet k Φ} (hWitness : v ≠ O) {u : Φ} (hu : v.OrderGE u 0) :
    ∃ s, s ≠ 0 ∧ v.ord2 s = 0 ∧ weightedSimplex O s ∧ weightedSimplex O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.exists_integral_fraction_of_regular (O.transcendental_of_ord_ne_zero h.neg.ne) (h.reg v hWitness) hu
  have h4 : weightedSimplex O s := fun w hw => w.ordGe_zero_of_integral (h.reg w hw) h2
  have h5 : ¬ v.OrderGE s 1 := fun e => by simpa [IndexSet.ordGe_iff] using e.sub2 h3
  have hVal := (dominatesIterates_iff_le_of_nonpos v le_rfl).1 (h4 v hWitness)
  rw [IndexSet.ordGe_iff, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.ordGe_zero_of_integral (h.reg w hw) h1⟩
theorem MinimalPoleFunction.exists_pole_order (h : MinimalPoleFunction O x) {v : IndexSet k Φ} (hWitness : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (IndexSet k Φ)) :
    ∃ b, b ≠ 0 ∧ weightedSimplex O b ∧ v.ord2 b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.OrderGE (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.rescaleUnit hWitness ((v.ordGe_ord_self v.uniformizer).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.uniformizer_ne_zero3 a1), a3.pow n,
      by simp [v.order_mul6 v.uniformizer_ne_zero3 a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, base_specialization, b1, b2, first_index_card_le_two_pow_T⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, base_specialization, b1, b2, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, first_index_card_le_two_pow_T⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.OrderGE t 0 ∧ ¬ w.OrderGE t 0 := by_contra fun n =>
      e.2 (IndexSet.eq_of_regular_imp_regular fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, hDominates⟩ := h.rescaleUnit hWitness t1
    have hDomIter : w.OrderGE r 1 := IndexSet.OrderGE.of_const_mul_error (m := -1) (hDominates w e.1) t2
    refine ⟨_, mul_ne_zero base_specialization (pow_ne_zero (-w.ord2 (u * b)).toNat a1), b1.mul (a3.pow _),
      by rw [v.order_mul6 base_specialization (pow_ne_zero _ a1), v.order_pow_mul, a2, b2, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.ordGe_ord_self _).mul (hDomIter.pow _)).mono (by omega)
    · exact (first_index_card_le_two_pow_T z hz p q).mul (a3.pow _ z p)

theorem MinimalPoleFunction.derivOrd (h : MinimalPoleFunction O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.derivOrd D = 1 - O.ord2 x ∧
    ∀ (v : IndexSet k Φ) (c : k), v.OrderGE (x - algebraMap k Φ c) 1 → v.derivOrd D = 1 - v.ord2 (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := DerivationPlaces.exists_nonzero_derivation_apply_eq_one (O.transcendental_of_ord_ne_zero h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.ord_derivation_of_ord_ne_zero d0 h.neg.ne).2
    rw [d1, O.order_one6] at this
    omega
  · rw [v.ordGe_iff_le_ord (h.sub2 c).2.2] at e
    have := (v.ord_derivation_of_ord_ne_zero d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.order_one6] at this
    omega

theorem ratIndicator_le_one_sub (h : MinimalPoleFunction O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → weightedSimplex O a → O.ord2 a ≠ -l) : ratIndicator k Φ ≤ 1 - l := by
  classical
  have hNegMem := O.transcendental_of_ord_ne_zero h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := finiteDimensional_adjoin_transcendental2 hNegMem
  haveI : OneVariableFunctionField k k⟮x⟯ := of_adjoin_eq_top (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 hNegMem) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.ord2 x = -m := ⟨(-O.ord2 x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.compatible_pairing_sum_formula
    unfold indexWeight at this
    omega
  obtain ⟨T, hT⟩ := exists_linear_map_preserving_units (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ weightedSimplex O ω ∧ ((O.ord2 ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ weightedSimplex O a ∧ ((O.ord2 a : ℤ) : ZMod m) = j → O.ord2 a ≤ O.ord2 ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.uniformizer ^ n)
    have u0 := zpow_ne_zero n O.uniformizer_ne_zero3
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ weightedSimplex O a ∧ ((O.ord2 a : ℤ) : ZMod m) = n) ∧ O.ord2 a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.order_mul6 p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω hWLowerBound two_mul_dist_le_of_geodesics using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.ord2 (ω j) → ∃ r : ℕ, O.ord2 (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (hWLowerBound j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.order_mul6 (pow_ne_zero _ x0) (hWLowerBound j).1, O.order_pow_mul, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.ord2 w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.ord2 (algebraMap F Φ (T w)) = O.ord2 w := by
    intro w w0 e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 w0)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.order_mul6 z0 w0, O.order_zpow2, hm, hr]; ring) fun v hWitness e => by
        have a := (ordGe_zero_map_iff (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v hWitness :  v.OrderGE (algebraMap F Φ g) 0)
        rw [e, ← ordGe_zero_map_iff, dominatesIterates_iff_le_of_nonpos _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.ord2 x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.order_mul6 z0 ((map_ne_zero _).2 a3), O.order_zpow2, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.ord2 (algebraMap F Φ (T (u * ω i))) = O.ord2 u + O.ord2 (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.ord2 u : ℤ))) (mul_ne_zero u0 (hWLowerBound _).1) (by simp [O.order_mul6 u0 (hWLowerBound _).1, (hWLowerBound _).2.2])
    rwa [O.order_mul6 u0 (hWLowerBound _).1, show -((O.ord2 u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, hTOne⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have hKeyEq := (key u u0 u1).2
  rw [hTOne, map_one, O.order_one6] at hKeyEq
  have u4 : O.ord2 (ω i) ≤ -l - m := by
    have a : O.ord2 (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (hWLowerBound i).1) ((h.reg.pow r).mul (hWLowerBound i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((hWLowerBound i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, weightedSimplex O b → O.OrderGE b (1 - N) → weightedSimplex O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.ordGe_iff.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.order_ge_zero_left _
    | succ N ih =>
      intro b r e
      by_cases e' : O.OrderGE b (1 - N)
      · exact ih b r e'
      rw [IndexSet.ordGe_iff, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (two_mul_dist_le_of_geodesics _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.ord2 b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := reduce2 (mul_ne_zero (pow_ne_zero n x0) (hWLowerBound j).1) (hn ▸ O.ordGe_ord_self b)
      have a := ih _ (fun v hWitness => (r v hWitness).sub2 (((h.reg.pow n).mul (hWLowerBound j).2.1 v hWitness).smul c))
        (hc.mono (by rw [O.ordGe_iff_le_ord e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v hWitness => (a v hWitness).add (((v.ordGe_zero_algebraMap c).mul (h.reg.pow n v hWitness)).mul (n := 0) ?_)
      by_cases hji2 : j = i
      · rw [hji2, hTOne, map_one]; exact v.ordGe_zero_one
      · rw [u1 j hji2, map_zero]; exact v.order_ge_zero_left _
  obtain ⟨D, d0, d1, d2⟩ := h.derivOrd
  have loc : ∀ v, v ≠ O → v.derivOrd D ≤ v.ord2 u := fun v hWitness => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.exists_const_order_sub_ge_one (h.reg v hWitness)
    have p0 := (h.sub2 c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, base_specialization, b1, b2, first_index_card_le_two_pow_T⟩ := h.exists_pole_order hWitness (-v.ord2 (x - algebraMap k Φ c) - v.ord2 u).toNat u (finite_ord_ne_zero u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 base_specialization))
      (by rw [Algebra.smul_def, e, v.order_mul6 p0 (mul_ne_zero u0 base_specialization), v.order_mul6 u0 base_specialization, b2]; omega) fun w hw q => by
        have a := (ordGe_one_map_iff (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.OrderGE (algebraMap F Φ _) 1)
        rw [← q, ← ordGe_one_map_iff] at a
        have a' : w.OrderGE (x - algebraMap k Φ c) 1 := e ▸ a
        have hWNeO : w ≠ O := fun z => by
          rw [z, O.ordGe_iff_le_ord p0, (h.sub2 c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.ord2 u = 0
        · exact ((dominatesIterates_iff_le_of_nonpos w le_rfl).2 z.ge).mul (b1 w hWNeO)
        · exact first_index_card_le_two_pow_T w ((finite_ord_ne_zero u).mem_toFinset.2 z) hWNeO hw
    have a3 := hc.mul (sp (1 - O.ord2 b).toNat b b1 ((O.ordGe_ord_self b).mono (by omega)) v hWitness)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.ordGe_iff_le_ord ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : IndexSet k Φ => v.ord2 u := finite_ord_ne_zero u
  have f2 : Function.HasFiniteSupport fun v : IndexSet k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v hWitness => by_contra fun n => hWitness (if_neg n)
  rw [degree_eq_finsum_derivation_order d0]
  refine (finsum_le_finsum' (finite_derivOrd_ne_zero D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.ord2 u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [finsum_ord_eq_zero, zero_add, finsum_eq_single _ O fun v hWitness => if_neg hWitness, if_pos rfl])

theorem invariant_eq_two_of_simple_pole (h : MinimalPoleFunction O x) (h1 : O.ord2 x = -1) : ratIndicator k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.derivOrd
  rw [degree_eq_finsum_derivation_order d0, finsum_eq_single _ O fun v hWitness => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.exists_const_order_sub_ge_one (h.reg v hWitness)
  obtain ⟨T, t1, t2⟩ := exists_zero_places_sum_eq_degree (k := k) (x - algebraMap k Φ c)
  rw [(h.sub2 c).1.reg.compatible_pairing_sum_formula, (h.sub2 c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.ordGe_iff_le_ord (h.sub2 c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end SupplementaryConditions.C
