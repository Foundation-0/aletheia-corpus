/- Reading edition
Develops normalized order functions attached to uniformizers of discrete valuations,
relating them to absolute values and heights, and bounds Jacobian valuations and log
determinants at places.
-/

import P.Varieties.L.LogTensorAndJetInterfaces
import P.AdditionalResults.I.IntegralSpecializationsAndDescent

noncomputable section

open Matrix IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.K.UniformizerOrderBounds

section ord
variable {E : Type} [Field E] {O : ValuationSubring E} {π : E} {ord : E → ℤ}

def IsNormalizedOrder (O : ValuationSubring E) (π : E) (ord : E → ℤ) : Prop := IsValuationUniformizer O π ∧ ∀ a ≠ 0, O.valuation a = O.valuation π ^ ord a

theorem valuation_uniformizer_eq {π' : E} (h : IsValuationUniformizer O π) (h' : IsValuationUniformizer O π') : O.valuation π' = O.valuation π :=
  le_antisymm (h.2.2 _ h'.2.1) (h'.2.2 _ h.2.1)

theorem exists_order_of_dvr (hO : IsDiscreteValuationRing O) (h : IsValuationUniformizer O π) : ∃ ord, IsNormalizedOrder O π ord := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have A : ∀ a ∈ O, a ≠ 0 → ∃ n : ℕ, O.valuation a = O.valuation ϖ ^ n := fun a ha a0 => by
    obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨a, ha⟩ : O))
      (fun e => a0 (congrArg Subtype.val e)) hϖ
    refine ⟨n, ?_⟩
    have e' : a = ((u : O) : E) * (ϖ : E) ^ n := by simpa using congrArg Subtype.val e
    rw [e', map_mul, map_pow, O.valuation_unit, one_mul]
  have l1 : O.valuation ϖ < 1 := (O.valuation_lt_one_iff ϖ).1 hϖ.not_isUnit
  have B : O.valuation ϖ = O.valuation π := by
    refine le_antisymm (h.2.2 _ l1) ?_
    obtain ⟨n, hn⟩ := A π ((O.valuation_le_one_iff _).1 h.2.1.le) h.1
    rw [hn]
    refine pow_le_of_le_one zero_le l1.le ?_
    rintro rfl
    exact h.2.1.ne (by simpa using hn)
  have C : ∀ a : E, ∃ n : ℤ, a ≠ 0 → O.valuation a = O.valuation π ^ n := fun a => by
    by_cases a0 : a = 0
    · exact ⟨0, fun h => absurd a0 h⟩
    rcases O.mem_or_inv_mem a with m | m
    · obtain ⟨n, hn⟩ := A a m a0
      exact ⟨n, fun _ => by rw [hn, B, zpow_natCast]⟩
    · obtain ⟨n, hn⟩ := A _ m (inv_ne_zero a0)
      exact ⟨-n, fun _ => by rw [_root_.zpow_neg, zpow_natCast, ← B, ← hn, map_inv₀, inv_inv]⟩
  choose ord hValEq using C
  exact ⟨ord, h, hValEq⟩

theorem IsNormalizedOrder.valuation_uniformizer_pos (h : IsNormalizedOrder O π ord) : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h.1.1)

theorem IsNormalizedOrder.valuation_le_iff_ord_le (h : IsNormalizedOrder O π ord) {a b : E} (a0 : a ≠ 0) (hbNeZero6 : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ ord b ≤ ord a := by
  rw [h.2 a a0, h.2 b hbNeZero6, zpow_le_zpow_iff_right_of_lt_one₀ h.valuation_uniformizer_pos h.1.2.1]

theorem IsNormalizedOrder.eq (h : IsNormalizedOrder O π ord) {a : E} (a0 : a ≠ 0) {n : ℤ} (e : O.valuation a = O.valuation π ^ n) : ord a = n :=
  zpow_right_injective₀ h.valuation_uniformizer_pos h.1.2.1.ne ((h.2 a a0).symm.trans e)

theorem IsNormalizedOrder.mul (h : IsNormalizedOrder O π ord) {a b : E} (a0 : a ≠ 0) (hbNeZero6 : b ≠ 0) : ord (a * b) = ord a + ord b :=
  h.eq (mul_ne_zero a0 hbNeZero6) (by rw [map_mul, h.2 a a0, h.2 b hbNeZero6, zpow_add₀ h.valuation_uniformizer_pos.ne'])

theorem IsNormalizedOrder.ord_inv5 (h : IsNormalizedOrder O π ord) {a : E} (a0 : a ≠ 0) : ord a⁻¹ = -ord a :=
  h.eq (inv_ne_zero a0) (by rw [map_inv₀, h.2 a a0, _root_.zpow_neg])

theorem IsNormalizedOrder.pow (h : IsNormalizedOrder O π ord) {a : E} (a0 : a ≠ 0) (n : ℕ) : ord (a ^ n) = n * ord a :=
  h.eq (pow_ne_zero _ a0) (by rw [map_pow, h.2 a a0, ← zpow_natCast, ← _root_.zpow_mul, mul_comm])

theorem IsNormalizedOrder.topPath (h : IsNormalizedOrder O π ord) {a : E} (e : O.valuation a = 1) : ord a = 0 :=
  h.eq (by rintro rfl; simp at e) (by rw [e, zpow_zero])

theorem IsNormalizedOrder.exists_uniform_multiplier_of_lifts (h : IsNormalizedOrder O π ord) {π' : E} (h' : IsValuationUniformizer O π') : ord π' = 1 :=
  h.eq h'.1 (by rw [valuation_uniformizer_eq h.1 h', zpow_one])

theorem valuation_eq_one_of_mem_inv_mem7 {a : E} (a0 : a ≠ 0) (m : a ∈ O) (m' : a⁻¹ ∈ O) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 m) ?_
  have := (O.valuation_le_one_iff _).2 m'
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 a0))] at this

theorem valuation_coord_le_height2 {l : ℕ} (x : Fin l → E) (O : ValuationSubring E) (j : Fin (l + 1)) : O.valuation (SmoothHypersurfaces2.one2 x j) ≤ ht x O := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (map_one _).trans_le (le_max_left _ _)
  · exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j))

theorem exists_coord_valuation_eq_height {l : ℕ} (x : Fin l → E) (O : ValuationSubring E) : ∃ j, O.valuation (SmoothHypersurfaces2.one2 x j) = ht x O := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (SmoothHypersurfaces2.one2 x j)) Finset.univ_nonempty
  refine ⟨j, le_antisymm (valuation_coord_le_height2 x O j) (max_le ?_ (Finset.sup_le fun i _ => hj i.succ (Finset.mem_univ _)))⟩
  exact (map_one _).symm.trans_le (hj 0 (Finset.mem_univ _))

theorem ne_zero_of_valuation_eq_height {l : ℕ} {x : Fin l → E} {a : E} (h : O.valuation a = ht x O) : a ≠ 0 := by
  rintro rfl
  have : 1 ≤ ht x O := le_max_left _ _
  rw [← h] at this
  simp at this

variable {L : Type} [Field L] [Algebra E L] {v : AbsoluteValue L ℝ} {w : ℝ}

theorem IsNormalizedOrder.log_abs_eq_neg_mul_ord (h : IsNormalizedOrder O π ord) (hπ : v (algebraMap E L π) = Real.exp (-w))
    (hWitness : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) {a : E} (a0 : a ≠ 0) :
    Real.log (v (algebraMap E L a)) = -(w * ord a) := by
  have e : O.valuation a = O.valuation (π ^ ord a) := by rw [map_zpow₀, h.2 a a0]
  rw [le_antisymm ((hWitness _ _).2 e.le) ((hWitness _ _).2 e.ge), map_zpow₀, map_zpow₀, hπ, Real.log_zpow, Real.log_exp]
  ring

theorem iSup_abs_eq_at_height_index {l : ℕ} {x : Fin l → E} {j : Fin (l + 1)} (h : O.valuation (SmoothHypersurfaces2.one2 x j) = ht x O)
    (hWitness : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) :
    ⨆ i, v (algebraMap E L (SmoothHypersurfaces2.one2 x i)) = v (algebraMap E L (SmoothHypersurfaces2.one2 x j)) :=
  le_antisymm (ciSup_le fun i => (hWitness _ _).2 ((valuation_coord_le_height2 x O i).trans h.ge))
    (le_ciSup (f := fun i => v (algebraMap E L (SmoothHypersurfaces2.one2 x i))) (Finite.bddAbove_range _) j)

end ord

theorem weightedPlaceSum2 {P : Type} (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (γ : P →₀ ℚ) :
    ∑ᶠ p : {p // 0 < w p}, w p.1 * γ p.1 = γ.sum fun p a => w p * a := by
  rw [finsum_subtype_eq_finsum_cond (f := fun p => w p * (γ p : ℝ)) (p := fun p => 0 < w p), Finsupp.sum, ← finsum_eq_sum_of_support_subset]
  · refine finsum_congr fun p => ?_
    by_cases h : 0 < w p
    · simp [h]
    · have : w p = 0 := le_antisymm (not_lt.1 h) (hw p)
      simp [this]
  · intro p hp
    have : (γ p : ℝ) ≠ 0 := right_ne_zero_of_mul hp
    simpa using this

theorem le_sub_ceilDiv_of_le_mul (a : ℤ) (N μ : ℕ) (h : (a : ℚ) ≤ N * (1 - 1 / μ)) : a ≤ (N - N ⌈/⌉ μ : ℕ) := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · have h' : (a : ℚ) ≤ ((N : ℤ) : ℚ) := by simpa using h
    have : a ≤ N := by exact_mod_cast h'
    simpa using this
  rcases le_total a 0 with a0 | a0
  · exact a0.trans (Int.natCast_nonneg _)
  lift a to ℕ using a0
  have m0 : (0 : ℚ) < μ := by exact_mod_cast hμ
  have h1 : (a : ℚ) * μ + N ≤ N * μ := by
    have h2 := mul_le_mul_of_nonneg_right h m0.le
    have e : (N : ℚ) * (1 - 1 / μ) * μ = N * μ - N := by field_simp
    rw [e] at h2
    push_cast at h2
    linarith
  have h2 : a * μ + N ≤ N * μ := by exact_mod_cast h1
  have h3 : a ≤ N := Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) h2) hμ
  have h4 : N ⌈/⌉ μ ≤ N - a := by
    rw [ceilDiv_le_iff_le_mul hμ, Nat.mul_sub, mul_comm μ N, mul_comm μ a]
    omega
  have : a ≤ N - N ⌈/⌉ μ := by omega
  exact_mod_cast this

theorem log_eq_of_pow_eq_exp {a w : ℝ} (μ : ℕ) (h : a ^ max μ 1 = Real.exp (-w) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)) :
    a ≠ 0 ∧ Real.log a = -(w * (1 - 1 / μ)) := by
  constructor
  · rintro rfl
    rw [zero_pow (by omega)] at h
    exact (pow_pos (Real.exp_pos _) _).ne h
  have h' := congrArg Real.log h
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h'
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · simpa using h'
  have e : μ ⌈/⌉ μ = 1 := by simpa using smul_ceilDiv hμ (1 : ℕ)
  rw [max_eq_left hμ, e, Nat.cast_sub hμ] at h'
  have m0 : (μ : ℝ) ≠ 0 := by exact_mod_cast hμ.ne'
  field_simp
  push_cast at h'
  linarith

section frames
variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {n l : ℕ} {z : Fin n → E} {D : Fin n → Derivation k E E}
  {O : ValuationSubring E}

omit [CharZero k] in
theorem jacobian_eq_one_of_dual4 (a : TranscendenceBasisWithDualDerivations z D) : map_log_jacobian_det D z = 1 := by
  have : (of fun a b => D a (z b)) = (1 : Matrix (Fin n) (Fin n) E) := by
    ext i j; rw [of_apply, a.dual, one_apply]
  rw [map_log_jacobian_det, this, det_one]

theorem jacobian_valuation_le_of_uniformizer (hAdaptedBasisProps : adaptedBasisProperties) (hOrderBound9 : localJacobianBoundProperties) (a : TranscendenceBasisWithDualDerivations z D) {u : Fin n → E} {i : Fin n} (d : IsValuationAdaptedBasis k O u i) (h : IsValuationUniformizer O (u i)) {u' : Fin n → E}
    (m : ∀ j, u' j ∈ O) : O.valuation (map_log_jacobian_det D u') ≤ O.valuation (map_log_jacobian_det D u) := by
  simpa using ((hOrderBound9 k E a.fg _ z D a O (hAdaptedBasisProps k E a.fg _ O u i d).1).2.1 u i 1 (map_log_jacobian_det D u') 1 d h).1 ⟨u', m, by simp⟩

omit [CharZero k] in
theorem hundred_le_lam {μ : ValuationSubring E → ℕ} {x : Fin l → E} {M : ℕ} {g : E} (h : ∀ j, AdaptedHeightBound D μ M (fun _ => 1) (g * SmoothHypersurfaces2.one2 x j)) :
    AdaptedHeightBound D μ M (fun O => (ht x O)⁻¹) g := fun O d π hπ => by
  obtain ⟨j, hj⟩ := exists_coord_valuation_eq_height x O
  obtain ⟨u, hu, le⟩ := h j O d π hπ
  refine ⟨u, hu, ?_⟩
  rw [mul_right_comm, map_mul, hj, one_mul] at le
  have p : 0 < ht x O := zero_lt_one.trans_le (le_max_left _ _)
  show _ ≤ (ht x O)⁻¹ * _
  rw [← div_eq_inv_mul, le_div_iff₀ p]
  exact le

theorem log_abs_det_eq_ord_formula (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (hOrderBound9 : localJacobianBoundProperties) (a : TranscendenceBasisWithDualDerivations z D) {u : Fin n → E} {i : Fin n} (d : IsValuationAdaptedBasis k O u i) {ord : E → ℤ}
    (h : IsNormalizedOrder O (u i) ord) {L : Type} [Field L] [Algebra E L] {v : AbsoluteValue L ℝ} {w : ℝ}
    (hπ : v (algebraMap E L (u i)) = Real.exp (-w))
    (hWitness : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) {u' : Fin n → E} {i' : Fin n}
    {D' : Fin n → Derivation k E E} {s : L} (d' : IsValuationAdaptedBasis k O u' i') (h' : IsValuationUniformizer O (u' i')) (a' : TranscendenceBasisWithDualDerivations u' D') {A : Matrix (Fin n) (Fin n) L}
    (hA : ∀ j b, A j b = (if j = i' then s else 1) * algebraMap E L (D' j (z b))) {μ : ℕ}
    (hs : v s ^ max μ 1 = v (algebraMap E L (u' i')) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)) :
    A.det ≠ 0 ∧ Real.log (v A.det) = -(w * (-ord (map_log_jacobian_det D u) + (1 - 1 / μ))) := by
  have e := valuation_uniformizer_eq h.1 h'
  rw [le_antisymm ((hWitness _ _).2 e.le) ((hWitness _ _).2 e.ge), hπ] at hs
  obtain ⟨s0, hScaleSpec⟩ := log_eq_of_pow_eq_exp μ hs
  have eA : A = diagonal (fun j => if j = i' then s else 1) * (algebraMap E L).mapMatrix (of fun j b => D' j (z b)) := by
    ext j b; rw [diagonal_mul, hA]; rfl
  have hDetEq : A.det = s * algebraMap E L (map_log_jacobian_det D' z) := by
    rw [eA, det_mul, det_diagonal, ← RingHom.map_det, Finset.prod_ite_eq']
    simp [map_log_jacobian_det]
  obtain ⟨n1, c1⟩ := (hDualDerivations k E a.fg _ u' d'.1).2 z D a
  have hJacobianMul := ((hDualDerivations k E a.fg _ u d.1).2 z D a).1
  have e2 : map_log_jacobian_det D' z = (map_log_jacobian_det D u')⁻¹ := eq_inv_of_mul_eq_one_right ((c1 D' a' z).symm.trans (jacobian_eq_one_of_dual4 a))
  have hOrdEq : ord (map_log_jacobian_det D u') = ord (map_log_jacobian_det D u) := le_antisymm
    ((h.valuation_le_iff_ord_le hJacobianMul n1).1 (jacobian_valuation_le_of_uniformizer hAdaptedBasisProps hOrderBound9 a d' h' (hAdaptedBasisProps k E a.fg _ O u i d).2.1))
    ((h.valuation_le_iff_ord_le n1 hJacobianMul).1 (jacobian_valuation_le_of_uniformizer hAdaptedBasisProps hOrderBound9 a d h.1 (hAdaptedBasisProps k E a.fg _ O u' i' d').2.1))
  have hJacobianNeZero : algebraMap E L (map_log_jacobian_det D' z) ≠ 0 := by rw [e2]; simpa using n1
  refine ⟨by rw [hDetEq]; exact mul_ne_zero (v.ne_zero_iff.1 s0) hJacobianNeZero, ?_⟩
  rw [hDetEq, map_mul, Real.log_mul s0 (v.ne_zero_iff.2 hJacobianNeZero), hScaleSpec, e2, h.log_abs_eq_neg_mul_ord hπ hWitness (inv_ne_zero n1), h.ord_inv5 n1, hOrdEq]
  push_cast
  ring

theorem exists_uniform_height_conductor_bound (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (hOrderBound9 : localJacobianBoundProperties) (level2 : uniformGeneralTypeBound) (a : TranscendenceBasisWithDualDerivations z D) {P : Type} (O : P → ValuationSubring E) (u : P → Fin n → E)
    (i : P → Fin n) (hd : ∀ p, IsValuationAdaptedBasis k (O p) (u p) (i p) ∧ IsValuationUniformizer (O p) (u p (i p))) (hf : ∀ f, {p | f ∉ O p}.Finite)
    (hk : {p | ¬ ∀ j, PreservesValuationRingOn (D j) (O p) univ}.Finite) (ν : P → ℕ) (hν : {p | ν p ≠ 1}.Finite) (x : Fin l → E)
    (al : Algebra.IsAlgebraic (adjoin k (range x)) E) :
    ∃ (ord : P → E → ℤ) (t : P → Fin (l + 1)) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), (∀ p, IsNormalizedOrder (O p) (u p (i p)) (ord p)) ∧
      (∀ p, (O p).valuation (SmoothHypersurfaces2.one2 x (t p)) = ht x (O p)) ∧ (∀ f ≠ 0, ∃ γ ∈ Γ, ∀ p, γ p = ord p f) ∧
      (∀ p, H p = -ord p (SmoothHypersurfaces2.one2 x (t p))) ∧ (∀ p, K p = -ord p (map_log_jacobian_det D (u p)) + (1 - 1 / ν p)) ∧ 0 ≤ H ∧
      (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) ∧ ∀ N : ℕ, ∀ γ ∈ Γ, H ≤ γ + N • K → ∃ g ≠ 0, ∀ j p π, IsValuationUniformizer (O p) π →
        HasLogJacobianValuationBound D (O p) N (g * SmoothHypersurfaces2.one2 x j * π ^ (N - N ⌈/⌉ ν p)) 1 := by
  classical
  have hLocalSpec := fun p => hAdaptedBasisProps k E a.fg _ (O p) (u p) (i p) (hd p).1
  choose ord ho using fun p => exists_order_of_dvr (hLocalSpec p).1.1 (hd p).2
  choose t ht' using fun p => exists_coord_valuation_eq_height x (O p)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p | ¬ ∀ j, y j ∈ O p}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  have hJacobianMulAt := fun p => ((hDualDerivations k E a.fg _ (u p) (hd p).1.1).2 z D a).1
  let Γ : AddSubgroup (P →₀ ℚ) :=
    { carrier := {γ | ∃ f ≠ 0, ∀ p, γ p = ord p f}
      zero_mem' := ⟨1, one_ne_zero, fun p => by rw [(ho p).topPath (map_one _)]; rfl⟩
      add_mem' := by
        rintro γ γ' ⟨f, hfNeZero4, h⟩ ⟨f', hfPrimeNeZero, h'⟩
        exact ⟨f * f', mul_ne_zero hfNeZero4 hfPrimeNeZero, fun p => by rw [(ho p).mul hfNeZero4 hfPrimeNeZero, Finsupp.add_apply, h, h', Int.cast_add]⟩
      neg_mem' := by
        rintro γ ⟨f, hfNeZero4, h⟩
        exact ⟨f⁻¹, inv_ne_zero hfNeZero4, fun p => by rw [(ho p).ord_inv5 hfNeZero4, Finsupp.neg_apply, h, Int.cast_neg]⟩ }
  have hΓ : ∀ f ≠ 0, ∃ γ ∈ Γ, ∀ p, γ p = ord p f := fun f hfNeZero4 => by
    have fs : (Function.support fun p => (ord p f : ℚ)).Finite := ((hf f).union (hf f⁻¹)).subset fun p hp => by
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
      exact hp (by simp [(ho p).topPath (valuation_eq_one_of_mem_inv_mem7 hfNeZero4 hn.1 hn.2)])
    exact ⟨.ofSupportFinite _ fs, ⟨f, hfNeZero4, fun _ => rfl⟩, fun _ => rfl⟩
  have hOrdSupportFinite : (Function.support fun p => (-ord p (SmoothHypersurfaces2.one2 x (t p)) : ℚ)).Finite := (fa x).subset fun p hp hn => hp (by
    have : ht x (O p) = 1 := max_eq_left (Finset.sup_le fun j _ => ((O p).valuation_le_one_iff _).2 (hn j))
    simp [(ho p).topPath ((ht' p).trans this)])
  have hJacSupportFinite : (Function.support fun p => (-ord p (map_log_jacobian_det D (u p)) + (1 - 1 / ν p) : ℚ)).Finite :=
    (((fa z).union hk).union hν).subset fun p hp => by
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
      have e : (O p).valuation (map_log_jacobian_det D (u p)) = 1 := by
        refine le_antisymm (jacobian_val_le_of_perm_bound _ fun τ => Finset.prod_le_one fun b _ => ?_) ?_
        · exact ((O p).valuation_le_one_iff _).2 (hn.1.2 _ _ (mem_univ _) ((hLocalSpec p).2.1 b))
        · simpa [jacobian_eq_one_of_dual4 a] using jacobian_valuation_le_of_uniformizer hAdaptedBasisProps hOrderBound9 a (hd p).1 (hd p).2 hn.1.1
      exact hp (by simp [(ho p).topPath e, hn.2])
  have hLocalBound := fun p => ne_zero_of_valuation_eq_height (ht' p)
  refine ⟨ord, t, Γ, .ofSupportFinite _ hOrdSupportFinite, .ofSupportFinite _ hJacSupportFinite, ho, ht', hΓ, fun _ => rfl, fun _ => rfl, fun p => ?_,
    fun p => ?_, ?_⟩
  · have := ((ho p).valuation_le_iff_ord_le one_ne_zero (hLocalBound p)).1 ((valuation_coord_le_height2 x (O p) 0).trans (ht' p).ge)
    rw [(ho p).topPath (map_one _)] at this
    show (0 : ℚ) ≤ -ord p (SmoothHypersurfaces2.one2 x (t p))
    exact_mod_cast neg_nonneg.2 this
  · obtain ⟨d, d0, c, h⟩ := level2 k E (Fin l) (Fin 1) x (fun _ => (u p (i p))⁻¹) fun _ => al.isAlgebraic _
    obtain ⟨γ, m, hγ⟩ := hΓ d d0
    refine ⟨γ, m, c, fun q => ?_⟩
    have key : ∀ j, SmoothHypersurfaces2.one2 (fun _ : Fin 1 => (u p (i p))⁻¹) j ≠ 0 →
        c * ord q (SmoothHypersurfaces2.one2 x (t q)) ≤ ord q d + ord q (SmoothHypersurfaces2.one2 (fun _ : Fin 1 => (u p (i p))⁻¹) j) := fun j hjMem => by
      rw [← (ho q).mul d0 hjMem, ← (ho q).pow (hLocalBound q), ← (ho q).valuation_le_iff_ord_le (mul_ne_zero d0 hjMem) (pow_ne_zero _ (hLocalBound q)), map_mul, map_pow, ht']
      exact le_trans (by gcongr; exact valuation_coord_le_height2 _ _ j) (h (O q) (hLocalSpec q).1.2)
    show Finsupp.single p 1 q ≤ γ q + c • (-ord q (SmoothHypersurfaces2.one2 x (t q)) : ℚ)
    rw [hγ, nsmul_eq_mul]
    by_cases e : p = q
    · subst e
      have h1 : c * ord p (SmoothHypersurfaces2.one2 x (t p)) ≤ ord p d + ord p (u p (i p))⁻¹ := key (Fin.succ 0) (inv_ne_zero (hd p).2.1)
      rw [(ho p).ord_inv5 (hd p).2.1, (ho p).exists_uniform_multiplier_of_lifts (hd p).2] at h1
      have h2 : ((c * ord p (SmoothHypersurfaces2.one2 x (t p)) : ℤ) : ℚ) ≤ (ord p d + -1 : ℤ) := by exact_mod_cast h1
      push_cast at h2
      rw [Finsupp.single_eq_same]
      linarith
    · have h1 : c * ord q (SmoothHypersurfaces2.one2 x (t q)) ≤ ord q d + ord q 1 := key 0 one_ne_zero
      rw [(ho q).topPath (map_one _), add_zero] at h1
      have h2 : ((c * ord q (SmoothHypersurfaces2.one2 x (t q)) : ℤ) : ℚ) ≤ (ord q d : ℤ) := by exact_mod_cast h1
      push_cast at h2
      rw [Finsupp.single_apply, ite_eq_right e]
      linarith
  · rintro N γ ⟨g, hgNeZero, hg⟩ le
    refine ⟨g, hgNeZero, fun j p π hπ => ⟨u p, (hLocalSpec p).2.1, ?_⟩⟩
    have h1 : (-ord p (SmoothHypersurfaces2.one2 x (t p)) : ℚ) ≤ γ p + N • (-ord p (map_log_jacobian_det D (u p)) + (1 - 1 / ν p) : ℚ) := le p
    rw [hg, nsmul_eq_mul] at h1
    have h2 := le_sub_ceilDiv_of_le_mul (N * ord p (map_log_jacobian_det D (u p)) - ord p g - ord p (SmoothHypersurfaces2.one2 x (t p))) N (ν p) (by push_cast; linarith)
    have h3 : (O p).valuation (g * SmoothHypersurfaces2.one2 x (t p) * π ^ (N - N ⌈/⌉ ν p)) ≤ (O p).valuation (map_log_jacobian_det D (u p) ^ N) := by
      rw [(ho p).valuation_le_iff_ord_le (mul_ne_zero (mul_ne_zero hgNeZero (hLocalBound p)) (pow_ne_zero _ hπ.1)) (pow_ne_zero _ (hJacobianMulAt p)),
        (ho p).mul (mul_ne_zero hgNeZero (hLocalBound p)) (pow_ne_zero _ hπ.1), (ho p).mul hgNeZero (hLocalBound p), (ho p).pow hπ.1, (ho p).pow (hJacobianMulAt p), (ho p).exists_uniform_multiplier_of_lifts hπ]
      linarith
    rw [one_mul, ← map_pow]
    refine le_trans ?_ h3
    simp only [map_mul]
    gcongr
    exact (valuation_coord_le_height2 x _ j).trans (ht' p).ge

end frames

end ProjectiveVarieties2.K.UniformizerOrderBounds
