/- Reading edition
Constructs sections with prescribed local divisors and, for a genus zero component without
collisions, produces a new transcendental element whose cover omits that component while
preserving point identifications.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.ComponentRemoval
open coordinateData.V IsLocalRing

theorem exists_single_pole_vanishing_on_finset (h : LargeDegreeDimensionAndApproximation) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [hasGraphSizeBound k F]
    {A : Set (Place2 k F)} (hA : A.Finite) (M : ℤ) : ∃ (P : Place2 k F) (n : ℤ) (y : F), P ∉ A ∧ M ≤ n ∧ 0 < n ∧
      y ∈ riemannRochSpace (n • point2 P) ∧ P.1 y = WithZero.exp n ∧ ∀ R ∈ A, R.1 y < 1 := by
  classical
  lift A to Finset (Place2 k F) using hA
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset A
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, M ≤ n ∧ 2 * (genus2 k F : ℤ) + A.card + 1 ≤ n :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  set D : Divisor3 k F := n • point2 P - ∑ Q ∈ A, point2 Q with hD
  have d : D.degree = n - A.card := by simp [hD]
  have d' : (D - point2 P).degree = n - A.card - 1 := by simp [d]
  have e := (h k F).1 D (by omega)
  have e' := (h k F).1 (D - point2 P) (by omega)
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ riemannRochSpace D, y ∉ riemannRochSpace (D - point2 P) := by
    by_contra! c
    have : divisorSpaceDimension D ≤ divisorSpaceDimension (D - point2 P) := Submodule.finrank_mono c
    omega
  refine ⟨P, n, y, hP, h1, by omega, divisor_space_mono (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp)) hy, ?_,
    fun R hR => (mem_riemann_roch_iff_valuation_le.1 hy R).trans_lt ?_⟩
  · rw [valuation_eq_of_mem_not_mem_sub_point hy ny]; simp [hD, Finsupp.single_apply, hP]
  · have ne : P ≠ R := fun c => hP (c ▸ hR)
    have : D R = -1 := by simp [hD, Finsupp.single_apply, ne, Finset.mem_coe.1 hR]
    rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → Place2 K L}

open Classical in
theorem exists_section_with_prescribed_divisors (h : HypSemistable) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q)
    (P : ∀ V : ResidualTranscendentalValuation L W, Place2 (ResidueField W) V.residueField4) (n : ResidualTranscendentalValuation L W → ℤ) (hn : ∀ V, 0 ≤ n V)
    (hP : ∀ V, (⟨V, P V⟩ : GoodReductionData L W) ∉ ν.N) (s : Finset (ResidualTranscendentalValuation L W)) (hs : ∀ V ∈ s, V ∈ residualTranscendenceLocus W f) :
    ∃ c : Preliminaries5 W f, 0 ≤ c.D ∧ ∀ V, c.E V = if V ∈ s then n V • point2 (P V) else 0 := by
  obtain ⟨-, ⟨c₀, -⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c, -, e, e'⟩ := add c₀ c₀ (-1)
    exact ⟨c, by simp [e], fun V => by simp [e']⟩
  | insert V s hNormSum ih =>
    obtain ⟨c, d, e⟩ := ih fun V' a => hs V' (Finset.mem_insert_of_mem a)
    obtain ⟨R, hR⟩ := (h.basisBounds K L W hW f ν.tr _ (hb ⟨V, P V⟩).1 ((hb ⟨V, P V⟩).2 f).1).2.1
    obtain ⟨⟨c', d', e₁, e₂⟩, -⟩ :=
      (h.residueGluingAndLifting K L W hW f m Q ν).2 ⟨V, P V⟩ (hs V (Finset.mem_insert_self _ _)) (hP V) R hR
    obtain ⟨c'', -, d'', e''⟩ := add c c' (n V)
    refine ⟨c'', ?_, fun V' => ?_⟩
    · rw [d'', d']; exact add_nonneg d (smul_nonneg (hn V) (by simp))
    · rw [e'', e]
      by_cases a : V' = V
      · subst a
        rw [ite_eq_right hNormSum, ite_eq_left (Finset.mem_insert_self _ _), zero_add]; exact congrArg _ e₁
      · simp [e₂ V' a, a]

theorem exists_function_excluding_rational_component (h : HypSemistable) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) {V₀ : ResidualTranscendentalValuation L W}
    (h₀ : V₀ ∈ residualTranscendenceLocus W f) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b = b') :
    ∃ x, ¬ HasTranscendentalResidue K V₀.V x ∧ (∀ V ∈ residualTranscendenceLocus W f, V ≠ V₀ → HasTranscendentalResidue K V.V x) ∧
      ∀ U, LiesOver3 W U → x ∈ localizedCoordinateSubring W f U ∨ x⁻¹ ∈ localizedCoordinateSubring W f U := by
  classical
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  have fn : ∀ V : ResidualTranscendentalValuation L W, hasGraphSizeBound (ResidueField W) V.residueField4 := fun V => (hV V).1
  have fin := (h.closure K L W hW f ν.tr).1.subset (Set.sdiff_subset (t := {V₀}))
  have hFiberFinite : ∀ V : ResidualTranscendentalValuation L W, {p : Place2 (ResidueField W) V.residueField4 | (⟨V, p⟩ : GoodReductionData L W) ∈ ν.N}.Finite := fun V =>
    Set.Finite.preimage (f := fun p : Place2 (ResidueField W) V.residueField4 => (⟨V, p⟩ : GoodReductionData L W)) (s := ↑ν.N)
      (fun p _ q _ e => by cases e; rfl) ν.N.finite_toSet
  choose P n y hP h1 h2 hy ex z using fun V : ResidualTranscendentalValuation L W =>
    exists_single_pole_vanishing_on_finset h.hCombination4 (k := ResidueField W) (F := V.residueField4) (hFiberFinite V) (2 * V.g - 1 + ν.componentBranchCount V)
  obtain ⟨c, d, e⟩ :=
    exists_section_with_prescribed_divisors h hW ν P n (fun V => (h2 V).le) hP fin.toFinset fun V a => (fin.mem_toFinset.1 a).1
  have e₀ : c.E V₀ = 0 := by simp [e]
  have e₁ : ∀ V ∈ residualTranscendenceLocus W f, V ≠ V₀ → c.E V = n V • point2 (P V) := fun V a b => by simp [e, a, b]
  have hValExp : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.2.1 (b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = WithZero.exp (c.E b.1 b.2) :=
    fun b a => by rw [c.closed b a]; exact b.2.v_eq_sum_V (b.1.reduce_ne_zero_iff.2 (c.unit b a))
  have e₂ : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.1 = V₀ ∨ b.2 ≠ P b.1 → c.E b.1 b.2 = 0 := fun ⟨V, p⟩ a o => by
    by_cases a' : V = V₀
    · subst a'; simp [e₀]
    · simp [e₁ V a a', (o.resolve_left a').symm]
  have node : ∀ b ∈ ν.N, b.2.ev ((if b.1 = V₀ then 0 else y b.1) / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = 0 := fun b a => by
    refine b.2.ev_eq_of_residue ?_
    rw [map_zero, sub_zero, map_div₀, hValExp b (ν.on b a), e₂ b (ν.on b a) (.inr fun q => hP b.1 (q ▸ a)),
      WithZero.exp_zero, div_one]
    split_ifs
    · simp
    · exact z b.1 b.2 a
  obtain ⟨x, hxMem, hx⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g₀, e₀]) self
    (fun V a b => by simpa [e₁ V a b] using h1 V) (fun V => if V = V₀ then 0 else y V) ⟨fun V a => by
      beta_reduce
      split_ifs with b
      · exact zero_mem _
      · exact e₁ V a b ▸ hy V, fun b b' a a' l => by
      by_cases q : b = b'
      · subst q; rfl
      · have two := (h.exact K L W hW f m Q ν).2.1
        exact (node b (two b b' a a' l q).1).trans (node b' (two b' b a' a l.symm (Ne.symm q)).1).symm⟩
  refine ⟨x, fun a => ?_, fun V a b => ((hV V).2.2.1 x).2 ?_, fun U hU => ?_⟩
  · have := ((hV V₀).2.2.1 x).1 a
    rw [(hx V₀ h₀).2, ite_eq_left rfl] at this
    exact this isAlgebraic_zero
  · rw [(hx V a).2, ite_eq_right b]
    refine transcendental_of_val_ne_one (P V) (fun q => by simpa [q] using (ex V).symm) ?_
    rw [ex, ← WithZero.exp_zero, Ne, WithZero.exp_inj]; exact (h2 V).ne'
  by_cases mv : HasTranscendentalResidue K U f
  · rw [(h.valuationBounds K L W hW f ν.tr U hU).2.2.2.2.2.1 mv]; exact U.mem_or_inv_mem x
  obtain ⟨b, hbMem, l⟩ := (h.basisBounds K L W hW f ν.tr U hU mv).1
  rw [← l]
  obtain ⟨t0, sec⟩ := (h.sections K L W hW f ν.tr).1 c
  obtain ⟨-, -, le, inv, -⟩ := h.valuationBounds K L W hW f ν.tr _ (hb b).1
  have t0 : c.t (b.localizedCoordinateSubring f) ≠ 0 := t0 _ (hb b).1 ((hb b).2 f).1
  have a₁ : x / c.t (b.localizedCoordinateSubring f) ∈ b.localizedCoordinateSubring f := (sec x hxMem fun V a => (hx V a).1).1 _ (hb b).1 ((hb b).2 f).1
  have a₂ : 1 / c.t (b.localizedCoordinateSubring f) ∈ b.localizedCoordinateSubring f := (sec 1 (divisor_space_mono d (mem_riemann_roch_iff_valuation_le.2 fun _ => by simp)) fun V _ => one_mem _).1 _
    (hb b).1 ((hb b).2 f).1
  have unit : ∀ w ∈ b.1.V, w / c.t (b.localizedCoordinateSubring f) ∈ b.localizedCoordinateSubring f → b.2.1 (b.1.reduce2 w) = WithZero.exp (c.E b.1 b.2) →
      (w / c.t (b.localizedCoordinateSubring f))⁻¹ ∈ b.localizedCoordinateSubring f := fun w a a' q => by
    refine inv _ a' (((b.ring.valuation_le_one_iff _).2 (le a')).antisymm (not_lt.1 fun s => ?_))
    have := (((hb b).2 _).2.2.1 s).2
    rw [b.1.reduce_div a (c.unit b hbMem), map_div₀, q, hValExp b hbMem, div_self (by simp)] at this
    exact lt_irrefl _ this
  by_cases o : b.1 = V₀ ∨ b.2 ≠ P b.1
  · have := mul_mem a₁ (unit 1 (one_mem _) a₂ (by rw [e₂ b hbMem o, b.1.reduce_one4]; simp))
    exact .inl (by simpa [t0] using this)
  · push Not at o
    have := mul_mem a₂ (unit x (hx _ hbMem).1 a₁ (by rw [(hx _ hbMem).2, ite_eq_right o.1, e₁ _ hbMem o.1, o.2, ex]; simp))
    exact .inr (by simpa [t0, div_eq_mul_inv] using this)

theorem exists_transcendental_removing_component (h : HypSemistable) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) {V₀ V₁ : ResidualTranscendentalValuation L W}
    (h₀ : V₀ ∈ residualTranscendenceLocus W f) (h₁ : V₁ ∈ residualTranscendenceLocus W f) (ne : V₁ ≠ V₀) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b = b') :
    ∃ x, Transcendental K x ∧ residualTranscendenceLocus W x = residualTranscendenceLocus W f \ {V₀} ∧
      (∀ b b' : GoodReductionData L W, b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b.localizedCoordinateSubring x = b'.localizedCoordinateSubring x) ∧
      (∀ j, (ν.points9 j).localizedCoordinateSubring x = localizedCoordinateSubring W x (compositeValuationSubring W (Q j))) ∧
      ∀ b b' : GoodReductionData L W, b.1 = V₀ → b'.1 = V₀ → b.localizedCoordinateSubring x = b'.localizedCoordinateSubring x := by
  obtain ⟨x, n₀, mv, reg⟩ := exists_function_excluding_rational_component h hW ν h₀ g₀ self
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have tr : Transcendental K x := ((hV V₁).2.2.2 x (mv V₁ h₁ ne)).1
  have keep := fun U hU => ((h.valuationBounds K L W hW f ν.tr U hU).2.2.2.2.2.2.2.2 x tr (reg U hU)).2
  have one : ∀ b : GoodReductionData L W, b.1 = V₀ → localizedCoordinateSubring W x V₀.V = b.localizedCoordinateSubring x := fun ⟨V, p⟩ a => by
    obtain rfl : V = V₀ := a
    obtain ⟨-, -, le, -, -, -, val, eq, -⟩ := h.valuationBounds K L W hW x tr V.V V.above
    refine (eq _ (hb ⟨V, p⟩).1).2 fun z hz => ⟨((hb ⟨V, p⟩).2 z).2.1.2 ⟨le hz, ?_⟩,
      fun s => ((hb ⟨V, p⟩).2 z).2.2.2 ⟨le hz, ?_⟩⟩
    · obtain ⟨a, ha, s⟩ := val n₀ z hz
      have a' := (V.above a).2 ha
      have := (V.reduce_eq_zero_iff2 (sub_mem (le hz) a')).2 s
      rw [V.reduce_sub5 (le hz) a', sub_eq_zero, V.reduce_algebraMap3 ⟨a, ha⟩] at this
      change p.1 (V.reduce2 z) ≤ 1
      rw [this]; exact valuation_constant_le_one p _
    · change p.1 (V.reduce2 z) < 1
      rw [(V.reduce_eq_zero_iff2 (le hz)).2 s]; simp
  refine ⟨x, tr, Set.ext fun V => ⟨fun a => ⟨by_contra fun c => ?_, fun e => n₀ (e ▸ a)⟩, fun a => mv V a.1 a.2⟩,
    fun b b' => keep _ (hb b).1 _ (hb b').1, fun j => keep _ (hb _).1 _ (hQ _).1 (ν.centre j),
    fun b b' a a' => (one b a).symm.trans (one b' a')⟩
  have val := (h.valuationBounds K L W hW f ν.tr V.V V.above).2.2.2.2.2.2.1 c
  rcases reg V.V V.above with r | r
  · obtain ⟨_, -, s⟩ := val _ r
    exact s.not_ge (a.2 _)
  · obtain ⟨_, -, s⟩ := val _ r
    rw [← (h.closure K L W hW x tr).2.2.1] at a
    exact s.not_ge (a.2 _)

end ArithmeticCore.Pipeline.ComponentRemoval
