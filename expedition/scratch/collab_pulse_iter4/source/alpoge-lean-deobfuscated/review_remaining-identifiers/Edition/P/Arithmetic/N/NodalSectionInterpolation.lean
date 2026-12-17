/- Reading edition
Combines Riemann–Roch interpolation and compatibility at nodes to construct global
sections attaining prescribed component valuations, including a genus zero case.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing WithZero
open scoped Classical
namespace NodalInterpolation

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem exists_section_with_prescribed_residues (h : LargeDegreeDimensionAndApproximation) (D : Divisor3 k F) (A : Finset (Place2 k F)) (τ : Place2 k F → F) (w : Place2 k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (genus2 k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ riemannRochSpace D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, point2 Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (valuation_constant_le_one P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, point2 Q) P) := e P
  have q : (D - ∑ Q ∈ A, point2 Q : Divisor3 k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem exists_principal_neg_of_genus_zero (h : LargeDegreeDimensionAndApproximation) {D : Divisor3 k F} (g : (genus2 k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + principalDivisorOfFunction k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, hDiffNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := riemannRochSpace D) fun z => by
    rw [divisorSpaceDimension, z, finrank_bot] at e
    omega
  refine ⟨y, hDiffNeZero, ?_⟩
  have p := (mem_riemann_roch_iff_effective hDiffNeZero).1 hy
  have q : (principalDivisorOfFunction k y + D).degree = 0 := by rw [map_add, degree_principal_divisor, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem mul_mem_combinedStageValue {D : Divisor3 k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ riemannRochSpace (D + principalDivisorOfFunction k s)) : x * s ∈ riemannRochSpace D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [mem_riemann_roch_iff_effective (mul_ne_zero x0 s0), principal_divisor_mul x0 s0, add_assoc, add_comm _ D]
    exact (mem_riemann_roch_iff_effective x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → Place2 K L}

theorem valuation_reduced_parameter_eq_exp (c : Preliminaries5 W f) (b : GoodReductionData L W) (a : b.1 ∈ residualTranscendenceLocus W f) :
    b.2.1 (b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.v_eq_sum_V (b.1.reduce_ne_zero_iff.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L]

theorem exists_component_section_with_residues (h : WithPoleScaling) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : Preliminaries5 W f) (N : Finset (GoodReductionData L W))
    (w : Subring L → ResidueField W) {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ riemannRochSpace (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f)) - algebraMap _ _ (w (GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, hWitness, -⟩ := h.basic K L W hW
  have := (hWitness V).1
  have inj : Function.Injective fun p : Place2 (ResidueField W) V.residueField4 => (⟨V, p⟩ : GoodReductionData L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := exists_section_with_prescribed_residues h.hCombination4 (c.E V) (N.preimage _ inj.injOn) (fun p => V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f)))
    (fun p => w (GoodReductionData.localizedCoordinateSubring ⟨V, p⟩ f)) (fun p => valuation_reduced_parameter_eq_exp c ⟨V, p⟩ hV) (by unfold ResidualTranscendentalValuation.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem compatible_section_of_matching_evaluations (h : WithPoleScaling) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) (c : Preliminaries5 W f)
    (w : Subring L → ResidueField W) {y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4} (hy : ∀ V ∈ residualTranscendenceLocus W f, y V ∈ riemannRochSpace (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = w (b.localizedCoordinateSubring f)) : c.IsCompatibleSection y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem exists_section_attaining_component_bound (h : WithPoleScaling) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) (c : Preliminaries5 W f) {b : GoodReductionData L W}
    (hb : b.1 ∈ residualTranscendenceLocus W f) (d : ∀ V ∈ residualTranscendenceLocus W f, V ≠ b.1 → 2 * V.g - 1 + ν.componentBranchCount V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.componentBranchCount b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ riemannRochSpace c.D, (∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V) ∧ b.2.1 (b.1.reduce2 z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ residualTranscendenceLocus W f) => exists_component_section_with_residues h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold MarkedReductionData.componentBranchCount at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (compatible_section_of_matching_evaluations h hW ν c 1 hy fun a n => a.2.ev_eq_of_residue (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, valuation_reduced_parameter_eq_exp c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : WithPoleScaling) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) (c : Preliminaries5 W f) {V₀ : ResidualTranscendentalValuation L W}
    (h₀ : V₀ ∈ residualTranscendenceLocus W f) (d : ∀ V ∈ residualTranscendenceLocus W f, V ≠ V₀ → 2 * V.g - 1 + ν.componentBranchCount V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.localizedCoordinateSubring f = a'.localizedCoordinateSubring f → a = a') :
    ∃ z ∈ riemannRochSpace c.D, (∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V) ∧ V₀.reduce2 z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.localizedCoordinateSubring f = O →
      a.2.ev (1 / a.1.reduce2 (c.t (a.localizedCoordinateSubring f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.localizedCoordinateSubring f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ residualTranscendenceLocus W f) (q : V ≠ V₀) => exists_component_section_with_residues h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (compatible_section_of_matching_evaluations h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ mem_riemann_roch_iff_valuation_le.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.ev_eq_of_residue (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem exists_add_principal_specialization (h : WithPoleScaling) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : Preliminaries5 W f) {s : L}
    (u : ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation s = 1) :
    ∃ c' : Preliminaries5 W f, c'.D = c.D + principalDivisorOfFunction K s ∧ ∀ V, c'.E V = c.E V + principalDivisorOfFunction _ (V.reduce2 s) := by
  obtain ⟨_, _, hWitness, -⟩ := h.basic K L W hW
  obtain ⟨c', -, hcPrimeMem5, hcPrimeSpec3⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -principalDivisorOfFunction K s, fun V => -principalDivisorOfFunction _ (V.reduce2 s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, principal_divisor_apply], fun a n => by
      have := (hWitness a.1).1
      rw [Finsupp.neg_apply, principal_divisor_apply]⟩ (-1)
  exact ⟨c', by rw [hcPrimeMem5, neg_one_zsmul, neg_neg], fun V => by rw [hcPrimeSpec3, neg_one_zsmul, neg_neg]⟩

end NodalInterpolation
open NodalInterpolation

theorem algebraicIndependent (h : WithPoleScaling) : CurveHeightHypotheses.ResidueValueExists := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact exists_section_attaining_component_bound h hW ν c hb d d'
  obtain ⟨_, _, hWitness, -⟩ := h.basic K L W hW
  have : ∀ V : ResidualTranscendentalValuation L W, ∃ y : V.residueField4, y ≠ 0 ∧ (V = b.1 → c.E V + principalDivisorOfFunction _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (hWitness b.1).1
      exact (exists_principal_neg_of_genus_zero h.hCombination4 g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y hDiffNeZero hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation s = 1 := fun V a => V.reduce_ne_zero_iff.1 ((hs V a).2.trans_ne (hDiffNeZero V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', hcPrimeMem5, hcPrimeSpec3⟩ := exists_add_principal_specialization h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := NodalInterpolation.trivial h hW ν c' hb (fun V a q => by
    have := (hWitness V).1
    rw [hcPrimeSpec3, map_add, degree_principal_divisor, add_zero]; exact d V a q) g (by rw [hcPrimeSpec3, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ riemannRochSpace c.D := NodalInterpolation.mul_mem_combinedStageValue s0 (divisor_space_mono hcPrimeMem5.le hx)
  have r₁ : ∀ V ∈ residualTranscendenceLocus W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (hWitness b.1).1
  rw [b.1.residue_mul2 (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.v_eq_sum_V (hDiffNeZero _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, principal_divisor_apply]

end ArithmeticCore.Pipeline.CurveHeightHypotheses
