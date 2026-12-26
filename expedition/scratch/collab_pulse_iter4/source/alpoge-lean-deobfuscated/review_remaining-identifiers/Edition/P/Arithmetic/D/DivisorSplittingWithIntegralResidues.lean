/- Reading edition
Uses divisor degree bounds and residue approximation to split a function as a sum
involving a multiple of f while retaining integrality of its coefficient.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline
namespace IntegralDivisorSplitting
open coordinateData.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem residue_sum_smul (V : ResidualTranscendentalValuation L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.reduce2 (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.reduce2 (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.residue_zero]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.residue_add2 (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.residue_mul2 ((V.above _).2 (a i).2) (he i), V.reduce_algebraMap3]

section Field
variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem negPart_coordWeight_cases (hfNeZero3 : f ≠ 0) (P : Place2 K L) : P.1 f ≤ 1 ∧ (principalDivisorOfFunction K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((principalDivisorOfFunction K f)⁻ P) = P.1 f := by
  have := pole_divisor_spec (k := K) hfNeZero3 P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem mem_riemannRoch_negPart (hfNeZero3 : f ≠ 0) : f ∈ riemannRochSpace (principalDivisorOfFunction K f)⁻ := mem_riemann_roch_iff_valuation_le.2 fun P => pole_divisor_spec (k := K) hfNeZero3 P ▸ le_max_right _ _

theorem mem_of_mul_mem (hfNeZero3 : f ≠ 0) {D : Divisor3 K L} {y : L} (h : y ∈ riemannRochSpace (D + (principalDivisorOfFunction K f)⁻)) (h' : f * y ∈ riemannRochSpace (D + (principalDivisorOfFunction K f)⁻)) :
    y ∈ riemannRochSpace D := mem_riemann_roch_iff_valuation_le.2 fun P => by
  rcases negPart_coordWeight_cases hfNeZero3 P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using mem_riemann_roch_iff_valuation_le.1 h P
  · have := mem_riemann_roch_iff_valuation_le.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (hfNeZero3 : f ≠ 0) {x : L} (h : ∀ P : Place2 K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ riemannRochSpace (n • (principalDivisorOfFunction K f)⁻) := by
  obtain ⟨E, -, hE⟩ := exists_effective_divisor_mem (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, mem_riemann_roch_iff_valuation_le.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases negPart_coordWeight_cases hfNeZero3 P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (mem_riemann_roch_iff_valuation_le.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : LargeDegreeDimensionAndApproximation) (hfNeZero3 : f ≠ 0) {D : Divisor3 K L} (hD : 2 * (genus2 K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ riemannRochSpace (D + (principalDivisorOfFunction K f)⁻ + (principalDivisorOfFunction K f)⁻)) : ∃ b ∈ riemannRochSpace (D + (principalDivisorOfFunction K f)⁻), x - f * b ∈ riemannRochSpace (D + (principalDivisorOfFunction K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (principalDivisorOfFunction K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases negPart_coordWeight_cases hfNeZero3 P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := mem_riemann_roch_iff_valuation_le.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, mem_riemann_roch_iff_valuation_le.2 fun P => ?_⟩
  rcases negPart_coordWeight_cases hfNeZero3 P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using mem_riemann_roch_iff_valuation_le.1 hx P) ?_
    simpa using mul_le_mul' l (mem_riemann_roch_iff_valuation_le.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypSupportPoint) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem exists_approx_mem_cover (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ residualTranscendenceLocus W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ residualTranscendenceLocus W f, u' ∈ V.V ∧ V.reduce2 u' = V.reduce2 (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ residualTranscendenceLocus W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, hLSpec, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have hBasisMem := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact hLSpec (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (hBasisMem i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (hBasisMem i).2)
    rw [eq'] at r
    obtain ⟨a, ha, hAEq⟩ := (he (e i - u')).2 ⟨sub_mem (hBasisMem i).1 (Submodule.mem_sup_left hu'),
      fun V hVMem10 => sub_mem ((hBasisMem i).2 V hVMem10) (r V hVMem10).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := residue_sum_smul V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (hBasisMem j).2 _ V.2
      rw [← hAEq, V.1.reduce_sub5 ((hBasisMem i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l hAEq
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V hVMem10 => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((hBasisMem i).2 V hVMem10)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem compatible_of_pole_twist {c c' : Preliminaries5 W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ residualTranscendenceLocus W f, c'.E V = c.E V + (principalDivisorOfFunction (ResidueField W) (V.reduce2 f))⁻) {y y' : ∀ V : ResidualTranscendentalValuation L W, V.residueField4}
    (e : ∀ V ∈ residualTranscendenceLocus W f, y' V = V.reduce2 f * y V) (hy : c'.IsCompatibleSection y) (hy' : c'.IsCompatibleSection y') : c.IsCompatibleSection y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have hfNeZero3 : ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact mem_of_mul_mem (hfNeZero3 V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.localizedCoordinateSubring f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.residue_mul2 m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.residue_mul2 m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (hfNeZero3 _ m),
      mul_div_mul_left _ _ (hfNeZero3 _ m')] at this

variable {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem degree3 (c : Preliminaries5 W f) (hc : ∀ V ∈ residualTranscendenceLocus W f, 2 * V.g - 1 + ν.componentBranchCount V ≤ (c.E V).degree) :
    2 * (genus2 K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : GoodReductionData L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.componentBranchCount V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.componentBranchCount V := by rw [s]; simp [MarkedReductionData.componentBranchCount]
  omega

theorem exists_riemannRoch_integral_split (c : Preliminaries5 W f) (hc : ∀ V ∈ residualTranscendenceLocus W f, 2 * V.g - 1 + ν.componentBranchCount V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ riemannRochSpace (c.D + (principalDivisorOfFunction K f)⁻ + (principalDivisorOfFunction K f)⁻)) (hInCover : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) :
    ∃ b ∈ riemannRochSpace (c.D + (principalDivisorOfFunction K f)⁻), x - f * b ∈ riemannRochSpace (c.D + (principalDivisorOfFunction K f)⁻) ∧ ∀ V ∈ residualTranscendenceLocus W f, b ∈ V.V := by
  have hfNeZero3 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, hpProp2, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, hpProp2] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.hCombination4 hfNeZero3 (degree3 h hW ν c hc) hx
  have m₁ : ∀ u ∈ riemannRochSpace c.D, b - u ∈ riemannRochSpace (c.D + (principalDivisorOfFunction K f)⁻) := fun u hu =>
    sub_mem hb (divisor_space_mono (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ riemannRochSpace c.D, x - f * (b - u) ∈ riemannRochSpace (c.D + (principalDivisorOfFunction K f)⁻) := fun u hu => by
    convert add_mem ha (mul_mem_combinedStageValue hu (mem_riemannRoch_negPart hfNeZero3)) using 1; ring
  obtain ⟨u, hu, r⟩ := exists_approx_mem_cover h hW ν.tr (riemannRochSpace c.D) b fun l u hu lt r => by
    have hLMem : ∀ V : ResidualTranscendentalValuation L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V hVMem10 _ => hc V hVMem10) _
      (compatible_of_pole_twist h hW ht (fun V hVMem10 => pE V hVMem10 ▸ hE V) (fun V hVMem10 => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V hVMem10 =>
          sub_mem (mul_mem hVMem10.1 (r V hVMem10)) (mul_mem (hLMem V) (hInCover V hVMem10))).2)
    · rw [V.reduce_sub5 (mul_mem hVMem10.1 (r V hVMem10)) (mul_mem (hLMem V) (hInCover V hVMem10)), V.residue_mul2 hVMem10.1 (r V hVMem10),
        V.residue_mul2 (hLMem V) (hInCover V hVMem10), V.reduce_algebraMap3 ⟨l, (V.above l).1 (hLMem V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end IntegralDivisorSplitting
open IntegralDivisorSplitting coordinateData.V

theorem generation_of_integral_splitting (h : HypSupportPoint) : IntegralClosureGeneratedByBoundedPoles := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have hfNeZero3 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', hInCover⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound hfNeZero3 ((top x).1 hx')
  have pos : 0 ≤ (principalDivisorOfFunction K f)⁻ := negPart_nonneg _
  replace hn : x ∈ riemannRochSpace ((n + 2) • (principalDivisorOfFunction K f)⁻) := divisor_space_mono (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, hpProp2, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact mem_gen_of_mem ⟨hn, hInCover⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (principalDivisorOfFunction K f)⁻ = (n + 2) • (principalDivisorOfFunction K f)⁻ := by rw [hD, hpProp2, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, hBSpec⟩ := exists_riemannRoch_integral_split h hW ν c (fun V hVMem10 => by
      rw [hE, pE V hVMem10, map_add]
      exact le_add_of_le_of_nonneg (hd V hVMem10) (DivisorTheory.degree_nonneg2 (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) hInCover
    rw [e] at ha hb
    have hFMem : f ∈ riemannRochSpace (2 • (principalDivisorOfFunction K f)⁻) := divisor_space_mono (by rw [two_smul]; exact le_add_of_nonneg_right pos) (mem_riemannRoch_negPart hfNeZero3)
    simpa using add_mem (ih (fun V hVMem10 => sub_mem (hInCover V hVMem10) (mul_mem hVMem10.1 (hBSpec V hVMem10))) ha)
      (mul_mem (mem_gen_of_mem (x := f) (by exact ⟨hFMem, fun V hVMem10 => hVMem10.1⟩)) (ih hBSpec hb))

end ArithmeticCore.Pipeline
