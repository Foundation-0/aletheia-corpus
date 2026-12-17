/- Reading edition
Shows the exceptional sets are proper closed subsets, constructs auxiliary data and
calibrations, and combines tower bounds with main estimates to prove the effective and
uniform height inequality statements.
-/

import P.Vojta.A.AtlasAndTranscendenceBasisAssemblyPart3
import P.Arithmetic.L.LogPowerMainBound
import P.Arithmetic.G.GenusShiftedMainBound
import P.Arithmetic.E.EffectiveHeightInequalityFramework

noncomputable section
namespace ArithmeticCore.VarietyHeights
open NumberField Module TopologicalSpace ArithmeticCore.V.Vojta ArithmeticCore.Complete2 Variety2
open ArithmeticCore.V.SchemeSetting2 (IsRegularAt2 DetPairingExists)

theorem bounded_mono2 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : Bounded2 e H) : Bounded2 e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem bounded_polys_finite (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' hHPrime hHEq
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun hHEq fun i => ⟨s i, hs.elim (low hH · i) (low hHPrime · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : Variety2 k}

theorem regular_aeval_value {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, IsRegularAt2 P.pt (τ j)) (H : MvPolynomial σ ℤ) : IsRegularAt2 P.pt (MvPolynomial.aeval τ H) ∧
      P.value2 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value2 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ isRegularAt_algebraMap _ _, ?_⟩
    rw [h, P.value_algebraMap]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.value_add5 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing2 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.value_mul7 hp.1 (hτ j), hp.2]
    exact ⟨(localRing2 P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem isOpen_unit_locus (f : V.K) : IsOpen {x : V.X | IsUnitAt2 x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := exists_open_regular_of_regularAt hx.2.1
  obtain ⟨U', hU', h'⟩ := exists_open_regular_of_regularAt hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem support_isClosed (D : V.Divisor2) : IsClosed D.support2 :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | IsUnitAt2 y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (isOpen_unit_locus _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).inv2.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.eqn_ne_zero x)] at unit⟩

theorem generic_point_isUnit {f : V.K} (h : f ≠ 0) : IsUnitAt2 (genericPoint V.X) f :=
  ⟨h, is_regular_at_generic_point _, is_regular_at_generic_point _⟩

variable [NumberField k] {K D A : V.Divisor2} {g : ℕ}

theorem setup_exists (atlas : FiniteAtlasExistence) (bigBy : BigDivisorIsBigBy) (dual : DualBasisAndAlgebraicRelations) (rank : KaehlerRankEqDim)
    (form : DetPairingExists) (hK : K.IsCanonical2) (hA : A.IsBig2) : ∃ g, Nonempty (VojtaTowerData K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := bigBy k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := AtlasMainInequalityReduction.exists_smul_wedge_of_canonical rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz hAlgSize using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : AlgOfSize2 (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := hAlgSize y
    exact ⟨H, ne, bounded_mono2 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem exists_modulus_for_places (S : Finset (IndexSet k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.logNorm2 := by
  let p : IndexSet k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : IndexSet k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v hvMem => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p hvMem).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, IndexSet.logNorm2]
    | inr _ => rfl

namespace VojtaTowerData
variable (Δ : VojtaTowerData K D A g)

theorem exceptionalSet_isClosed (e : ℕ) : IsClosed (Δ.vojtaExceptionalSet e) := by
  refine (((support_isClosed K).union (support_isClosed D)).union (support_isClosed A)).union
    ((IsClosed.union ?_ (isOpen_unit_locus _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((bounded_polys_finite (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ Bounded2 e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (isOpen_unit_locus (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem exceptionalSet_ne_univ (e : ℕ) : Δ.vojtaExceptionalSet e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.vojtaExceptionalSet e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (generic_point_isUnit (K.eqn_ne_zero _))
  · exact h (generic_point_isUnit (D.eqn_ne_zero _))
  · exact h (generic_point_isUnit (A.eqn_ne_zero _))
  · exact h (genericPoint_mem_of_mem (Δ.nonempty i).choose_spec)
  · exact h (generic_point_isUnit Δ.sections.1.2.1)
  · refine h (generic_point_isUnit fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.vojtaExceptionalSet e ⊆ Δ.vojtaExceptionalSet e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, bounded_mono2 le size, h⟩)

theorem off_exceptional_props {F : Type} [Field F] [Algebra k F] {P : V.RationalPoint2 F} {e : ℕ} (off : P.pt ∉ Δ.vojtaExceptionalSet e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.support2 ∧ P.pt ∉ D.support2 ∧ P.pt ∉ A.support2 ∧
      IsUnitAt2 P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ Exceptional2 e' (P.value2 ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, bounded_mono2 le size, fun unit => P.value_ne_zero_iff_isUnitAt.2 unit ?_⟩))⟩
  exact (regular_aeval_value P Δ.atlas.τ (fun l => (Δ.atlas.embedCoordVars 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem exists_calibration {G : ℕ → ℕ} (coordBound : AtlasCoordinateBound G) (ε : ℝ) {lK2 localD localA : V.LocalHeight2}
    (hK : K.IsWeilFunction2 lK2) (hD : D.IsWeilFunction2 localD) (hA : A.IsWeilFunction2 localA) :
    ∃ N, Δ.IsVojtaModulus (G g) ε lK2 localD localA N := by
  obtain ⟨domainK, hDomainK⟩ := exists_weil_modulus k V _ _ Δ.atlas K Δ.κ lK2 (factorialPNat (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨domainD, hDomainD⟩ := exists_weil_modulus k V _ _ Δ.atlas D Δ.h localD (factorialPNat (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨domainA, hDomainA⟩ := exists_weil_modulus k V _ _ Δ.atlas A Δ.a localA (factorialPNat (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := AtlasMainInequalityReduction.local_equation_sum_lower_bound product_formula_properties_hold (adjoin_bounded_values_proof product_formula_properties_hold) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (factorialPNat (G g))
  refine ⟨domainK * (domainD * (domainA * (domainA * (M * M)))), hDomainK _, mul_left_comm domainD domainK _ ▸ hDomainD _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm domainD, mul_left_comm domainK]
    exact hDomainA _
  obtain ⟨all, -, -, hNotSuppA, unit, generic2⟩ := Δ.off_exceptional_props off
  have small := (coordBound g k V _ _ Δ.atlas Δ.size F P all).resolve_left (generic2 _ le_rfl)
  choose c hc using AtlasMainInequalityReduction.exists_isMaximizingPair2 Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) hNotSuppA unit fun w => small w _ (hc w)
  have hAbsBound := (abs_le.1 (AtlasMainInequalityReduction.finite_support_and_finsum_error product_formula_properties_hold domainA (localA F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using hDomainA 1 F P w (c w) (all _) hNotSuppA (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : IndexSet F, -Real.log (w.norm (P.value2 (Δ.a (c w)))) = x at low hAbsBound
  have hLowerBound : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold LocalHeight2.height2
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg domainK) pos.le, mul_nonneg (nonneg domainD) pos.le]

theorem height_inequality_of_bound {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : GlobalTruncatedHeightBound G e err)
    (hD : D.IsNormalCrossings2) {ε : ℝ} (pos : 0 < ε) {lK2 localD localA : V.LocalHeight2} {N : ℕ+}
    (hN : Δ.IsVojtaModulus (G g) ε lK2 localD localA N) (S : Finset (IndexSet k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.RationalPoint2 F} {B : ℕ} (off : P.pt ∉ Δ.vojtaExceptionalSet (max (G g) B)) {X Y : ℝ} (last : X + vojtaWeilErrorTerm S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : VojtaHeightInequality lK2 localD localA S ε P Y := by
  obtain ⟨all, hNotSuppK, hOff, hNotSuppA, -, generic2⟩ := Δ.off_exceptional_props off
  obtain ⟨R, unit, hR⟩ := exists_modulus_for_places S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, hApprox⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (localA.height2 P / finrank ℚ k) ≤
      ε * (localA.height2 P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize localA.height2 P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all hNotSuppK hOff hNotSuppA).resolve_left
      (generic2 _ (le_max_left _ _))).resolve_left (generic2 _ ((le j hj).1.trans (le_max_right _ _)))
    lK2 localD localA S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold vojtaWeilErrorTerm at last
  unfold VojtaHeightInequality
  linarith
end VojtaTowerData

theorem placeErrorTerm_nonneg (S : Finset (IndexSet k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ vojtaWeilErrorTerm S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((product_formula_properties_hold k).2.1 v 1 1).2.2.1)))
end

theorem log_power_bound_aux {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have hPowGeOne : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le hPowGeOne
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 hPowGeOne) hc,
    mul_nonneg (sub_nonneg.2 hPowGeOne) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans hPowGeOne) (mul_nonneg hc hx)]

theorem effective_statement_of_bounds (atlas : FiniteAtlasExistence) (bigBy : BigDivisorIsBigBy) (dual : DualBasisAndAlgebraicRelations) (rank : KaehlerRankEqDim)
    (form : DetPairingExists) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (coordBound : AtlasCoordinateBound G)
    (boundByDegree : GlobalTruncatedHeightBound G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : GlobalTruncatedHeightBound G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    effectiveHeightStatement G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨setup_exists atlas bigBy dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.exceptionalSet_isClosed e, Δ.exceptionalSet_ne_univ e⟩,
    fun ε pos lK2 localD localA => ⟨Δ.exists_calibration coordBound ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * logDiscPerDegree F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.height_inequality_of_bound boundByDegree hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.height_inequality_of_bound all hD pos hN S off (log_power_bound_aux B one (div_nonneg L (by positivity)) (placeErrorTerm_nonneg S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem uniform_of_effective {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : effectiveHeightStatement G T) : uniformHeightStatement := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S lK2 localD localA wK wD wA => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S lK2 localD localA wK wD wA => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos lK2 localD localA).1 wK wD wA
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos lK2 localD localA).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos lK2 localD localA).2 N hN S F P _ off).2 rfl⟩

open ArithmeticCore.V.AtlasAssembly

theorem towerBound_mono (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : atlasPlaceTowerBound b j ≤ atlasPlaceTowerBound b' j' := by
  have expTower (h : ℕ) {x y : ℕ} (le : x ≤ y) : StatementData.expTower h x ≤ StatementData.expTower h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact expTower 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open ArithmeticCore.V.SchemeSetting2 in
theorem importedVojtaExplicitProof : effectiveHeightStatement atlasSmallPointTowerBound atlasPlaceTowerBound :=
  have atlas := atlas_existence_reduction2 exists_integral_primitive_element affine_coordinates_exist regular_fraction_on_affine
    (local_diff_basis_of_fractions regular_fraction_on_affine)
  effective_statement_of_bounds atlas (big_by_reduction (rank_bound_of_denominator_and_aux exists_common_valuation_denominator trace_is_bounded_polynomial) atlas
    absolute_value_and_basis_data.dual valuative_center_exists) absolute_value_and_basis_data.dual rank_differentials_eq_dim det_pairing_exists towerBound_mono
    explicit_atlas_and_small_point_bounds.2 main_bound_at_data_size_add_degree main_bound_log_power

theorem importedVojtaBothDegreesProof : uniformHeightStatement := uniform_of_effective importedVojtaExplicitProof

end ArithmeticCore.VarietyHeights
