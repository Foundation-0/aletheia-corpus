import PCurvature.Basic.LinearDescent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic

noncomputable section
namespace PCurvatureTheory.Sys
open Polynomial Matrix
open scoped PowerSeries
variable {K L ι : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] {S : Sys K ι} (f : K →+* L)

theorem _root_.PCurvatureTheory.Fund.isIntegral_map {x : K} : IsIntegral ℤ (f x) ↔ IsIntegral ℤ x := isIntegral_algHom_iff f.toIntAlgHom f.injective

theorem _root_.PCurvatureTheory.smallDenominators_map {y : K⟦X⟧} : SmallDenominators (PowerSeries.map f y) ↔ SmallDenominators y := by
  simp only [SmallDenominators, ← Fund.isIntegral_map f, map_mul, map_natCast, PowerSeries.coeff_map]

theorem arithmetic_map : (S.map f).Arithmetic ↔ S.Arithmetic := by
  have (x : K) : IsAlgebraic ℤ (f x) ↔ IsAlgebraic ℤ x := isAlgebraic_algHom_iff f.toIntAlgHom f.injective
  simp [Arithmetic, Sys.map, this]

theorem flat_map : (S.map f).Flat ↔ S.Flat := by
  refine and_congr (arithmetic_map f) (exists_congr fun M => and_congr_right fun _ => forall₅_congr fun p hp i j k => ?_)
  have h1 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h2 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  simp only [← inv_mul_eq_iff_eq_mul₀ h1, ← inv_mul_eq_iff_eq_mul₀ h2, exists_eq_right']
  simp [Sys.map, higher_map, ← Fund.isIntegral_map f]

theorem isG_map : (S.map f).IsG ↔ S.IsG := by simp [IsG, arithmetic_map, fund_map, smallDenominators_map]

theorem irred_map : (S.map f).Irred ↔ S.Irred := by simp only [irred_iff, fund_map, map_apply, linearIndependent_series_map]

theorem algebraic_map : (S.map f).Algebraic ↔ S.Algebraic := by simp only [Algebraic, fund_map, map_apply, isAlgebraic_series_map]

theorem deg_map : (S.map f).deg = S.deg := by simp [deg, Sys.map]

theorem tame_map (h : S.q.Splits) : (S.map f).Tame ↔ S.Tame := by
  have key (s : K) : Puiseux (taylor (f s) (S.map f).q) ((S.map f).A.map fun a => X * taylor (f s) a) ↔
      Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a) := by
    rw [← puiseux_map f]
    simp [Sys.map, Function.comp_def]
  refine and_congr (iff_of_true (h.map f) h) (and_congr ⟨fun H s => (key s).1 (H _), fun H s => ?_⟩ ?_)
  · by_cases hs : (S.map f).q.eval s = 0
    · obtain ⟨s, rfl⟩ := h.mem_range_of_isRoot S.q_ne_zero (i := f) hs
      exact (key s).2 (H s)
    · exact puiseux_of_ordinary _ hs
  · rw [← puiseux_map f, deg_map]
    simp [Sys.map, Function.comp_def, ← reflect_map]

theorem arithmetic [NumberField K] (S : Sys K ι) : S.Arithmetic := by
  have (x : K) : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)
  simp [Arithmetic, this]

theorem Arithmetic.exists_finset (h : S.Arithmetic) :
    ∃ t : Finset K, (∀ z ∈ t, IsAlgebraic ℤ z) ∧ ∀ k, S.q.coeff k ∈ t ∧ ∀ i j, (S.A i j).coeff k ∈ t := by
  refine ⟨(S.q.finite_range_coeff.union (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (S.A i j).finite_range_coeff)).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion]
  refine ⟨?_, fun k => ⟨.inl ⟨k, rfl⟩, fun i j => .inr ⟨i, j, k, rfl⟩⟩⟩
  rintro _ (⟨k, rfl⟩ | ⟨i, j, k, rfl⟩)
  exacts [(h k).1, (h k).2 i j]

theorem exists_eq_map (S : Sys L ι) (h : ∀ k, S.q.coeff k ∈ Set.range f ∧ ∀ i j, (S.A i j).coeff k ∈ Set.range f) :
    ∃ T : Sys K ι, T.map f = S := by
  have lift (p : L[X]) (hp : ∀ k, p.coeff k ∈ Set.range f) : ∃ g : K[X], g.map f = p := (mem_lifts p).1 ((lifts_iff_coeff_lifts p).2 hp)
  obtain ⟨q, hq⟩ := lift S.q fun k => (h k).1
  choose A hA using fun i j => lift (S.A i j) fun k => (h k).2 i j
  refine ⟨⟨q, .of A, by simpa [← hq] using S.unit⟩, ?_⟩
  cases S
  simp only [Sys.map, Sys.mk.injEq]
  exact ⟨hq, Matrix.ext hA⟩

theorem _root_.PCurvatureTheory.Fund.exists_galois (s : Finset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ IsGalois ℚ F ∧ ∀ z ∈ s, z ∈ F := by
  let P := ∏ z ∈ s, minpoly ℚ z
  let F := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have : P.IsSplittingField ℚ F := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional F P
  have := Normal.of_isSplittingField (E := F) P
  refine ⟨F, {}, {}, fun z hz => IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨?_, ?_⟩)⟩
  · exact Finset.prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (hs z hz).isIntegral
  · exact (map_prod _ _ _).trans (Finset.prod_eq_zero hz (minpoly.aeval ℚ z))

theorem Arithmetic.exists_field {S : Sys ℂ ι} (h : S.Arithmetic) (s : Finset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ IsGalois ℚ F ∧ (∀ z ∈ s, z ∈ F) ∧ ∃ T : Sys F ι, T.map (algebraMap F ℂ) = S ∧ T.q.Splits := by
  obtain ⟨t, ht, hS⟩ := h.exists_finset
  simp only [IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ] at ht
  have lift (F : IntermediateField ℚ ℂ) (hF : ∀ z ∈ t, z ∈ F) : ∃ T : Sys F ι, T.map (algebraMap F ℂ) = S :=
    S.exists_eq_map _ fun k => ⟨⟨⟨_, hF _ (hS k).1⟩, rfl⟩, fun i j => ⟨⟨_, hF _ ((hS k).2 i j)⟩, rfl⟩⟩
  have hr (z) (hz : z ∈ S.q.roots.toFinset) : IsAlgebraic ℚ z := by
    obtain ⟨F, _, -, hF⟩ := Fund.exists_galois t ht
    obtain ⟨T, rfl⟩ := lift F hF
    exact IsAlgebraic.restrictScalars ℚ (S := F) ⟨T.q, mem_aroots.1 (Multiset.mem_toFinset.1 hz)⟩
  obtain ⟨F, h1, h2, hF⟩ := Fund.exists_galois (s ∪ (t ∪ S.q.roots.toFinset)) (by simp only [Finset.forall_mem_union]; exact ⟨hs, ht, hr⟩)
  simp only [Finset.forall_mem_union] at hF
  obtain ⟨T, rfl⟩ := lift F hF.2.1
  exact ⟨F, h1, h2, hF.1, T, rfl, .of_splits_map (algebraMap F ℂ) (IsAlgClosed.splits _) fun z hz => ⟨⟨z, hF.2.2 z (Multiset.mem_toFinset.2 hz)⟩, rfl⟩⟩

theorem _root_.PCurvatureTheory.Fund.exists_denominator (t : Finset K) (ht : ∀ z ∈ t, IsAlgebraic ℤ z) : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ t, IsIntegral ℤ (M * z) := by
  choose! m h0 hm using fun z hz => (ht z hz).exists_integral_multiple
  refine ⟨(∏ z ∈ t, m z).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 h0), fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem m hz)
  rw [← Int.cast_natCast, hc, ← zsmul_eq_mul, mul_comm, mul_smul]
  exact (hm z hz).zsmul c

theorem Arithmetic.exists_denominator (h : S.Arithmetic) : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ (M * (S.q.coeff 0)⁻¹) ∧
    ∀ k, IsIntegral ℤ (M * S.q.coeff k) ∧ (∀ i j, IsIntegral ℤ (M * (S.A i j).coeff k)) ∧ ∀ n i j, IsIntegral ℤ (M ^ n * (higher S.q S.A n i j).coeff k) := by
  classical
  obtain ⟨t, ht, hS⟩ := h.exists_finset
  obtain ⟨M, h0, hM⟩ := Fund.exists_denominator (insert (S.q.coeff 0)⁻¹ t) ((Finset.forall_mem_insert _ _ _).2 ⟨(h 0).1.inv, ht⟩)
  rw [Finset.forall_mem_insert] at hM
  refine ⟨M, h0, hM.1, fun k => ⟨hM.2 _ (hS k).1, fun i j => hM.2 _ ((hS k).2 i j), fun n i j => ?_⟩⟩
  let g := algebraMap (integralClosure ℤ K) K
  have lift (p : K[X]) (hp : ∀ k, p.coeff k ∈ t) : ∃ r, Polynomial.map g r = M * p :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, hM.2 _ (hp k)⟩, by simp [g]⟩)
  obtain ⟨q, hq⟩ := lift S.q fun k => (hS k).1
  choose A hA using fun i j => lift (S.A i j) fun k => (hS k).2 i j
  have e := higher_map g q (.of A) n
  rw [hq, show (Matrix.of A).map (Polynomial.map g) = (M : K[X]) • S.A from Matrix.ext hA, higher_mul, ← Nat.cast_pow] at e
  have e := congrArg (fun H => (H i j).coeff k) e
  simp only [Matrix.smul_apply, smul_eq_mul, coeff_natCast_mul, map_apply, coeff_map] at e
  rw [← Nat.cast_pow, e]
  exact ((higher q (.of A) n i j).coeff k).2

end PCurvatureTheory.Sys
