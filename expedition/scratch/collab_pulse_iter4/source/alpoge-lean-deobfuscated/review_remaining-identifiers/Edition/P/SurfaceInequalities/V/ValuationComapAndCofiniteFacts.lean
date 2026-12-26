/- Reading edition
Gathers general lemmas on pulled-back valuation subrings, place valuations, cofinite
predicates on scaled points, restriction of automorphisms and a linear version of the
coordinate map.
-/

import P.SurfaceInequalities.E.ExtensionDataAndLocalConditions
import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.B.BudgetValuationArithmetic

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem valuation_le_iff_div_mem5 (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem comap_valuation_le_iff11 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [valuation_le_iff_div_mem5 _ hb, valuation_le_iff_div_mem5 _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem comap_valuation_eq_iff3 (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, comap_valuation_le_iff11]

theorem exists_sup_witness_comap (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (comap_valuation_le_iff11 V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem mem_span_iff_val_le_sup (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ unitSubmodule s V ↔ V.valuation a ≤ s.sup V.valuation := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup hx
    | zero => simp
    | add x y _ _ hx hy => exact (V.valuation.map_add x y).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) * x := rfl
      rw [this, map_mul]
      exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : a = 0 := by simpa [bot_eq_zero] using h
      simp [this]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup hs V.valuation
    obtain ⟨c, rfl⟩ := (V.valuation_le_iff _ _).1 (e ▸ h)
    exact Submodule.smul_mem _ c (Submodule.subset_span hi)

theorem smul_mem_of_mem_integer {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem eq_top_or_place_of_const_mem {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : Place5 Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem place_valuation_le_iff_order [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (y : Place5 Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.OrderAtLeast3 (y.order3 b) a := by
  rw [valuation_le_iff_div_mem5 _ hb, hC.hMemIff]
  by_cases ha : a = 0
  · simp [ha, Place5.OrderAtLeast3]
  · rw [y.upperTail_iff_of_ne_zero ha, y.upperTail_iff_of_ne_zero (div_ne_zero ha hb), y.order_div9 hC.existence3 ha hb, sub_nonneg]

theorem over_of_gradeExposed {b : NormalizedPlace L t} {V : ValuationSubring F} (h : IsUnitBounded b.1 V) : Over L Ω V :=
  fun c => h _ (b.valuation_algebra_map_le_one12 c)

theorem cofinite_mono {p q : NormalizedPlace L t → Prop} (h : AlmostEverywhereOnPlaces p) (hpq : ∀ b, p b → q b) : AlmostEverywhereOnPlaces q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem cofinite_reduction_finset_forall (hMean3 : MeanValueAxioms L t) {ι : Type} (s : Finset ι) {p : ι → NormalizedPlace L t → Prop}
    (h : ∀ i ∈ s, AlmostEverywhereOnPlaces (p i)) : AlmostEverywhereOnPlaces fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact cofinite_mono (hMean3.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem cofinite_units_of_finset (hMean3 : MeanValueAxioms L t) (s : Finset Ω) :
    AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  cofinite_reduction_finset_forall hMean3 s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem exists_of_cofinite (k : GaloisBasis) (h : FunctionFieldBase L t) {p : NormalizedPlace L t → Prop} (hp : AlmostEverywhereOnPlaces p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.hMoment3 h).finite FiniteIntermediateField.baseField9 p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.hMoment3 h).slot_optional_label_card_le FiniteIntermediateField.baseField9
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.saturated_of_lift_base.liftExt L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def restrictAut {N N' : FiniteIntermediateField L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem restrictAut_apply {N N' : FiniteIntermediateField L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : restrictAut h γ a = γ a := rfl

theorem exists_galois_overfield_containing_finsets (hMean3 : MeanValueAxioms L t) {ι : Type} (s : Finset ι) (N : ι → FiniteIntermediateField L t) (N₀ : FiniteIntermediateField L t)
    (A : Finset Ω) : ∃ N' : FiniteIntermediateField L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : FiniteIntermediateField L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨N₀, le_rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨N₁, h0, h1⟩ := ih
      have := N₁.2
      have := (N i).2
      refine ⟨⟨N₁.1 ⊔ (N i).1, inferInstance⟩, h0.trans le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_sup_right
      · exact (h1 j hj).trans le_sup_left
  obtain ⟨N₁, h0, h1⟩ := this
  obtain ⟨N', h2, h3, h4⟩ := hMean3.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def rhoLinear2 {ρ : ℕ} (κ : Fin ρ → Ω) : SubFamily F ρ →ₗ[F] F × F where
  toFun := contractPair κ
  map_add' g g' := by simp [contractPair, Finset.sum_add_distrib]
  map_smul' c g := by simp [contractPair, Finset.mul_sum]

theorem rhoLinear_apply {ρ : ℕ} (κ : Fin ρ → Ω) (g : SubFamily F ρ) : rhoLinear2 κ g = contractPair κ g := rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
