/- Reading edition
Builds a functional calculus sending countably valued measurable functions to
endomorphisms through a measure lattice, proving multiplicativity, linearity, range and
stabilisation properties, then specialises to graded pairs with floor-scaled torus
actions.
-/

module

public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.Auxiliary.C.CompatibleOppositePairsL2Model
import P.CoordinateModels.M.MeasureLatticeCellsAndEndoRanges
import P.Auxiliary.F.FiltrationIntegrabilityAndSummability
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure CountablyValued {β : Type} (f : X → β) : Prop where
  measurable_coe_real : ∀ k, MeasurableSet (f ⁻¹' {k})
  left_independent_input_proof : (Set.range f).Countable
namespace CountablyValued
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurable_set_preimage (hf : CountablyValued f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact EndoAlgebra.measurableSet_preimage_of_fibers hf.measurable_coe_real hf.left_independent_input_proof T
theorem const (k : β) : CountablyValued fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : CountablyValued f) {h : Y → X} (hh : Measurable h) : CountablyValued (f ∘ h) := by
  exact ⟨fun k => hh (hf.measurable_coe_real k), hf.left_independent_input_proof.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : CountablyValued f) (φ : β → γ) : CountablyValued fun x => φ (f x) := by
  exact ⟨fun k => hf.measurable_set_preimage (φ ⁻¹' {k}), (hf.left_independent_input_proof.image φ).mono (Set.range_comp φ f).le⟩
private theorem pair2 (hf : CountablyValued f) (hg : CountablyValued g) : CountablyValued fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.left_independent_input_proof.prod hg.left_independent_input_proof).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.measurable_coe_real _).inter (hg.measurable_coe_real _)
private theorem of_eq2 {g : X → β} (hf : CountablyValued f) (h : f = g) : CountablyValued g := h ▸ hf
theorem map₂ (hf : CountablyValued f) (hg : CountablyValued g) (φ : β → γ → δ) : CountablyValued fun x => φ (f x) (g x) := by
  exact (hf.pair2 hg).map fun p => φ p.1 p.2
theorem of_measurable_int {h : X → ℤ} (hh : Measurable h) : CountablyValued h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicator3 {E : Set X} (hE : MeasurableSet E) : CountablyValued (E.indicator (1 : X → K)) := by
  exact ((of_measurable_int (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).of_eq2
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end CountablyValued

section Cell
variable (C : MeasureLattice X (M.Sub Unit))
private theorem exists_multiplier_tendsto_fiber_sums {e : Set X → Compatibility M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → endoRange (e E) = C.cell E) {f : X → K} (hf : CountablyValued f) :
    ∃ u : Compatibility M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => FiniteRankModel.growthRate (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := FiniteRankModel.exists_rank_sum_of_summable (fun k => k • e (f ⁻¹' {k}))
    ((EndoAlgebra.summable_measureReal_fibers C.ν hf.measurable_coe_real).of_nonneg_of_le (fun _ => FiniteRankModel.growth_rate_nonneg2 _) fun k =>
      (FiniteRankModel.dim_mono (SubmoduleModel.Sub.endoMap_smul_le k _ ⊤)).trans_eq
        ((congrArg FiniteRankModel.size2 (image _ (hf.measurable_coe_real k))).trans (C.valCell _ (hf.measurable_coe_real k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (eq_zero_of_rank_bound_tendsto_zero hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurable_coe_real k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurable_coe_real j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), endoRange_eq_bot_iff.1 ((image ∅ .empty).trans
          C.cell_empty),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (FiniteRankModel.rank_mul_le_both _ _).1.trans (le_of_eq (by rw [← neg_sub, FiniteRankModel.rank_neg]))
theorem exists_functional_calculus : ∃ F : (X → K) → Compatibility M, F 1 = 1 ∧
    (∀ f g, CountablyValued f → CountablyValued g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, CountablyValued f → F (a • f) = a • F f) ∧
    (∀ f, CountablyValued f → endoRange (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ CountablyValued f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FiniteRankModel.exists_cell_projections C
  let F : (X → K) → Compatibility M := fun f => if hf : CountablyValued f then (exists_multiplier_tendsto_fiber_sums C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : CountablyValued q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (exists_multiplier_tendsto_fiber_sums C inter image (hq.map φ)).choose_spec.1 _ _ (hq.measurable_coe_real b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, CountablyValued q → ⨆ k, endoRange (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurable_coe_real k)).trans (EndoAlgebra.iSup_cell_fibers_eq_top C hq.measurable_coe_real hq.left_independent_input_proof)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (CountablyValued.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨EndoAlgebra.ext_mul_of_iSup_endoRange_eq_top (top (hf.pair2 hg)) fun k => ?_,
        EndoAlgebra.ext_mul_of_iSup_endoRange_eq_top (top (hf.pair2 hg)) fun k => ?_⟩,
    fun a f hf => EndoAlgebra.ext_mul_of_iSup_endoRange_eq_top (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.pair2 hg) fun p => p.1 * p.2, mul_assoc, sp (hf.pair2 hg) Prod.snd, mul_smul_comm,
      sp (hf.pair2 hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.pair2 hg) fun p => p.1 + p.2, add_mul, sp (hf.pair2 hg) Prod.fst, sp (hf.pair2 hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.measurable_coe_real 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.measurable_coe_real k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact endoRange_eq_bot_iff.1 ((image _ .empty).trans C.cell_empty)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := EndoAlgebra.ext_mul_of_iSup_endoRange_eq_top (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := EndoAlgebra.ext_mul_of_iSup_endoRange_eq_top (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (endoRange_mul_le_left _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      endoRange_mul_le_left _ _))
def funCalc (f : X → K) : Compatibility M := (exists_functional_calculus C).choose f
variable {C} {f g : X → K}
theorem funCalc_one : funCalc C 1 = 1 := by
  exact (exists_functional_calculus C).choose_spec.1
theorem funCalc_mul (hf : CountablyValued f) (hg : CountablyValued g) : funCalc C (f * g) = funCalc C f * funCalc C g := by
  exact ((exists_functional_calculus C).choose_spec.2.1 f g hf hg).1
theorem funCalc_add (hf : CountablyValued f) (hg : CountablyValued g) : funCalc C (f + g) = funCalc C f + funCalc C g := by
  exact ((exists_functional_calculus C).choose_spec.2.1 f g hf hg).2
theorem funCalc_smul (a : K) (hf : CountablyValued f) : funCalc C (a • f) = a • funCalc C f := by
  exact (exists_functional_calculus C).choose_spec.2.2.1 a f hf
theorem endoRange_funCalc (hf : CountablyValued f) : endoRange (funCalc C f) = C.cell {x | f x ≠ 0} := by
  exact (exists_functional_calculus C).choose_spec.2.2.2.1 f hf
private theorem funCalc_of_not_countablyValued (hf : ¬ CountablyValued f) : funCalc C f = 0 := by
  exact (exists_functional_calculus C).choose_spec.2.2.2.2 f hf
private theorem eq_of_idempotent_of_range_eq {p q : Compatibility M} (hq : q * q = q) (h₁ : endoRange p = endoRange q) (h₂ : endoRange (1 - p) = endoRange (1
    - q)) :
    p = q := by
  have a := (endoRange_le_iff_mul_eq hq).1 h₁.le
  have b := (endoRange_le_iff_mul_eq (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem growthRate_funCalc_sub (hf : CountablyValued f) (hg : CountablyValued g) : FiniteRankModel.growthRate (funCalc C f - funCalc C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : CountablyValued (f - g) := (hf.map₂ hg (· - ·)).of_eq2 rfl
  rw [show funCalc C f - funCalc C g = funCalc C (f - g) by rw [sub_eq_iff_eq_add, ← funCalc_add hfg hg,
                                                             sub_add_cancel], ← dim_endoRange,
    endoRange_funCalc hfg, ← FiniteRankModel.val_eq_dim, C.valCell {x | (f - g) x ≠ 0} (hfg.measurable_set_preimage {0}ᶜ)]
  simp [sub_eq_zero]
section MeasurableSets
variable {E E' : Set X}
private theorem funCalc_indicator_mul (hE : MeasurableSet E) (hRenamed : MeasurableSet E') :
    funCalc C (E.indicator (1 : X → K)) * funCalc C (E'.indicator 1) = funCalc C ((E ∩ E').indicator 1) := by
  rw [← funCalc_mul (.indicator3 hE) (.indicator3 hRenamed), Set.inter_indicator_one]
private theorem funCalc_indicator_idem (hE : MeasurableSet E) :
    funCalc C (E.indicator (1 : X → K)) * funCalc C (E.indicator 1) = funCalc C (E.indicator 1) := by
  rw [funCalc_indicator_mul hE hE, Set.inter_self]
private theorem one_sub_funCalc_indicator (hE : MeasurableSet E) :
    1 - funCalc C (E.indicator (1 : X → K)) = funCalc C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← funCalc_add (.indicator3 hE.compl) (.indicator3 hE),
      Set.indicator_compl_add_self, funCalc_one]
private theorem endoRange_funCalc_indicator (hE : MeasurableSet E) : endoRange (funCalc C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [endoRange_funCalc (.indicator3 hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem funCalc_mul_indicator_of_const (hf : CountablyValued f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    funCalc C f * funCalc C (E.indicator 1) = k • funCalc C (E.indicator 1) := by
  rw [← funCalc_mul hf (.indicator3 hE), ← funCalc_smul _ (.indicator3 hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem ext_of_mul_fibers {β : Type} {q : X → β} (hq : CountablyValued q) {u v : Compatibility M}
    (h : ∀ k, u * funCalc C ((q ⁻¹' {k}).indicator 1) = v * funCalc C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact EndoAlgebra.ext_mul_of_iSup_endoRange_eq_top ((iSup_congr fun k => endoRange_funCalc_indicator (hq.measurable_coe_real k)).trans
    (EndoAlgebra.iSup_cell_fibers_eq_top C hq.measurable_coe_real hq.left_independent_input_proof)) h
end MeasurableSets

private theorem map_le_of_fibers (hf : CountablyValued f) {S T : M.Sub Unit}
    (h : ∀ k, S.mapEnd (funCalc C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.mapEnd (funCalc C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := exists_multiplier_tendsto_fiber_sums C (fun E F hE hF => (funCalc_indicator_mul hE hF).symm) (fun _ h => endoRange_funCalc_indicator
      h) hf
  obtain rfl : u = funCalc C f := ext_of_mul_fibers hf fun k => by
    rw [hu k _ (hf.measurable_coe_real k) fun _ => id, funCalc_mul_indicator_of_const hf (hf.measurable_coe_real k) fun _ => id]
  exact EndoAlgebra.endoMap_le_of_rank_tendsto (lim.congr fun s => by rw [← FiniteRankModel.rank_neg, neg_sub]) fun s =>
    SubmoduleModel.Sub.endoMap_sum_le fun k _ => (SubmoduleModel.Sub.endoMap_smul_le k _ S).trans (h k)
private theorem cellSplit_iff_stab_indicator {S : M.Sub Unit} :
    C.IsCellSplit S ↔ ∀ E, MeasurableSet E → Stab (funCalc C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, eval_pairing_cancels⟩ := FiniteRankModel.exists_cell_projections C
  rw [eval_pairing_cancels S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => SubmoduleModel.Sub.mapEnd φ S ≤ S) (eq_of_idempotent_of_range_eq
      (funCalc_indicator_idem hE) ?_ ?_))
  · rw [endoRange_funCalc_indicator hE]
    exact image E hE
  · rw [one_sub_funCalc_indicator hE, endoRange_funCalc_indicator hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem stab_funCalc {S : M.Sub Unit} (hS : C.IsCellSplit S) (f : X → K) : Stab (funCalc C f) S := by
  by_cases hf : CountablyValued f
  · exact map_le_of_fibers hf fun k => cellSplit_iff_stab_indicator.1 hS _ (hf.measurable_coe_real k)
  · exact funCalc_of_not_countablyValued hf ▸ Stab.topPath S
theorem cellSplit_of_stab {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (funCalc C (E.indicator 1))
    S) : C.IsCellSplit S := by
  exact cellSplit_iff_stab_indicator.2 h
private theorem commute_funCalc {φ : Compatibility M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (funCalc C f) φ := by
  by_cases hf : CountablyValued f
  · refine ext_of_mul_fibers (C := C) hf fun k => ?_
    have hk := hf.measurable_coe_real k
    have c : Commute (funCalc C ((f ⁻¹' {k}).indicator 1)) φ := EndoAlgebra.commute_of_stab_compl_ranges
        (funCalc_indicator_idem hk)
      (by rw [endoRange_funCalc_indicator hk]; exact h _ hk) (by rw [one_sub_funCalc_indicator hk, endoRange_funCalc_indicator hk.compl]; exact h _
                                                                  hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, funCalc_mul_indicator_of_const hf hk fun _ => id, mul_assoc φ,
      funCalc_mul_indicator_of_const hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact funCalc_of_not_countablyValued hf ▸ Commute.zero_left φ
private theorem algHom_funCalc (ψ : Compatibility M →ₐ[K] Compatibility M') {C' : MeasureLattice Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → endoRange (ψ (funCalc C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        CountablyValued f) :
    ψ (funCalc C f) = funCalc C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (funCalc C (E.indicator 1)) = funCalc C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    eq_of_idempotent_of_range_eq (funCalc_indicator_idem (hh hE)) (by rw [cell E hE, endoRange_funCalc_indicator (hh hE)]) (by
      rw [one_sub_funCalc_indicator (hh hE), endoRange_funCalc_indicator (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          one_sub_funCalc_indicator hE,
        map_sub, map_one])
  refine ext_of_mul_fibers (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.measurable_coe_real k)]
  rw [← map_mul,
    funCalc_mul_indicator_of_const hf (hf.measurable_coe_real k) fun _ => id, map_smul, ind _ (hf.measurable_coe_real k),
    funCalc_mul_indicator_of_const (hf.comp hh) (hh (hf.measurable_coe_real k)) fun _ => id]
theorem isEigen_funCalc_of_generated {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurable_coe_real : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, IsEigen (funCalc C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : IsEigen (funCalc C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le measurable_coe_real
  refine fun a => map_le_of_fibers ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine EndoAlgebra.endoMap_le_of_rank_tendsto (squeeze_zero
    (fun _ => FiniteRankModel.growth_rate_nonneg2 _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [growthRate_funCalc_sub (.indicator3 (hle _ (hf' k))) (.indicator3 (measurable_coe_real _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
end Cell

@[ext] structure GradingRep (M : FiniteRankModel.{0} K) where
  up : M.F
  down2 : M.F
  of_equiv2 : Filtration2.IsOpposite up down2

namespace GradingRep
variable (n m : GradingRep M)
def neg2 : GradingRep M := ⟨n.down2, n.up, n.of_equiv2.symm⟩
abbrev IsCellSplit (S : M.Sub Unit) : Prop := Filtration2.IsCellSplit n.up n.down2 S
abbrev CancelsOnSteps (x : M.F) : Prop := Filtration2.CancelsOnSteps n.up n.down2 x
theorem exists_cellDecomposition : ∃ C : MeasureLattice ℝ (M.Sub Unit), C.ν = n.up.extendedGroupLaw ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.down2.step a) ∧
    ∀ S, C.IsCellSplit S ↔ n.IsCellSplit S := by
  have comm : Filtration2.CompatibleOppositePairs (fun _ : Unit => n.up) fun _ => n.down2 :=
    ⟨fun _ => n.of_equiv2, fun _ _ => ⟨n.of_equiv2.compatible_left, n.of_equiv2.compatible_right⟩⟩
  obtain ⟨C₀, cell, eval_pairing_cancels⟩ := comm.exists_cellDecomposition
  let C := C₀.comap2 (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.extendedGroupLaw :=
    (Filtration2.extendedGroupLaw_eq_of_tail n.up fun a => by rw [← (cell () a).1]; exact (C.valCell _
                                                               measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact Filtration2.memLp_two_id2 n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => eval_pairing_cancels S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.isCellSplit_iff S).1 h (mem.toLp _)
  rwa [Filtration2.ext (funext fun a => (C.step_level_relation _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    Filtration2.ext (funext fun a => (C.step_level_relation _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def gradedFamily : MeasureLattice ℝ (M.Sub Unit) := n.exists_cellDecomposition.choose
private theorem gradedFamily_Ici (a : ℝ) : n.gradedFamily.cell (Set.Ici a) = n.up.step a := by
  exact (n.exists_cellDecomposition.choose_spec.2.1 a).1
private theorem gradedFamily_Iic_neg (a : ℝ) : n.gradedFamily.cell (Set.Iic (-a)) = n.down2.step a := by
  exact (n.exists_cellDecomposition.choose_spec.2.1 a).2
private theorem gradedFamily_Iic (a : ℝ) : n.gradedFamily.cell (Set.Iic a) = n.down2.step (-a) := by
  simpa using n.gradedFamily_Iic_neg (-a)
private theorem gradedFamily_cellSplit_iff {S : M.Sub Unit} : n.gradedFamily.IsCellSplit S ↔ n.IsCellSplit S := by
  exact n.exists_cellDecomposition.choose_spec.2.2 S
private theorem gradedFamily_cell_eq {C : MeasureLattice ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (down2 : ∀ a, C.cell (Set.Iic a) = n.down2.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
             n.gradedFamily.cell E = C.cell E := by
  exact EndoAlgebra.cell_eq_of_eq_closed_rays (fun a => (n.gradedFamily_Ici a).trans (up a).symm)
    (fun a => (n.gradedFamily_Iic a).trans (down2 a).symm) hE
def subst_computed_inputs (f : ℝ → K) : Compatibility M := funCalc n.gradedFamily f
def commutesWithCalc (φ : Compatibility M) : Prop := ∀ f, Commute (n.subst_computed_inputs f) φ
def map {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M) : GradingRep M' :=
  ⟨mapFilt h n.up, mapFilt h n.down2, FiniteRankModel.isoTransfer_equiv _ _ n.of_equiv2⟩
theorem map_calc {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (f : ℝ → K) :
    liftEndo Φ (n.subst_computed_inputs f) = (n.map h).subst_computed_inputs f := by
  by_cases hf : CountablyValued f
  · refine algHom_funCalc (liftEndo Φ) measurable_id (fun E hE => ?_) hf
    rw [endoRange, ← Φ.app_top, ← app_endoMap, ← endoRange, endoRange_funCalc_indicator hE]
    exact ((n.map h).gradedFamily_cell_eq (C := n.gradedFamily.mapLattice (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.gradedFamily_Ici a))
      (fun a => congrArg _ (n.gradedFamily_Iic a)) hE).symm
  · simp only [subst_computed_inputs, funCalc_of_not_countablyValued hf, map_zero]
theorem neg_calc (f : ℝ → K) : n.neg2.subst_computed_inputs f = n.subst_computed_inputs fun a => f (-a) := by
  by_cases hf : CountablyValued f
  · exact algHom_funCalc (AlgHom.id K (Compatibility M)) measurable_neg (fun E hE => (endoRange_funCalc_indicator hE).trans <|
      n.neg2.gradedFamily_cell_eq (C := n.gradedFamily.comap2 _ measurable_neg)
      (fun a => (congrArg n.gradedFamily.cell (Set.neg_Ici a)).trans (n.gradedFamily_Iic_neg a))
      (fun a => (congrArg n.gradedFamily.cell (Set.neg_Iic a)).trans (n.gradedFamily_Ici _)) hE) hf
  · rw [subst_computed_inputs, subst_computed_inputs, funCalc_of_not_countablyValued hf, funCalc_of_not_countablyValued fun h => hf (by simpa [Function.comp_def] using h.comp
                                                                                                                                         measurable_neg)]
theorem endoRange_calc_Ici (a : ℝ) : endoRange (n.subst_computed_inputs ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (endoRange_funCalc_indicator measurableSet_Ici).trans (n.gradedFamily_Ici a)
theorem endoRange_calc_Iic (a : ℝ) : endoRange (n.subst_computed_inputs ((Set.Iic (-a)).indicator 1)) = n.down2.step a := by
  exact (endoRange_funCalc_indicator measurableSet_Iic).trans (n.gradedFamily_Iic_neg a)
variable {n m}
theorem stab_diagonal {S : M.Sub Unit} (h : n.IsCellSplit S) (f : ℝ → K) : Stab (n.subst_computed_inputs f) S := by
  exact stab_funCalc (n.gradedFamily_cellSplit_iff.2 h) f
theorem commutesWithCalc_iff {φ : Compatibility M} : n.commutesWithCalc φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.down2.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.endoRange_calc_Ici a ▸ EndoAlgebra.stab_endoRange_of_commute (h _),
    fun a => n.endoRange_calc_Iic a ▸ EndoAlgebra.stab_endoRange_of_commute (h _)⟩, fun h f =>
    commute_funCalc (fun E hE => EndoAlgebra.stab_cell_of_stab_closed_rays n.gradedFamily (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.gradedFamily_Ici a ▸ h.1 a
  · exact n.gradedFamily_Iic a ▸ h.2 _
theorem commutesWithCalc_of_cancels (h : n.CancelsOnSteps m.up) (h' : n.CancelsOnSteps m.down2) (f : ℝ → K) : n.commutesWithCalc (m.subst_computed_inputs f) := by
  have k := m.of_equiv2.compatible_pairs_swap n.of_equiv2 h h'
  exact commutesWithCalc_iff.2 ⟨fun a => stab_diagonal (n := m) (k.1 a) f, fun a => stab_diagonal (n := m) (k.2 a) f⟩
theorem commutesWithCalc.mul {φ ψ : Compatibility M} (h : n.commutesWithCalc φ) (h' : n.commutesWithCalc ψ) : n.commutesWithCalc (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem commutesWithCalc.inv2 {u : (Compatibility M)ˣ} (h : n.commutesWithCalc u.1) : n.commutesWithCalc u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem commutesWithCalc.is_cell_split_map {φ : Compatibility M} (h : n.commutesWithCalc φ) {S : M.Sub Unit} (hS : n.IsCellSplit S) : n.IsCellSplit
    (S.mapEnd φ) := by
  refine n.gradedFamily_cellSplit_iff.1 (cellSplit_of_stab fun E hE => ?_)
  rw [Stab, ← SubmoduleModel.Sub.mapEnd_mul]
  erw [(h (E.indicator 1)).eq]
  rw [SubmoduleModel.Sub.mapEnd_mul]
  exact SubmoduleModel.Sub.map_end_mono φ (cellSplit_iff_stab_indicator.1 (n.gradedFamily_cellSplit_iff.2 hS) E hE)
theorem commutesWithCalc.eval_pairing_cancels {u : (Compatibility M)ˣ} (h : n.commutesWithCalc u.1) {x : M.F} (hx : n.CancelsOnSteps x) : n.CancelsOnSteps (unitAction2 u •
    x) := by
  exact fun a => h.is_cell_split_map (hx a)
theorem _root_.AuxiliaryTheory.CoordinateModels.smul_eq_self_of_stab {u : (Compatibility M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    unitAction2 u • x = x := by
  exact Filtration2.ext (funext fun a => by rw [unitAction_step2, ← unitAction_step, unitAction_eq_of_stab h])
variable (n)
def _root_.AuxiliaryTheory.CoordinateModels.scaledFloor (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem scaledFloor_countablyValued (p D : ℕ) : CountablyValued (scaledFloor p D) := by
  exact .of_measurable_int (measurable_id.mul_const _).floor
theorem calc_zpow_mul (p D : ℕ) (s t : Kˣ) : (n.subst_computed_inputs fun a => ((s * t : Kˣ) : K) ^ scaledFloor p D a) =
    (n.subst_computed_inputs fun a => (s : K) ^ scaledFloor p D a) * n.subst_computed_inputs fun a => (t : K) ^ scaledFloor p D a := by
  have hs : ∀ u : Kˣ, CountablyValued fun a => (u : K) ^ scaledFloor p D a := fun u => ((scaledFloor_countablyValued p D).map fun i =>
      (u : K) ^ i).of_eq2 rfl
  simp only [subst_computed_inputs, Units.val_mul, mul_zpow]
  exact funCalc_mul (hs s) (hs t)
theorem calc_zpow_one (p D : ℕ) : (n.subst_computed_inputs fun a => ((1 : Kˣ) : K) ^ scaledFloor p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact funCalc_one
def tor (p D : ℕ) : Kˣ →* (Compatibility M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.subst_computed_inputs fun a => (t : K) ^ scaledFloor p D a
    map_one' := n.calc_zpow_one p D
    map_mul' := n.calc_zpow_mul p D }
theorem tor_val (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.subst_computed_inputs fun a => (t : K) ^ scaledFloor p D a := rfl
def prob (p D : ℕ) (i : ℤ) : Compatibility M := n.subst_computed_inputs ({a | scaledFloor p D a = i}.indicator 1)
private theorem scaledFloor_preimage_Ici {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    scaledFloor p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, scaledFloor, Int.le_floor, div_le_iff₀ pos]
private theorem projection_range_eq_cell (p D : ℕ) (i : ℤ) : endoRange (n.prob p D i) = n.gradedFamily.cell (scaledFloor p D ⁻¹' {i}) := by
  exact endoRange_funCalc_indicator ((scaledFloor_countablyValued p D).measurable_coe_real i)
private theorem summable_sq_dim {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteRankModel.size2 (endoRange (n.prob p D i)) := by
  have hs := scaledFloor_countablyValued p D
  refine (Filtration2.summable_sq_val_diff n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← FiniteRankModel.val_eq_dim, projection_range_eq_cell, show scaledFloor p D ⁻¹' {i} = scaledFloor p D ⁻¹' Set.Ici i \ scaledFloor p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.gradedFamily.valCell _ ((hs.measurable_set_preimage _).diff (hs.measurable_set_preimage _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.measurable_set_preimage _),
    ← n.gradedFamily.valCell _ (hs.measurable_set_preimage _), ← n.gradedFamily.valCell _ (hs.measurable_set_preimage _), scaledFloor_preimage_Ici hp,
    scaledFloor_preimage_Ici hp, n.gradedFamily_Ici, n.gradedFamily_Ici, div_eq_mul_inv, div_eq_mul_inv]
theorem exists_grading_of_opposite {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : IntegerGrading M, (∀ i, G.π i = n.prob p D i) ∧
    (∀ φ : ℤ → K, G.subst_computed_inputs φ = n.subst_computed_inputs fun a => φ (scaledFloor p D a)) ∧ (∀ i : ℤ, G.upperTail i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.lowerTail i = ⨆ b > -(i / (p : ℝ) ^ D), n.down2.step b := by
  have hs := scaledFloor_countablyValued p D
  have sup : ∀ T, ⨆ l ∈ T, endoRange (n.prob p D l) = n.gradedFamily.cell (scaledFloor p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.projection_range_eq_cell p D l).trans
      (EndoAlgebra.cell_preimage_eq_iSup_fibers n.gradedFamily hs.measurable_coe_real hs.left_independent_input_proof T).symm
  let G : IntegerGrading M := ⟨n.prob p D, fun i => funCalc_indicator_idem (hs.measurable_coe_real i), fun i j hij =>
    by erw [← endoRange_eq_bot_iff, funCalc_indicator_mul (hs.measurable_coe_real i) (hs.measurable_coe_real j), endoRange_funCalc_indicator ((hs.measurable_coe_real i).inter (hs.measurable_coe_real j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.gradedFamily.cell_empty],
    (iSup_congr fun i => n.projection_range_eq_cell p D i).trans (EndoAlgebra.iSup_cell_fibers_eq_top n.gradedFamily hs.measurable_coe_real hs.left_independent_input_proof),
    n.summable_sq_dim hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.ext_mul_proj fun i => (G.diagonal_mul_proj φ i).trans
    (funCalc_mul_indicator_of_const (hs.map φ) (hs.measurable_coe_real i) fun a ha => congrArg φ (show scaledFloor p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [scaledFloor_preimage_Ici hp, n.gradedFamily_Ici]
  · rw [← Set.compl_Ici, Set.preimage_compl, scaledFloor_preimage_Ici hp, Set.compl_Ici]
    exact (EndoAlgebra.cell_Iio_eq_iSup_Iic_neg n.gradedFamily _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.gradedFamily_Iic_neg b)
theorem map_tor {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (liftEndo Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.map_calc h _)
end GradingRep

structure IsL2Measurable (C : MeasureLattice X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurable_coe_real : Measurable h
  mem : MemLp h 2 C.ν
def ofL2Function {C : MeasureLattice X (M.Sub Unit)} {h : X → ℝ} (hh : IsL2Measurable C h) : GradingRep M :=
  ⟨C.level2 (hh.mem.toLp h), C.level2 (-hh.mem.toLp h), C.filtration_neg_pair _⟩
section
variable {C : MeasureLattice X (M.Sub Unit)} {h : X → ℝ} (hh : IsL2Measurable C h)
private theorem ofL2_up_step (a : ℝ) : (ofL2Function hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.step_level_relation _ hh.measurable_coe_real hh.mem.coeFn_toLp a
private theorem ofL2_down_step (a : ℝ) : (ofL2Function hh).down2.step a = C.cell {x | a ≤ -h x} := by
  exact C.step_level_relation _ hh.measurable_coe_real.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem ofL2_calc {f : ℝ → K} (hf : CountablyValued f) : (ofL2Function hh).subst_computed_inputs f = funCalc C (f ∘ h) := by
  refine algHom_funCalc (AlgHom.id K (Compatibility M)) hh.measurable_coe_real (fun E hE => (endoRange_funCalc_indicator hE).trans <| (ofL2Function hh).gradedFamily_cell_eq
    (C := C.comap2 h hh.measurable_coe_real) (fun a => (ofL2_up_step hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (ofL2_down_step hh (-a)).symm
theorem ofL2_eq {n : GradingRep M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.down2.step a) : ofL2Function hh = n := by
  exact GradingRep.ext (Filtration2.ext (funext fun a => (ofL2_up_step hh a).trans (h₁ a)))
    (Filtration2.ext (funext fun a => (ofL2_down_step hh a).trans (h₂ a)))
end

end AuxiliaryTheory.CoordinateModels
