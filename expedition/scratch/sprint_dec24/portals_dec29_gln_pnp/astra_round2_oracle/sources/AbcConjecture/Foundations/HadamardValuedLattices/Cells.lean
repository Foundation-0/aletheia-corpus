module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings
import AbcConjecture.Foundations.HadamardValuedLattices.ProductCones
import AbcConjecture.Foundations.HadamardValuedLattices.LevelFunctions.JointMeasure
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Probability.Moments

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure CellAlg (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [RkLat L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cell_univ : cell Set.univ = ⊤
  cell_inter : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cell_union : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  val_cell : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] CellAlg.fin
namespace CellAlg
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [RkLat L] (C : CellAlg Ω L)
open HCone Fil
theorem cell_empty : C.cell ∅ = ⊥ := RkLat.eq_bot_of_val (by rw [C.val_cell _ .empty]; simp)
theorem cell_mono {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine ValLat.le_of_rel (sub_nonpos.2 ?_)
  rw [← C.cell_inter E F hE hF, C.val_cell E hE, C.val_cell _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_subset {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_mono hE hF h.eventuallyLE
private theorem cell_congr {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cell_mono hE hF h.le).antisymm (C.cell_mono hF hE h.symm.le)
private theorem mass_eq : mass L = C.ν.real Set.univ := by rw [mass, ← C.cell_univ, C.val_cell _ .univ]
private theorem disjoint_cell {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cell_inter E F hE hF, h.inter_eq, C.cell_empty]
theorem isCompl_cell {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjoint_cell hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.cell_union _ _ hE hE.compl, Set.union_compl_self, C.cell_univ]⟩
theorem cell_iUnion {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have meas : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.cell_union _ _ (meas n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (ValLat.eq_of_le_of_val_le (iSup_le fun n => C.cell_subset (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.val_cell _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.val_cell _ (meas n)).ge.trans (ValLat.val_mono (finite n))
theorem cell_iInter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have meas : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.cell_inter _ _ (meas n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine ValLat.eq_of_le_of_val_le (le_iInf fun n => C.cell_subset (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.val_cell _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (meas n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (ValLat.val_mono (finite n)).trans (C.val_cell _ (meas n)).le
private theorem isFil_of_memLp {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsFil fun a => C.cell {ω | a ≤ g ω} := by
  refine LevelFunctions.isFil_of_law (fun a b hab => C.cell_subset (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.val_cell _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.mass_eq
theorem isFil_lev (f : Lp ℝ 2 C.ν) :
    IsFil fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.isFil_of_memLp (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def lev (f : Lp ℝ 2 C.ν) : Fil L := Fil.of (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.isFil_lev f)
theorem lev_step (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.lev f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_congr ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem level {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem exists_rep (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem aemeasurable_pair (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem law2_lev (f g : Lp ℝ 2 C.ν) : law2 (C.lev f) (C.lev g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, ef⟩ := C.exists_rep f
  obtain ⟨g', hg, eg⟩ := C.exists_rep g
  rw [Measure.map_congr (ef.prodMk eg)]
  refine jointLaw_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.lev_step f hf ef,
    C.lev_step g hg eg, ← C.cell_inter _ _ (level hf a) (level hg b), C.val_cell _ ((level hf a).inter (level hg b))]
  rfl
theorem law_lev (f : Lp ℝ 2 C.ν) : (C.lev f).law = C.ν.map f := by
  rw [law, law2_lev, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.aemeasurable_pair f f)]
  rfl
theorem isometry_lev : Isometry C.lev := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq, law2_lev, integral_map (C.aemeasurable_pair f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem lev_zero : C.lev 0 = 0 := by
  ext a
  rw [C.lev_step 0 measurable_zero (Lp.coeFn_zero ..), zero_step]
  split_ifs with h <;> simp [h, C.cell_univ, C.cell_empty]
private theorem lev_chart (f g : Lp ℝ 2 C.ν) : C.lev (f + g) = C.lev f ⊞₂ C.lev g ∧
    ip (C.lev f) (C.lev g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.lev ((a : ℝ) • f) = a • C.lev f :=
  chart_box (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_lev.dist_eq v w) C.lev_zero trivial trivial
theorem lev_add (f g : Lp ℝ 2 C.ν) : C.lev (f + g) = C.lev f ⊞₂ C.lev g := (C.lev_chart f g).1
theorem lev_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.lev ((c : ℝ) • f) = c • C.lev f := (C.lev_chart f f).2.2 c
theorem product_lev_eq_inner (f g : Lp ℝ 2 C.ν) : ip (C.lev f) (C.lev g) = inner ℝ f g := (C.lev_chart f g).2.1
theorem opp_lev (f : Lp ℝ 2 C.ν) : Opp (C.lev f) (C.lev (-f)) := by
  rw [Opp, ← lev_add, add_neg_cancel, lev_zero]
theorem keeps_lev (f g : Lp ℝ 2 C.ν) : Keeps (C.lev f) (C.lev (-f)) (C.lev g) :=
  ((C.opp_lev f).keeps_iff _).2 (by rw [product_lev_eq_inner, product_lev_eq_inner, inner_neg_right, add_neg_cancel])
def KeepsSub (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem keepsSub_cell {E : Set Ω} (hE : MeasurableSet E) : C.KeepsSub (C.cell E) := fun F hF => by
  rw [← C.cell_inter E F hE hF, ← C.cell_inter E _ hE hF.compl, ← C.cell_union _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem cut_iff (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  LevelFunctions.cut_iff (C.isCompl_cell hE).disjoint S
private theorem val_inf_split {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.cell_inter E F hE hF, C.cell_inter E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.cut_iff _ hF]
  exact LevelFunctions.cut_inf (C.isCompl_cell hF).disjoint h (C.keepsSub_cell hE F hF)
private theorem val_inf_union (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.cell_union E F hE hF]
  exact LevelFunctions.val_inf_add_le (C.disjoint_cell hE hF h) S
private theorem exists_measure_of_keepsSub {S : L} (h : C.KeepsSub S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (ValLat.val_mono inf_le_right).trans (C.val_cell E hE).le
  obtain ⟨μ, _, hμ⟩ := exists_measure_of_le C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => RkLat.val_nonneg _) le
    fun E F hE hF disj => by
      refine le_antisymm ?_ (C.val_inf_union S hE hF disj)
      have := C.val_inf_split (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left disj.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem product_ind_lev_eq_integral {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    ip (ind S) (C.lev f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.exists_rep f
  have law : (res ⊥ S (C.lev f)).law = μ.map g := law_unique _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, RkLat.val_icc, res_step, RkLat.val_bot, sub_zero, sup_bot_eq,
      C.lev_step f hg e, inf_comm]
    exact hμ _ (level hg a)
  have mean := mean_res ⊥ S (C.lev f)
  rw [ind_bot, coneInner_zero_left, sub_zero, Fil.mean, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem keepsSub_iff (S : L) : C.KeepsSub S ↔ ∀ f, Fil.KeepsSub (C.lev f) (C.lev (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.exists_measure_of_keepsSub h
    rw [Fil.KeepsSub, C.product_ind_lev_eq_integral le hμ, C.product_ind_lev_eq_integral le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have meas : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have ef : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.lev f).law {1 / 2} = 0 := by
      rw [law_lev, Measure.map_congr ef, Measure.map_apply meas (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.opp_lev f).keepsSub_iff S).1 (h f) _ atom
    rw [C.lev_step f meas ef, C.lev_step (-f) meas.neg ((Lp.coeFn_neg f).trans ef.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem keepsSub_box_lev {z : Fil L} (h : ∀ a, C.KeepsSub (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.KeepsSub ((z ⊞₂ C.lev f).step a) :=
  (C.keepsSub_iff _).2 fun k =>
    (C.opp_lev k).keeps_box (fun b => (C.keepsSub_iff _).1 (h b) k) (C.keeps_lev k f) a
section Joint
variable {z : Fil L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (rect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include rect hg eg
private theorem law_box_lev : (z ⊞₂ C.lev g).law = μ.map fun p => p.2 + g' p.1 := by
  have pair : law2 z (C.lev g) = μ.map fun p => (p.2, g' p.1) := jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.lev_step g hg eg, inf_comm,
      ← rect _ _ (level hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [law_box, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem measure_le_val_box (h : ∀ a, C.KeepsSub (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.lev g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.lev g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.exists_measure_of_keepsSub (C.keepsSub_box_lev h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have slices := LevelFunctions.measure_sum_le (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at slices
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) slices
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((rect F _ hF).le.trans ?_)
    refine le_trans (ValLat.val_mono (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := inf_le_box_step z (C.lev g) (b - δ - s) s
    rw [sub_add_cancel, C.lev_step g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_subset hF (level hg s) hs))).trans add
  have lim := ((LevelFunctions.tendsto_tail_left (ρ := (z ⊞₂ C.lev g).law) b).sub_const
    (val ((z ⊞₂ C.lev g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.lev g).step b))
  simp only [law_Ici, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, ValLat.val_inf_sub_le (C.cell E) ((z ⊞₂ C.lev g).anti (sub_le_self b pos.le))]
private theorem measure_eq_val_box (h : ∀ a, C.KeepsSub (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.lev g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.measure_le_val_box rect g hg eg h hE b
  have outside := C.measure_le_val_box rect g hg eg h hE.compl b
  have parts := (LevelFunctions.val_inf_add_le (C.isCompl_cell hE).disjoint ((z ⊞₂ C.lev g).step b)).trans
    (ValLat.val_mono inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← law_Ici, C.law_box_lev rect g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl outside))))
end Joint
theorem exists_joint {z : Fil L} (h : ∀ a, C.KeepsSub (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.law ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, law2 (C.lev f) (z ⊞₂ C.lev g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.exists_measure_of_keepsSub (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((ValLat.val_mono (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := LevelFunctions.exists_joint_measure le anti (ρ := z.law)
    (fun a => by rw [hm a _ .univ, C.cell_univ, inf_top_eq, law_Ici]) (by rw [law_univ, C.mass_eq])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have rect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (law_unique z fun a => ?_).symm, rect, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, rect _ _ .univ, C.cell_univ,
      top_inf_eq]
  obtain ⟨f', hf, ef⟩ := C.exists_rep f
  obtain ⟨g', hg, eg⟩ := C.exists_rep g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact ef.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine jointLaw_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.lev_step f hf ef]
  exact C.measure_eq_val_box rect g hg eg h (level hf a) b
theorem box_lev_lev {z : Fil L} (h : ∀ a, C.KeepsSub (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.lev f ⊞₂ C.lev g = z ⊞₂ C.lev (f + g) ∧ ∀ a, C.KeepsSub ((z ⊞₂ C.lev f).step a) :=
  ⟨by rw [(C.opp_lev g).box_assoc (fun a => (C.keepsSub_iff _).1 (h a) g) (C.keeps_lev g f), lev_add],
    C.keepsSub_box_lev h f⟩
def mapHom {L' : Type*} [RkLat L'] (φ : BoundedLatticeHom L L') (hv : ∀ a, val (φ a) = val a) : CellAlg Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cell_univ := by rw [C.cell_univ]; exact φ.map_top'
  cell_inter E F hE hF := by rw [C.cell_inter E F hE hF]; exact φ.map_inf' _ _
  cell_union E F hE hF := by rw [C.cell_union E F hE hF]; exact φ.map_sup' _ _
  val_cell E hE := by rw [hv, C.val_cell E hE]
def comap {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : CellAlg Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cell_univ := C.cell_univ
  cell_inter E F hE hF := C.cell_inter _ _ (hπ hE) (hπ hF)
  cell_union E F hE hF := C.cell_union _ _ (hπ hE) (hπ hF)
  val_cell E hE := by rw [C.val_cell _ (hπ hE), map_measureReal_apply hπ hE]
end CellAlg

end AbcFoundations
