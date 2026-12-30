module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FunctionalCalculus

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AbcFoundations.WittJets.InitialForms
variable {K : Type} [Field K] {X : Type} [mX : MeasurableSpace X]

structure Closed (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, IsSimp f → IsSimp g → P f → P g → P (f + g)
  mul : ∀ f g, IsSimp f → IsSimp g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, IsSimp f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), IsSimp f → (∀ n, IsSimp (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace Closed
variable {P : (X → K) → Prop} (h : Closed P) {E F : Set X}
include h

theorem zero : P 0 := by simpa using h.smul 0 1 (IsSimp.const 1) h.one

theorem compl (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := IsSimp.indicator (K := K) hE
  have := h.add _ _ (IsSimp.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem inter (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (pF : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicator hE) (.indicator hF) pE pF

theorem union (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (pF : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.compl (hE.compl.inter hF.compl) (h.inter hE.compl hF.compl (h.compl hE pE) (h.compl hF pF))

theorem iUnion {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have meas : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.indicator (.iUnion hE)) (fun n => .indicator (meas n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.union (meas n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem indicator {𝒢 : Set (Set X)} (gen : mX = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have meas : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.zero
  | compl E hE ih => exact h.compl (meas hE) ih
  | iUnion E hE ih => exact h.iUnion (fun n => meas (hE n)) ih

theorem finite (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : IsSimp f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.zero
  | insert c s hc ih =>
    have simp := IsSimp.indicator (K := K) (hf.meas c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.meas c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : mX = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : IsSimp f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.cnt.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.finite (fun _ => h.indicator gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end Closed

theorem Closed.all_real {P : (ℝ → K) → Prop} (h : Closed P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : IsSimp f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.inter measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.compl measurableSet_Ici (basic b hb))

theorem tendsto_rank_cfn_sub_of_eventually_eq {M : FiniteLengthSystem.{0} K} (C : CellAlg X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : IsSimp f)
    (hg : ∀ n, IsSimp (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => FiniteLengthSystem.rk (cfn C (g n) - cfn C f)) atTop (𝓝 0) := by
  have := C.fin
  have meas : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).meas True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν meas
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [rank_cellCalculus_sub (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end AbcFoundations.WittJets.InitialForms
