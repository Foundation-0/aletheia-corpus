module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.LovaszExtension
variable {L : Type*} [RkLat L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem real_iUnion_eq_val (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (RkLat.tendsto_val_iSup hu)

theorem real_iInter_eq_val (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (RkLat.tendsto_val_iInf hu)
end Limits

def quad (x y : Fil L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : Fil L)

theorem quad_anti : Antitone (quad x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem jointLaw_Ici (p : ℝ × ℝ) : (law2 x y).real (Ici p) = val (quad x y p) := by
  rw [quad, ← jointLaw_Ici_prod_Ici, Ici_prod_Ici]

theorem quad_inf_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    quad x y p ⊓ s.sup (fun i => quad x y (f i)) = s.sup fun i => quad x y (p ⊔ f i) := by
  classical
  have h := twoChains x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem jointLaw_biUnion_Ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (law2 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => quad x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [RkLat.val_bot]
  | insert j s _ ih =>
    have meas := measureReal_union_add_inter (μ := law2 x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have modular := ValLat.modular (quad x y (f j)) (s.sup fun i => quad x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at meas
    rw [quad_inf_sup] at modular
    rw [ih, ih, jointLaw_Ici] at meas
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem jointLaw_iUnion_Ici {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (law2 x y).real (⋃ i, Ici (f i)) = val (⨆ i, quad x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine real_iUnion_eq_val (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [jointLaw_biUnion_Ici, Finset.sup_eq_iSup]

theorem jointLaw_iUnion_inter_iUnion {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (law2 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, quad x y (f i)) ⊓ ⨆ k, quad x y (g k)) := by
  have meas := measureReal_union_add_inter (μ := law2 x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have modular := ValLat.modular (⨆ i, quad x y (f i)) (⨆ k, quad x y (g k))
  have both := jointLaw_iUnion_Ici x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, jointLaw_iUnion_Ici, jointLaw_iUnion_Ici] at meas
  linarith

theorem iSup_quad_fst (a : ℝ) : ⨆ n : ℕ, quad x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [quad]
  rw [← RkLat.inf_iSup_of_directed mono.directed_le, top, inf_top_eq]

theorem iUnion_Ici_fst (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def Above (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (Above c) := Subtype.countable

def Above.pt {c : ℝ} (q : Above c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_above {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : Above c, q.pt ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem iUnion_above (c : ℝ) : ⋃ q : Above c, Ici q.pt = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), exists_above⟩

def half (c : ℝ) : L := ⨆ q : Above c, quad x y q.pt

theorem quad_le_half {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : quad x y p ≤ half x y c :=
  (exists_above h).elim fun q hq => le_iSup_of_le q (quad_anti x y hq)

theorem half_anti : Antitone (half x y) := fun _ _ h => iSup_le fun q => quad_le_half x y (h.trans_lt q.2)

theorem jointLaw_inter_halfPlane (a c : ℝ) :
    (law2 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ half x y c) := by
  rw [← iUnion_Ici_fst, ← iUnion_above, jointLaw_iUnion_inter_iUnion, iSup_quad_fst, half]

theorem sum_step_eq_half (c : ℝ) : (sum x y).step c = ⨅ c' : Iio c, half x y c' := by
  rw [sum_step, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => quad_le_half x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.pt.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem jointLaw_sum : law2 x (sum x y) = (law2 x y).map fun p => (p.1, p.1 + p.2) :=
  jointLaw_unique _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), sum_step_eq_half, inf_iInf,
      ← real_iInter_eq_val (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (half_anti x y (Subtype.coe_le_coe.2 l))) fun c' => jointLaw_inter_halfPlane x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem law_sum : (sum x y).law = (law2 x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_jointLaw x (sum x y), jointLaw_sum, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end AbcFoundations.Fil.LovaszExtension
