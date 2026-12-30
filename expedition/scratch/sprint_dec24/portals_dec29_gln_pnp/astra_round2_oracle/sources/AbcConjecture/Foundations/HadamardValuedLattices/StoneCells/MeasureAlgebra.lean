module

public import AbcConjecture.Foundations.HadamardValuedLattices.Cells

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AbcFoundations.StoneCells
variable {B : Type*} [BooleanAlgebra B]

def Stone (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def basic (b : B) : Set (Stone B) := {I | b ∉ I.1}

theorem basic_top : basic (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem basic_bot : basic (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem basic_mono {a b : B} (h : a ≤ b) : basic a ⊆ basic b := fun I ha hb => ha (I.1.lower h hb)

theorem basic_sup (a b : B) : basic (a ⊔ b) = basic a ∪ basic b := by
  ext I
  simp only [basic, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem basic_inf (a b : B) : basic (a ⊓ b) = basic a ∩ basic b :=
  (subset_inter (basic_mono inf_le_left) (basic_mono inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem basic_compl (a : B) : basic aᶜ = (basic a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (basic_inf _ _).symm.trans (by rw [inf_compl_eq_bot, basic_bot, bot_eq_empty])
  · exact (basic_sup _ _).symm.trans (by rw [sup_compl_eq_top, basic_top, top_eq_univ])

theorem basic_sdiff (a b : B) : basic (a \ b) = basic a \ basic b := by
  rw [_root_.sdiff_eq, basic_inf, basic_compl, Set.sdiff_eq]

theorem exists_mem_basic {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ basic (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem eq_bot_of_basic {b : B} (h : basic b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exists_mem_basic (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem le_of_basic {a b : B} (h : basic a ⊆ basic b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_basic (by rw [basic_sdiff, Set.sdiff_eq_empty.2 h]))

theorem basic_injective : Function.Injective (basic : B → Set (Stone B)) :=
  fun _ _ h => (le_of_basic h.le).antisymm (le_of_basic h.ge)

theorem isSetRing_basic : IsSetRing (range (basic : B → Set (Stone B))) where
  empty_mem := ⟨⊥, basic_bot⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basic_sup a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basic_sdiff a b⟩

instance : MeasurableSpace (Stone B) := .generateFrom (range basic)

theorem measurableSet_basic (b : B) : MeasurableSet (basic b) := .basic _ ⟨b, rfl⟩

theorem exists_measure (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (Stone B), ∀ b, ν (basic b) = v b := by
  have inv : ∀ b : B, Function.invFun basic (basic b) = b := Function.leftInverse_invFun basic_injective
  let m : AddContent ℝ≥0∞ (range (basic : B → Set (Stone B))) :=
    isSetRing_basic.addContent_of_union (fun s => v (Function.invFun basic s))
      (by rw [← basic_bot, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← basic_sup, inv, inv, inv]
        exact add a b (disjoint_iff.2 (eq_bot_of_basic (by rw [basic_inf, h.inter_eq]))))
  have hm : ∀ b, m (basic b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_basic fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_basic m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => basic (b n) := funext fun n => (hb n).symm
      have anti' : Antitone b := fun i j h => le_of_basic (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exists_mem_basic anti' ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((anti' hk).trans_eq hn), bot]
  exact ⟨m.measure isSetRing_basic.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq isSetRing_basic.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [RkLat L] (ι : BoundedLatticeHom B L)

theorem exists_measure_val : ∃ ν : Measure (Stone B), IsFiniteMeasure ν ∧ ∀ b, ν.real (basic b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := exists_measure (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, RkLat.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := ValLat.modular (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, RkLat.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (RkLat.val_nonneg _) (RkLat.val_nonneg _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← basic_top, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (RkLat.val_nonneg _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (Stone B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (basic b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq_of_basic_ae {a b : B} (h : basic a =ᵐ[ν] basic b) : a = b := by
  have le : ∀ {a b : B}, basic a ≤ᵐ[ν] basic b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((RkLat.eq_bot_of_val ?_).trans ι.map_bot'.symm))
    rw [← hν, basic_sdiff, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem exists_ae_eq_basic (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (Stone B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] basic b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [basic_bot]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [basic_compl]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, basic (b n) = ⋃ n, basic (partialSups b n) := by
      refine (iUnion_mono fun n => basic_mono (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => basic (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, basic_sup]
        exact union_subset ih (subset_iUnion (fun n => basic (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => basic (partialSups b n)) fun _ _ h => basic_mono (mono h))
    have lim' := RkLat.tendsto_val_iSup (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => basic_mono (le n)) ?_
      (MeasurableSet.iUnion fun n => measurableSet_basic _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem exists_cells_stone (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : CellAlg (Stone B) L, (∀ b, C.cell (basic b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := exists_measure_val ι
  have rep : ∀ E : Set (Stone B), ∃ b, MeasurableSet E → E =ᵐ[ν] basic b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (exists_ae_eq_basic inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (Stone B)} {b : B}, MeasurableSet E → E =ᵐ[ν] basic b → r E = b := fun hE h =>
    eq_of_basic_ae inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurableSet_basic b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ basic_top.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (basic_inf (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (basic_sup (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end AbcFoundations.StoneCells
