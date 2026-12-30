module

public import AbcConjecture.Foundations.HadamardValuedLattices.StoneCells.Center

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations.StoneCells
variable {L : Type*} [RkLat L]

theorem iInf_step_of_tendsto (x : Fil L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem iSup_step_of_tendsto (x : Fil L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem iInf_step_rat (x : Fil L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem iInf_step_nat (x : Fil L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem iSup_step_neg_nat (x : Fil L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem step_mem_center {K : Sublattice L} (closed : ValLat.cl (K : Set L) ⊆ K) {x x' : Fil L} (h : Fil.Opp x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (keeps : ∀ S ∈ K, Fil.KeepsSub x x' S) (a : ℝ) :
    x.step a ∈ center K := by
  have dense : Dense {t | 0 < x.law {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← iInf_step_of_tendsto x (fun n => (mem n).1) lim]
  refine iInf_mem_center closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.law {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.isCompl null, fun S hS => (h.keepsSub_iff S).1 (keeps S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : CellAlg Ω L)

theorem cell_iInter_countable {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cell_iInter fun n => hE _, ← he.iInf_comp]

theorem null_of_cell {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.val_cell E hE, h, RkLat.val_bot])

theorem cell_eq_cell_compl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := null_of_cell C (hE.inter hF) (by rw [C.cell_inter E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := null_of_cell C (hE.union hF).compl (by
    have c := C.isCompl_cell (hE.union hF)
    rw [C.cell_union E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cell_mono hF hE.compl ?_).antisymm (C.cell_mono hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem exists_ereal_level (x : Fil L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E meas cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (meas q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← iInf_step_rat]
  simp only [← cell]
  rw [← cell_iInter_countable C fun q : {q : ℚ // (q : ℝ) < a} => meas q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem exists_level (x : Fil L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, meas, cell⟩ := exists_ereal_level C x hx
  have mset : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const meas
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    null_of_cell C (.iInter fun n => mset n) (by
      simp only [C.cell_iInter fun n : ℕ => mset n, cell, iInf_step_nat])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    null_of_cell C (MeasurableSet.iUnion fun n : ℕ => mset (-n)).compl (by
      have c := C.isCompl_cell (MeasurableSet.iUnion fun n : ℕ => mset (-n))
      simp only [C.cell_iUnion fun n : ℕ => mset (-n), cell, iSup_step_neg_nat] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, meas.ereal_toReal, fun a => ?_⟩
  have mset' : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const meas.ereal_toReal
  rw [← cell]
  refine (C.cell_mono mset' (mset a) ?_).antisymm (C.cell_mono (mset a) mset' ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem cell_neg_level {x x' : Fil L} (h : Fil.Opp x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (meas : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have mset : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const meas
  have compl := (h.symm.isCompl' a).symm
  rw [← iSup_step_of_tendsto x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell_iUnion mset] at compl
  rw [← e, cell_eq_cell_compl C (.iUnion mset) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem exists_cells {J : Type} {x x' : J → Fil L} (h : Fil.Comm x x') :
    ∃ C : CellAlg (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, Fil.KeepsSub (x j) (x' j) S) → C.KeepsSub S := by
  have lat := fun j => (h.opp j).keepsSub_lattice
  let K : Sublattice L :=
    { carrier := {S | ∀ j, Fil.KeepsSub (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (lat j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (lat j).2.2.2.1 (hS j) (hT j) }
  have closed : ValLat.cl (K : Set L) ⊆ K := fun S hS j =>
    (lat j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.keeps i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.keeps i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := exists_cells_center (K := K) (fun j => (lat j).1) (fun j => (lat j).2.1) closed
  have step := fun j a => cells _ (step_mem_center closed (h.opp j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have step' := fun j a =>
    cells _ (step_mem_center closed (h.opp j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f meas cell using fun j => exists_level C (x j) (step j)
  exact ⟨C.comap (fun ω j => f j ω) (Measurable.of_eval meas),
    fun j a => ⟨cell j a, cell_neg_level C (h.opp j) (step' j) (meas j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval meas hE)⟩

end AbcFoundations.StoneCells
