module

public import AbcConjecture.Foundations.HadamardValuedLattices.StoneCells.MeasureAlgebra

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace AbcFoundations.StoneCells
variable {L : Type*} [RkLat L] {K : Sublattice L}

structure Central (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem cut_iff_val {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := ValLat.modular (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, RkLat.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (ValLat.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace Central
variable {e e' f f' : L}

theorem symm (h : Central K e e') : Central K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : Central K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_of_disjoint (h : Central K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem eq_of_isCompl (h : Central K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ValLat.eq_of_le_of_val_le (h.le_of_disjoint hf c.disjoint.symm) ?_
  have h₁ := ValLat.modular e f
  have h₂ := ValLat.modular e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem anti (h : Central K e e') (g : Central K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem distrib (h : Central K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem inf (h : Central K e e') (g : Central K f f') : Central K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.distrib h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem sup (h : Central K e e') (g : Central K f f') : Central K (e ⊔ f) (e' ⊓ f') := (h.symm.inf g.symm).symm

theorem iSup (closed : ValLat.cl (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, Central K (e n) (e' n))
    (mono : Monotone e) : Central K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).anti (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, RkLat.inf_iSup_of_directed mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [RkLat.sup_iInf_of_directed anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (cut_iff_val compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((RkLat.tendsto_val_iSup mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [ValLat.d1_comm, ValLat.d1_of_le (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((RkLat.tendsto_val_iInf anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [ValLat.d1_of_le (iInf_le e' n)]; linarith⟩
  · have up := RkLat.tendsto_val_iSup (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := RkLat.tendsto_val_iInf (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [RkLat.inf_iSup_of_directed mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (cut_iff_val (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end Central

def center (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', Central K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.sup g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.inf g⟩

theorem iInf_mem_center (closed : ValLat.cl (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ center K)
    (anti : Antitone e) : ⨅ n, e n ∈ center K := by
  choose e' he using h
  exact ⟨_, (Central.iSup closed (fun n => (he n).symm) fun m n l => (he n).anti (he m) (anti l)).symm⟩

theorem exists_cells_center.{u} {L : Type u} [RkLat L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : ValLat.cl (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : CellAlg Ω L),
      (∀ e ∈ center K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.KeepsSub S := by
  let _ : BoundedOrder (center K) := Subtype.boundedOrder ⟨_, (Central.top hb ht).symm⟩ ⟨_, Central.top hb ht⟩
  let _ : DistribLattice (center K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.distrib hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (center K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (center K)
  let ι : BoundedLatticeHom (center K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := exists_cells_stone (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, Central.iSup closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurableSet_basic (⟨e, he⟩ : center K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.isCompl_cell hE
  rw [h₁, h₂] at compl ⊢
  exact he.eq_of_isCompl hf.mem compl ▸ he.cut S hS

end AbcFoundations.StoneCells
