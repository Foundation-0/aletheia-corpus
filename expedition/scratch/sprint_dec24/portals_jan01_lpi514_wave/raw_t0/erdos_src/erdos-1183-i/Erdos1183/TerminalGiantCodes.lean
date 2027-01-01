import Erdos1183.TerminalGiantTicket

/-! One common list of tested statuses per route. Both the
displacement and the unknown large offset at the first site are
determined by one ordered pair of observed traces. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a B : ℕ} {I U G : Finset α} {V : Window α}

omit [PartialOrder α] [Fintype α] in
theorem read_trace {W A I R : Finset α} (hw : A ⊆ W) (ht : W ∩ I = W ∩ R) :
    A ∩ I = A ∩ R := by
  ext x
  rw [mem_inter,mem_inter]
  exact and_congr_right fun hx => by
    have he : x ∈ W ∩ I ↔ x ∈ W ∩ R := by rw [ht]
    simpa only [mem_inter,hw hx,true_and] using he

noncomputable def seen (V : Window α) (G : Finset α) (σ : Scope) :=
  univ.filter fun I => V.Seen G σ.h σ.p I

theorem seen_cost (hb : V.Bound σ.q) (hG : G ⊆ U)
    (hc : G.card ≤ σ.q*(2*σ.q)*(2*σ.q)) :
    (traces (seen V U σ) G).card ≤ σ.menus := by
  have he := Window.menu hb σ.scale.positive (hc.trans σ.pool)
    ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right (2*σ.q) hc)).trans_lt σ.slots)
    hG (F := seen V U σ) (h := σ.h) (p := σ.p) (fun _ hi => (mem_filter.mp hi).2)
  exact he.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1))

namespace Ticket
variable (e : Ticket σ J wt cw) {f : Ticket σ J wt cw}

noncomputable def laneAt (B : ℕ) := route J wt cw σ.T B e.v

noncomputable def awake (B : ℕ) :=
  coarse (combined wt cw) σ.T B ∩ (clock α β).active e.v

noncomputable def scope (B : ℕ) :=
  Tree.heavy (combined wt cw) σ.T ∩
    (clock α β).around ((clock α β).around (e.awake B))

noncomputable def code (B : ℕ) :=
  (e.scope B ∩ e.I,e.scope B ∩ e.R)

theorem frozen (he : e.laneAt B = f.laneAt B) :
    (clock α β).mask (coarse (combined wt cw) σ.T B) e.v =
      (clock α β).mask (coarse (combined wt cw) σ.T B) f.v ∧ e.awake B = f.awake B := by
  have hm := (lane_eq (V := clock α β) (wt := combined wt cw)
    (G := coarse (combined wt cw) σ.T B) (B := B) (s := e.v) (t := f.v)
    (trail_mono J β) he).1
  exact ⟨hm,Window.active_mask hm⟩

theorem scope_eq (he : e.laneAt B = f.laneAt B) : e.scope B = f.scope B := by
  rw [scope,scope,(e.frozen he).2]

theorem scope_bound (hb : Suitable σ wt β) (B : ℕ) :
    (e.scope B).card ≤ σ.q*(2*σ.q)*(2*σ.q) := by
  have hh : (e.awake B).card ≤ σ.q :=
    (card_le_card inter_subset_right).trans (hb.clock _)
  exact (card_le_card inter_subset_right).trans ((hb.clock.around_size _).trans
    (Nat.mul_le_mul_right _ ((hb.clock.around_size _).trans (Nat.mul_le_mul_right _ hh))))

theorem include_awake (B : ℕ) : e.awake B ⊆ e.scope B := by
  intro x hx
  have hh := (mem_inter.mp hx).2
  have hn := Window.together hh hh (Or.inl le_rfl)
  exact mem_inter.mpr ⟨coarse_sub _ _ _ (mem_inter.mp hx).1,
    mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨x,hx,hn⟩,hn⟩⟩

theorem include_changes (hB : 0 < B) (hn : e.Narrow B) :
    changes (combined wt cw) σ.T e.I e.R ⊆ e.scope B := by
  have hx : e.x ∈ e.awake B := mem_inter.mpr ⟨(mem_coarse hB).mpr
    ⟨e.heavy,hn.1.trans (min_le_left _ _)⟩,e.aligned.support e.hit⟩
  exact subset_inter inter_subset_left (e.aligned.nearby e.hit hx)

theorem same_W (hB : 0 < B) (hn : e.Narrow B) (hf : f.Narrow B)
    (he : e.code B = f.code B) : e.W = f.W := by
  have hchanges (r : Ticket σ J wt cw) (hr : r.Narrow B) :
      changes (combined wt cw) σ.T r.I r.R = (r.code B).2 \ (r.code B).1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨-,hr',hi'⟩ := mem_changes.mp hx
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨r.include_changes hB hr hx,hr'⟩,
        fun h => hi' (mem_inter.mp h).2⟩
    · intro hx
      obtain ⟨hm,hm'⟩ := mem_sdiff.mp hx
      obtain ⟨hg,hr⟩ := mem_inter.mp hm
      exact mem_inter.mpr ⟨(mem_inter.mp hg).1,
        mem_sdiff.mpr ⟨hr,fun hi => hm' (mem_inter.mpr ⟨hg,hi⟩)⟩⟩
  rw [W,W,hchanges e hn,hchanges f hf,he]

theorem same_shift (hL : e.laneAt B = f.laneAt B) (he : e.code B = f.code B) :
    coarse (combined wt cw) σ.T B ∩ e.I = coarse (combined wt cw) σ.T B ∩ f.I := by
  obtain ⟨H,hH⟩ := e.aligned.left.marked
  obtain ⟨K,hK⟩ := f.aligned.left.marked
  obtain ⟨hm,-⟩ := e.frozen hL
  have ht : e.scope B ∩ e.I = f.scope B ∩ f.I := congrArg Prod.fst he
  rw [← e.scope_eq hL] at ht
  rw [hH.reduce (coarse_sub _ _ B) rfl,hK.reduce (coarse_sub _ _ B) hm]
  exact congrArg (fun Z => ((clock α β).expired (coarse (combined wt cw) σ.T B) e.v) ∪ Z) (read_trace (e.include_awake B) ht)

end Ticket
end Erdos1183.Terminal.Giant
