import Erdos1183.TreeLift

/-! Product nodes and their actual children, embedded in the root poset.
The carry and active poset always retain their original weights and order.
The base of a child uses the empty trace of the new carry factor. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

structure Node (α : Type*) where
  base : ℕ
  carry : Finset α
  active : Finset α
  deriving DecidableEq

namespace Node

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {T : Tile} {X : Finset ↥P.active} {V : Finset α}
    {wt : α → ℕ} {w : ℕ → Bool} {color : Bool} {N : ℕ}

def subwt (P : Node α) (wt : α → ℕ) (x : ↥P.active) := wt x.val

def length (P : Node α) (wt : α → ℕ) := weight wt P.active + 1

noncomputable def copies (P : Node α) := (traces P.carry).card

noncomputable def score (P : Node α) := P.copies * (traces P.active).card

def start (P : Node α) (wt : α → ℕ) (V : Finset α) := P.base + weight wt V

noncomputable def cost (P : Node α) (wt : α → ℕ) (f : ℕ → ℝ) :=
  potential (traces P.carry) (P.start wt) f (weight wt P.active)

noncomputable def shifts (P : Node α) (wt : α → ℕ) :=
  (traces P.carry).image (weight wt)

noncomputable def footprint (P : Node α) (wt : α → ℕ) :=
  (traces P.carry).biUnion fun V => (range (P.length wt)).image (P.start wt V + ·)

def Separated (P : Node α) := Apart P.carry P.active

/-- Every legal pair of ideals gives a location in the ambient word
and the required colour. -/
def Feasible (P : Node α) (wt : α → ℕ) (w : ℕ → Bool) (color : Bool) (N : ℕ) :=
  ∀ V ∈ traces P.carry, ∀ U ∈ traces P.active,
    P.start wt V + weight wt U ≤ N ∧ w (P.start wt V + weight wt U) = color

noncomputable def child (P : Node α) (wt : α → ℕ) (T : Tile) : Node α where
  base := P.base + weight (P.subwt wt) (required ↥P.active T.b)
  carry := P.carry ∪ extend (T.fixedPart ↥P.active)
  active := extend (T.moving ↥P.active)

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem subwt_pos (P : Node α) (hwt : ∀ x, 0 < wt x) : ∀ x, 0 < P.subwt wt x :=
  fun x => hwt x.val

omit [PartialOrder α] [Fintype α] in
theorem subwt_full (P : Node α) (wt : α → ℕ) :
    weight (P.subwt wt) univ = weight wt P.active := extend_weight_full wt P.active

theorem copies_pos (P : Node α) : 0 < P.copies := card_pos.mpr (trace_nonempty _)

theorem shift_zero (P : Node α) (wt : α → ℕ) : 0 ∈ P.shifts wt :=
  mem_image.mpr ⟨_,trace_empty _,by simp [weight]⟩

theorem shift_card (P : Node α) (wt : α → ℕ) : (P.shifts wt).card ≤ P.copies :=
  card_image_le

theorem footprint_card (P : Node α) (wt : α → ℕ) :
    (P.footprint wt).card ≤ P.copies * P.length wt := by
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _V ∈ traces P.carry, P.length wt :=
      sum_le_sum fun _ _ => card_image_le.trans (card_range _).le
    _ = _ := by simp [copies]

theorem mem_footprint {z : ℕ} :
    z ∈ P.footprint wt ↔ ∃ V ∈ traces P.carry, ∃ u < P.length wt, P.start wt V + u = z := by
  simp [footprint]

theorem Feasible.fits (h : P.Feasible wt w color N) :
    P.base + weight wt P.carry + weight wt P.active ≤ N :=
  (h _ (trace_full _) _ (trace_full _)).1

theorem Feasible.located (h : P.Feasible wt w color N) : P.footprint wt ⊆ range (N+1) := by
  intro z hz
  obtain ⟨V,hV,u,hu,rfl⟩ := mem_footprint.mp hz
  have h1 := (h V hV _ (trace_full _)).1
  unfold length at hu
  exact mem_range.mpr (by omega)

omit [Fintype α] in
theorem Separated.fixed (h : P.Separated) (T : Tile) :
    Apart P.carry (extend (T.fixedPart ↥P.active)) :=
  h.restrict_right (extend_sub _)

omit [Fintype α] in
theorem Separated.child (h : P.Separated) (hc : T.Clean ↥P.active) (wt : α → ℕ) :
    (P.child wt T).Separated := by
  intro x y hx hy
  rcases mem_union.mp hx with hx|hx
  · exact h hx (extend_sub _ hy)
  · exact hc.apart.extend hx hy

omit [Fintype α] in
theorem child_length (P : Node α) (wt : α → ℕ) (T : Tile) :
    (P.child wt T).length wt = childLength (P.subwt wt) T := by
  rw [child,length,childLength]
  exact congrArg (· + 1) (extend_weight wt _)

theorem Separated.child_copies (h : P.Separated) (T : Tile) (wt : α → ℕ) :
    (P.child wt T).copies = P.copies * (traces (T.fixedPart ↥P.active)).card := by
  simp only [Node.child,copies,(h.fixed T).card_traces,card_traces_extend]

theorem Separated.child_score (h : P.Separated) (hc : T.Clean ↥P.active) (wt : α → ℕ) :
    (P.child wt T).score = P.copies *
      (box (required ↥P.active T.b) (possible ↥P.active T.c)).card := by
  rw [score,h.child_copies,hc.product,← mul_assoc]
  simp only [Node.child,card_traces_extend]



omit [Fintype α] in
theorem low_weight (hc : T.Clean ↥P.active) (hx : X ∈ traces (T.fixedPart ↥P.active))
    (wt : α → ℕ) :
    weight (P.subwt wt) (T.low X) =
      weight (P.subwt wt) (required ↥P.active T.b) + weight (P.subwt wt) X := by
  apply sum_union
  exact disjoint_left.mpr fun _ hr hX =>
    (mem_sdiff.mp (hc.factor.sub ((mem_traces.mp hx).1 hX))).2 hr

theorem Separated.start_child (h : P.Separated) (hc : T.Clean ↥P.active)
    (hv : V ∈ traces P.carry) (hx : X ∈ traces (T.fixedPart ↥P.active)) (wt : α → ℕ) :
    (P.child wt T).start wt (V ∪ extend X) =
      P.start wt V + weight (P.subwt wt) (T.low X) := by
  have hw : weight wt (V ∪ extend X) = weight wt V + weight (P.subwt wt) X :=
    pair_weight (h.fixed T) wt hv hx
  rw [start,hw,start,low_weight hc hx]
  dsimp [Node.child]
  omega

theorem Separated.translate (h : P.Separated) (hc : T.Clean ↥P.active)
    (hv : V ∈ traces P.carry) (hx : X ∈ traces (T.fixedPart ↥P.active))
    {Y : Finset ↥P.active} (hy : Y ∈ traces (T.moving ↥P.active)) (wt : α → ℕ) :
    (P.child wt T).start wt (V ∪ extend X) + weight wt (extend Y) =
      P.start wt V + weight wt (extend (T.low X ∪ Y)) := by
  rw [h.start_child hc hv hx,extend_weight,extend_weight]
  exact (Nat.add_assoc _ _ _).trans (congrArg (_ + ·) (hc.copy_weight hx hy (P.subwt wt)).symm)

theorem Feasible.child (h : P.Feasible wt w color N) (hs : P.Separated)
    (hc : T.Clean ↥P.active) : (P.child wt T).Feasible wt w color N := by
  intro V hv U hu
  obtain ⟨hv',hx,he⟩ := split_extend (X := T.fixedPart ↥P.active) (B := P.carry) hv
  have hy := restrict_trace (Y := T.moving ↥P.active) hu
  have he' := extend_trace_eq (Y := T.moving ↥P.active) hu
  have hlo := extend_ideal (mem_box.mp (hc.copy hx hy)).1
  have hloc := h _ hv' _ hlo
  have e := hs.translate hc hv' hx hy wt
  rw [he,he'] at e
  rw [e]
  exact hloc

theorem Separated.child_cost (h : P.Separated) (hc : T.Clean ↥P.active)
    (wt : α → ℕ) (f : ℕ → ℝ) :
    (P.child wt T).cost wt f =
      advance (traces P.carry) (P.start wt) (P.subwt wt) f T := by
  have hw : weight wt (P.child wt T).active =
      weight (P.subwt wt) (T.moving ↥P.active) := extend_weight _ _
  rw [cost,advance,potential_sum,potential_sum,hw,card_product]
  change _ / ((P.child wt T).copies : ℝ)^2 = _
  rw [h.child_copies]
  apply congrArg (· / ((P.copies * (traces (T.fixedPart ↥P.active)).card : ℕ) : ℝ)^2)
  rw [show (P.child wt T).carry = P.carry ∪ extend (T.fixedPart ↥P.active) from rfl,
      sum_pair_extend (h.fixed T)]
  apply sum_congr rfl
  rintro ⟨V,X⟩ hp
  obtain ⟨hv,hx⟩ := mem_product.mp hp
  exact congrArg _ (h.start_child hc hv hx wt)


theorem Separated.foot_child (h : P.Separated) (hc : T.Clean ↥P.active)
    (wt : α → ℕ) {z : ℕ} :
    z ∈ (P.child wt T).footprint wt ↔
      ∃ V ∈ traces P.carry, ∃ u ∈ T.foot (P.subwt wt), P.start wt V + u = z := by
  rw [mem_footprint,P.child_length]
  constructor
  · rintro ⟨V,hv,u,hu,rfl⟩
    obtain ⟨hv',hx,he⟩ := split_extend (X := T.fixedPart ↥P.active) (B := P.carry) hv
    refine ⟨_,hv',_,Tile.mem_foot.mpr ⟨_,hx,u,hu,rfl⟩,?_⟩
    rw [← Nat.add_assoc,← h.start_child hc hv' hx,he]
  · rintro ⟨V,hv,u,hu,rfl⟩
    obtain ⟨X,hx,y,hy,rfl⟩ := Tile.mem_foot.mp hu
    refine ⟨V ∪ extend X,(h.fixed T).trace_pair hv (extend_trace hx),y,hy,?_⟩
    rw [h.start_child hc hv hx,Nat.add_assoc]

theorem Separated.inherited (h : P.Separated) (hc : T.Clean ↥P.active) (wt : α → ℕ) :
    (P.child wt T).footprint wt ⊆ P.footprint wt := by
  intro z hz
  obtain ⟨V,hv,u,hu,rfl⟩ := (h.foot_child hc wt).mp hz
  have hi := mem_range.mp (hc.foot_inside _ hu)
  rw [P.subwt_full] at hi
  exact mem_footprint.mpr ⟨V,hv,u,hi,rfl⟩

theorem Separated.shift_inherited (h : P.Separated)
    (wt : α → ℕ) {z : ℕ} (hz : z ∈ (P.child wt T).shifts wt) :
    ∃ v ∈ P.shifts wt, ∃ u < P.length wt, v + u = z := by
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨hv',hx,he⟩ := split_extend (X := T.fixedPart ↥P.active) (B := P.carry) hv
  let Y := restrict P.active (V ∩ extend (T.fixedPart ↥P.active))
  have h1 : weight wt (extend Y) ≤ weight wt P.active := Terminal.weight_mono _ (extend_sub _)
  refine ⟨_,mem_image_of_mem (weight wt) hv',_,Nat.lt_succ_iff.mpr h1,?_⟩
  have h2 := ((h.fixed T).disjoint.mono (mem_traces.mp hv').1
    (extend_mono (mem_traces.mp hx).1))
  exact (sum_union (f := wt) h2).symm.trans (congrArg (weight wt) he)

def root (α : Type*) [Fintype α] (offset : ℕ) : Node α := ⟨offset,∅,univ⟩

theorem traces_nil (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] :
    traces (∅ : Finset α) = {∅} := by
  ext X
  simp [mem_traces]

omit [DecidableEq α] in
theorem root_separated (α : Type*) [PartialOrder α] [Fintype α] (offset : ℕ) :
    (root α offset).Separated := by
  intro x y hx
  exact False.elim ((notMem_empty x) hx)

theorem root_score (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (offset : ℕ) :
    (root α offset).score = (ideals α).card := by
  simp [score,copies,root,traces_nil,trace_univ]

theorem root_cost (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (offset : ℕ) (wt : α → ℕ) (f : ℕ → ℝ) :
    (root α offset).cost wt f = intervalCost f (weight wt univ) offset := by
  simp [cost,potential_sum,root,traces_nil,start,weight]

theorem root_feasible {offset : ℕ} (h : offset + weight wt univ ≤ N)
    (hw : ∀ I, IsIdeal I → w (offset + weight wt I) = color) :
    (root α offset).Feasible wt w color N := by
  intro V hv U hu
  simp only [root,traces_nil,mem_singleton] at hv
  simp only [root,trace_univ,mem_ideals] at hu
  subst V
  have he : (root α offset).start wt ∅ = offset := by simp [start,root,weight]
  rw [he]
  exact ⟨(Nat.add_le_add_left (Terminal.weight_mono wt (subset_univ U)) offset).trans h,hw U hu⟩

end Node
end Erdos1183.Tree


