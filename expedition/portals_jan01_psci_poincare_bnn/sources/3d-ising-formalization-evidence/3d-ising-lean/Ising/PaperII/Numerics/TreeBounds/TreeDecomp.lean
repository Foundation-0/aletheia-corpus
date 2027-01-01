import Ising.PaperII.Numerics.TreeBounds.TreeSurvive
import Ising.PaperII.Numerics.TreeBounds.TreeLabelled
import Ising.PaperII.Numerics.TreeBounds.TreeBranch

/-!
# Order-34 speed-up S4, step II.5b: decomposition of an admissible tree at its root cluster

Design of 17 December 2026 (`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`,
`PLAN.md` section 3.2). The recursive step of the tree count `bnd_cnt` (`BndTreeSurvive.lean`).

Let `(T, x)` be admissible (`bnd_adm`) with the root `ρ` at the site `s`. The **root cluster**
`C` is the stay cluster of `ρ` (`bnd_clu`): the labels joined to `ρ` by stays. Then

* `T` restricted to `C` is a tree with `R = ∅` for the tie-break (`bnd_clu_penrose`), one of the
  `(|C| - 1)!` Penrose trees of `C` (`bnd_penrose_count`);
* the labels outside `C` fall into **branches**: the components of `T` minus `C`. Each branch `B`
  hangs from one member `u ∈ C` by one bond `u - c` (`c ∈ B` its root, at the neighbouring site
  `t = x_c` of `s`); with the parent site `s` as phantom parent the branch is again admissible
  (`bnd_adm_branch`);
* **slots**: at an odd site (`bnd_cnt_decomp_odd`) two branches sit at different neighbouring
  sites (A2), and none at the phantom parent site of `ρ` (P): a branch occupies one of the
  directions `bnd_slotL s par` (6, or 5 below a parent), and can be attached to any of the `|C|`
  members (`bnd_fibL`). At an even site (`bnd_cnt_decomp_even`) two branches at the same member
  sit at different sites (A1), and none at the parent site from `ρ` (P): a branch occupies one of
  the pairs (member, direction) `bnd_slotH C ρ s par` (`6|C|`, or `6|C| - 1`) (`bnd_fibH`).

Recording the labels of the branch in each slot as a map `φ : ι ∖ C → slots`, the pair `(T, x)` is
determined by `T|C`, `φ`, and for each occupied slot the member, the root, the tree and the
positions of the branch; the weight `Π_T |F_q|` is the product of `z` per branch bond and the
branch weights (stays weigh `1`). Hence the inequalities `bnd_cnt_decomp_odd`,
`bnd_cnt_decomp_even` (an injection into the index set of the right-hand side; equality holds
for `L ≥ 3`, but only `≤` is needed).

Proof. The tree surgery is generic (`BndTreeBranch.lean`: the attaching pair `bnd_aux_td_rt` of a
label outside `C`, products over the edges branch by branch, sums along an injection). The slot
map sends a label outside `C` to the site of its attaching root (`bnd_aux_td_phiL`), resp. to the
attaching member and that site (`bnd_aux_td_phiH`); `bnd_aux_td_hyp` collects what the injection
needs of it, and `bnd_aux_td_core` is the injection for a fixed root cluster and slot map.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

section decomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The **root cluster**: the labels joined to `ρ` by stays of `T`. -/
def bnd_clu (L : ℕ) (x : ι → InfraSite L) (T : SimpleGraph ι) (ρ : ι) : Finset ι :=
  Finset.univ.filter fun u ↦ (bnd_stay L x T).Reachable ρ u

/-- Membership in the root cluster. -/
theorem bnd_aux_td_mem_clu (L : ℕ) {x : ι → InfraSite L} {T : SimpleGraph ι} {ρ u : ι} :
    u ∈ bnd_clu L x T ρ ↔ (bnd_stay L x T).Reachable ρ u := by
  unfold bnd_clu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype ι] [DecidableEq ι] in
/-- Stays of a restriction are stays. -/
theorem bnd_aux_td_stay_reach_sub (L : ℕ) {x : ι → InfraSite L} {T : SimpleGraph ι}
    {B : Finset ι} {a b : B}
    (h : (bnd_stay L (fun i : B ↦ x i) (T.comap (Subtype.val : B → ι))).Reachable a b) :
    (bnd_stay L x T).Reachable a.1 b.1 :=
  h.map (⟨Subtype.val, fun {_ _} h ↦ ⟨h.1, h.2⟩⟩ :
    bnd_stay L (fun i : B ↦ x i) (T.comap (Subtype.val : B → ι)) →g bnd_stay L x T)

omit [Fintype ι] [DecidableEq ι] in
/-- The weights of a restriction are the weights of the image pairs. -/
theorem bnd_aux_td_w_sub (L : ℕ) (τ : Sym2 ι → ℝ) (x : ι → InfraSite L) (B : Finset ι)
    (e : Sym2 B) :
    bnd_w L (bnd_tauSub τ B) (fun i : B ↦ x i) e = bnd_w L τ x (e.map Subtype.val) := by
  induction e using Sym2.ind with
  | _ a b => simp only [bnd_w, bnd_tauSub, bnd_cls_mk, Sym2.map_mk]

omit [Fintype ι] [DecidableEq ι] in
/-- The restriction of a tree to a set on which it is connected is a tree. -/
theorem bnd_aux_td_comap_tree {T : SimpleGraph ι} (hT : T.IsTree) (B : Finset ι)
    (hconn : (T.comap (Subtype.val : B → ι)).Connected) :
    (T.comap (Subtype.val : B → ι)).IsTree :=
  ⟨hconn, hT.isAcyclic.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective⟩

/-- **The root cluster carries a Penrose tree** (A3): `T` restricted to the root cluster `C` is a
tree (the stays joining `C` stay inside `C`; `T` has no cycle), and no pair of `C` lies in its
`R` for the restricted tie-break (a path inside `C` is the path in `T`, and all pairs of `C`
have the same class, so the order is the order of `τ`). -/
theorem bnd_clu_penrose (L : ℕ) [NeZero L] {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ)
    {x : ι → InfraSite L} {T : SimpleGraph ι} (hT : T.IsTree) {ρ : ι}
    {par : Option (InfraSite L)} (hadm : bnd_adm L τ x T ρ par) :
    (T.comap (Subtype.val : bnd_clu L x T ρ → ι)).IsTree ∧
      p2K_heavy (bnd_tauSub τ (bnd_clu L x T ρ))
        (T.comap (Subtype.val : bnd_clu L x T ρ → ι)) = ∅ := by
  have _ := hτ
  have hmem : ∀ u, u ∈ bnd_clu L x T ρ ↔ (bnd_stay L x T).Reachable ρ u := fun u ↦
    bnd_aux_td_mem_clu L
  set C := bnd_clu L x T ρ with hC
  have hTC : (T.comap (Subtype.val : C → ι)).IsTree := by
    refine bnd_aux_td_comap_tree hT C (bnd_aux_td_comap_conn (bnd_stay_le L x T) C
      ((hmem ρ).mpr (SimpleGraph.Reachable.refl _)) (fun j hj ↦ (hmem j).mp hj) ?_)
    exact fun a b hab ha ↦ (hmem b).mpr (((hmem a).mp ha).trans hab.reachable)
  refine ⟨hTC, Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
  have hxa : ∀ c : C, x c.1 = x ρ := fun c ↦ (bnd_stay_reach_eq L ((hmem c.1).mp c.2)).symm
  have hcls : ∀ f : Sym2 C, bnd_w L τ x (f.map Subtype.val) =
      (bnd_cls L x s(ρ, ρ) : ℝ) + bnd_tauSub τ C f := by
    intro f
    induction f using Sym2.ind with
    | _ c d => simp only [bnd_w, bnd_tauSub, Sym2.map_mk, bnd_cls_mk, hxa c, hxa d]
  induction e using Sym2.ind with
  | _ a b =>
    have h := bnd_aux_td_heavy_sub hT C hTC (bnd_w L τ x) (bnd_tauSub τ C)
      (fun e f hef ↦ by rw [hcls, hcls]; linarith) he
    exact hadm.2.2.2.1 a.1 b.1 (((hmem a.1).mp a.2).symm.trans ((hmem b.1).mp b.2)) h

/-- **Branches are admissible with the phantom parent.** Let `B` be a set of labels on which `T`
restricts to a connected graph, `c ∈ B` joined by a bond of `T` to `u ∉ B`. Then the restriction
of `(T, x)` to `B`, rooted at `c`, with the tie-break restricted to `B`, is a tree and admissible
with the phantom parent site `x_u`: (A0)-(A3) are inherited (adjacency, stay paths and light
paths of the restriction are those of `T`), and (P) is (A1) at `c` (both `u` and a bond
neighbour of `c` in `B` are bond neighbours of `c`) or, if `x_c` is odd, (A2) on the stay cluster
of `c`. -/
theorem bnd_adm_branch (L : ℕ) [NeZero L] {τ : Sym2 ι → ℝ} {x : ι → InfraSite L}
    {T : SimpleGraph ι} (hT : T.IsTree) {ρ : ι} {par : Option (InfraSite L)}
    (hadm : bnd_adm L τ x T ρ par) (B : Finset ι) {c u : ι} (hc : c ∈ B) (hu : u ∉ B)
    (hcu : T.Adj c u) (hb : x c ≠ x u) (hconn : (T.comap (Subtype.val : B → ι)).Connected) :
    (T.comap (Subtype.val : B → ι)).IsTree ∧
      bnd_adm L (bnd_tauSub τ B) (fun i : B ↦ x i) (T.comap (Subtype.val : B → ι)) ⟨c, hc⟩
        (some (x u)) := by
  have hTB := bnd_aux_td_comap_tree hT B hconn
  refine ⟨hTB, fun a b hab ↦ hadm.1 a.1 b.1 hab, ?_, ?_, ?_, ?_⟩
  · intro v d d' hd hd' hne h1 h2
    exact hadm.2.1 v.1 d.1 d'.1 hd hd' (fun h ↦ hne (Subtype.ext h)) h1 h2
  · intro v v' d d' hvv' hodd hd hd' hne h1 h2
    exact hadm.2.2.1 v.1 v'.1 d.1 d'.1 (bnd_aux_td_stay_reach_sub L hvv') hodd hd hd'
      (fun h ↦ hne (Subtype.ext h)) h1 h2
  · intro a b hab h
    have h' := bnd_aux_td_heavy_sub hT B hTB (bnd_w L τ x)
      (bnd_w L (bnd_tauSub τ B) (fun i : B ↦ x i))
      (fun e f hef ↦ by rwa [bnd_aux_td_w_sub, bnd_aux_td_w_sub] at hef) h
    exact hadm.2.2.2.1 a.1 b.1 (bnd_aux_td_stay_reach_sub L hab) h'
  · rintro p ⟨⟩ v d hv hvor hvd hne
    have hdu : d.1 ≠ u := fun h ↦ hu (h ▸ d.2)
    rcases hvor with rfl | hodd
    · exact hadm.2.1 c d.1 u hvd hcu hdu hne (Ne.symm hb)
    · exact (hadm.2.2.1 c v.1 u d.1 (bnd_aux_td_stay_reach_sub L hv) hodd hcu hvd
        (Ne.symm hdu) (Ne.symm hb) hne).symm

/-- The labels outside `C` that `φ` puts into the slot `σ`, as a subset of `ι`. -/
def bnd_fib {S : Type*} [DecidableEq S] {C : Finset ι} (φ : {i // i ∉ C} → S) (σ : S) :
    Finset ι :=
  (Finset.univ.filter fun i : {i // i ∉ C} ↦ φ i = σ).map (Function.Embedding.subtype _)

end decomp

/-- The slots of a cluster at an **odd** site `s`: the neighbouring sites, except the phantom
parent site. -/
def bnd_slotL (L : ℕ) [NeZero L] (s : InfraSite L) (par : Option (InfraSite L)) :
    Finset (InfraSite L) :=
  (bnd_nbr L s).filter fun t ↦ par ≠ some t

/-- The slots of a cluster `C` with root `ρ` at an **even** site `s`: the pairs (member,
neighbouring site), except (root, phantom parent site). -/
def bnd_slotH (L : ℕ) [NeZero L] {ι : Type*} [DecidableEq ι] (C : Finset ι) (ρ : ι)
    (s : InfraSite L) (par : Option (InfraSite L)) : Finset (ι × InfraSite L) :=
  (C ×ˢ bnd_nbr L s).filter fun p ↦ ¬ (p.1 = ρ ∧ par = some p.2)

/-- The weight of the labels `B` in a slot at the neighbouring site `t` of an **odd** cluster at
`s` with `r` members: `1` if the slot is empty, otherwise `r z Σ_{c ∈ B} cnt(B, c, t, some s)`
(the member the branch hangs from, the bond, the root of the branch and the branch). -/
def bnd_fibL (L : ℕ) [NeZero L] (z : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Sym2 ι → ℝ) (r : ℕ) (s t : InfraSite L) (B : Finset ι) : ℝ :=
  if B = ∅ then 1 else
    (r : ℝ) * z * ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s)

/-- The weight of the labels `B` in a slot at the neighbouring site `t` of an **even** cluster at
`s` (the member is part of the slot): `1` if empty, otherwise
`z Σ_{c ∈ B} cnt(B, c, t, some s)`. -/
def bnd_fibH (L : ℕ) [NeZero L] (z : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Sym2 ι → ℝ) (s t : InfraSite L) (B : Finset ι) : ℝ :=
  if B = ∅ then 1 else z * ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s)

/-! ### The decomposition for one pair `(T, x)` and one slot map -/

section core

/-- Membership in a fibre of a slot map. -/
theorem bnd_aux_td_mem_fib {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [DecidableEq S]
    {C : Finset ι} (φ : {i // i ∉ C} → S) (σ : S) (i : ι) :
    i ∈ bnd_fib φ σ ↔ ∃ h : i ∉ C, φ ⟨i, h⟩ = σ := by
  unfold bnd_fib
  simp

/-- The hypotheses of the decomposition at the root cluster `C` for one pair `(T, x)` and a slot
map `φ` with slot sites `pos` and slot members `M`: `(T, x)` is admissible with the root `ρ` at
`s` and the root cluster `C`; `φ` is constant along the edges of `T` outside `C`; a branch root
`c` attached to `u ∈ C` sits at the site of its slot, and `u` is a member of its slot; two branch
roots in one slot coincide. -/
def bnd_aux_td_hyp (L : ℕ) [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι] (τ : Sym2 ι → ℝ)
    (ρ : ι) (s : InfraSite L) (par : Option (InfraSite L)) (C : Finset ι) {S : Type}
    (pos : S → InfraSite L) (M : S → Finset ι) (φ : {i // i ∉ C} → S) (T : SimpleGraph ι)
    (x : ι → InfraSite L) : Prop :=
  T.IsTree ∧ x ρ = s ∧ bnd_clu L x T ρ = C ∧ bnd_adm L τ x T ρ par ∧
  (∀ a b (ha : a ∉ C) (hb : b ∉ C), T.Adj a b → φ ⟨a, ha⟩ = φ ⟨b, hb⟩) ∧
  (∀ u c (hc : c ∉ C), u ∈ C → T.Adj u c → u ∈ M (φ ⟨c, hc⟩) ∧ x c = pos (φ ⟨c, hc⟩)) ∧
  (∀ u c u' c' (hc : c ∉ C) (hc' : c' ∉ C), u ∈ C → u' ∈ C → T.Adj u c → T.Adj u' c' →
    φ ⟨c, hc⟩ = φ ⟨c', hc'⟩ → c = c')

/-- The data recorded at a slot with the labels `B`: nothing (`none`) for an empty slot;
otherwise the member the branch hangs from, the branch root, the branch tree and the branch
positions. -/
abbrev bnd_aux_td_dat (L : ℕ) {ι : Type} (B : Finset ι) : Type :=
  Option (ι × B × SimpleGraph B × (B → InfraSite L))

open Classical in
/-- The data of the pair `p = (T, x)` at the slot with the labels `B`: an edge `u - c` of `T`
from `u ∈ C` to `c ∈ B`, and the restrictions of `T` and `x` to `B` (`none` if there is no such
edge). -/
def bnd_aux_td_e (L : ℕ) {ι : Type} (C B : Finset ι) (p : SimpleGraph ι × (ι → InfraSite L)) :
    bnd_aux_td_dat L B :=
  if h : ∃ uc : ι × B, uc.1 ∈ C ∧ p.1.Adj uc.1 uc.2.1 then
    some (h.choose.1, h.choose.2, p.1.comap Subtype.val, fun i ↦ p.2 i) else none

/-- The possible data at a slot with the labels `B` and the members `M`. -/
def bnd_aux_td_D (L : ℕ) [NeZero L] {ι : Type} [DecidableEq ι] (B M : Finset ι) :
    Finset (bnd_aux_td_dat L B) :=
  if B = ∅ then {none} else
    (M ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))).map ⟨some, Option.some_injective _⟩

open Classical in
/-- The weight of the data at a slot at the site `t` of a cluster at `s`: `1` for an empty slot,
otherwise `z` (the bond to the branch) times the weight of the branch if it is an admissible tree
rooted at the site `t` with the phantom parent `s`. -/
def bnd_aux_td_g (L : ℕ) [NeZero L] (z : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Sym2 ι → ℝ) (s t : InfraSite L) (B : Finset ι) : bnd_aux_td_dat L B → ℝ
  | none => 1
  | some d => z * if d.2.2.1.IsTree ∧ d.2.2.2 d.2.1 = t ∧
      bnd_adm L (bnd_tauSub τ B) d.2.2.2 d.2.2.1 d.2.1 (some s) then
        ∏ e ∈ blockEq_expf_edges d.2.2.1, bnd_ew L z (e.map d.2.2.2) else 0

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Sym2 ι → ℝ} {ρ : ι}
  {s : InfraSite L} {par : Option (InfraSite L)} {C : Finset ι} {S : Type}
  {pos : S → InfraSite L} {M : S → Finset ι} {φ : {i // i ∉ C} → S} {T : SimpleGraph ι}
  {x : ι → InfraSite L}

/-- The slot weights are nonnegative. -/
theorem bnd_aux_td_g_nonneg {z : ℝ} (hz : 0 ≤ z) (τ : Sym2 ι → ℝ) (s t : InfraSite L)
    (B : Finset ι) (d : bnd_aux_td_dat L B) : 0 ≤ bnd_aux_td_g L z τ s t B d := by
  cases d with
  | none => simp [bnd_aux_td_g]
  | some d =>
    simp only [bnd_aux_td_g]
    split_ifs
    · exact mul_nonneg hz (Finset.prod_nonneg fun e _ ↦ bnd_ew_nonneg L hz _)
    · simp

/-- The members of the root cluster sit at `s`. -/
theorem bnd_aux_td_hyp_x (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) {i : ι} (hi : i ∈ C) :
    x i = s := by
  obtain ⟨-, hxs, hclu, -⟩ := H
  rw [← hclu, bnd_aux_td_mem_clu] at hi
  exact (bnd_stay_reach_eq L hi).symm.trans hxs

/-- The root lies in the root cluster. -/
theorem bnd_aux_td_hyp_root (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) : ρ ∈ C := by
  obtain ⟨-, -, hclu, -⟩ := H
  rw [← hclu, bnd_aux_td_mem_clu]

/-- A stay leaving the root cluster stays in it. -/
theorem bnd_aux_td_hyp_stay (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) {a b : ι}
    (ha : a ∈ C) (hab : T.Adj a b) (hx : x a = x b) : b ∈ C := by
  obtain ⟨-, -, hclu, -⟩ := H
  rw [← hclu, bnd_aux_td_mem_clu] at ha ⊢
  exact ha.trans (show (bnd_stay L x T).Adj a b from ⟨hab, hx⟩).reachable

/-- `T` restricted to the root cluster is connected. -/
theorem bnd_aux_td_hyp_inn (hτ : bnd_IsTie τ) (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) :
    ∀ a ∈ C, ∀ b ∈ C, (bnd_aux_td_inn T C).Reachable a b := by
  obtain ⟨hT, -, hclu, hadm, -⟩ := H
  subst hclu
  have hc := (bnd_clu_penrose L hτ hT hadm).1.connected
  intro a ha b hb
  exact (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map (⟨Subtype.val, fun {c d} h ↦ ⟨h, c.2, d.2⟩⟩ :
    T.comap (Subtype.val : bnd_clu L x T ρ → ι) →g bnd_aux_td_inn T (bnd_clu L x T ρ))

/-- An edge from the root cluster to a label outside it is a bond. -/
theorem bnd_aux_td_hyp_bond (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) {u c : ι}
    (hu : u ∈ C) (hc : c ∉ C) (huc : T.Adj u c) : x c ≠ x u ∧ s(x u, x c) ∈ infraEdges L := by
  have hne : x c ≠ x u := fun h ↦ hc (bnd_aux_td_hyp_stay H hu huc h.symm)
  exact ⟨hne, (H.2.2.2.1.1 u c huc).resolve_left (Ne.symm hne)⟩

/-- The slot map is constant along paths outside the root cluster. -/
theorem bnd_aux_td_hyp_phi_reach (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) {a b : ι}
    (hab : (bnd_aux_td_out T C).Reachable a b) (ha : a ∉ C) (hb : b ∉ C) :
    φ ⟨a, ha⟩ = φ ⟨b, hb⟩ := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | @cons a a' b h p ih => exact (H.2.2.2.2.1 a a' ha h.2.2 h.1).trans (ih h.2.2 hb)

variable [DecidableEq S]

/-- **A nonempty slot holds a branch**: it contains a branch root attached to the cluster. -/
theorem bnd_aux_td_hyp_exists (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) {σ : S} {i : ι}
    (hi : i ∈ bnd_fib φ σ) : ∃ u c, u ∈ C ∧ c ∈ bnd_fib φ σ ∧ T.Adj u c := by
  obtain ⟨hiC, hiσ⟩ := (bnd_aux_td_mem_fib φ σ i).mp hi
  obtain ⟨h1, h2, h3, h4⟩ := bnd_aux_td_rt_spec H.1.connected (bnd_aux_td_hyp_root H) hiC
  exact ⟨_, _, h1, (bnd_aux_td_mem_fib φ σ _).mpr
    ⟨h2, (bnd_aux_td_hyp_phi_reach H h4 hiC h2).symm.trans hiσ⟩, h3⟩

/-- **The slot of a branch root is one branch**: if `u - c` attaches `c` in the slot `σ`, the
slot consists of the labels joined to `c` outside `C`, its only edge to the rest is `c - u`, and
`u - c` is the only edge from `C` into the slot. -/
theorem bnd_aux_td_hyp_branch (hτ : bnd_IsTie τ) (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x)
    {σ : S} {u c : ι} (hu : u ∈ C) (hc : c ∈ bnd_fib φ σ) (huc : T.Adj u c) :
    (∀ j, j ∈ bnd_fib φ σ ↔ (bnd_aux_td_out T C).Reachable c j) ∧
      (∀ a b, T.Adj a b → a ∈ bnd_fib φ σ → b ∉ bnd_fib φ σ → a = c ∧ b = u) ∧
      (∀ u' c', u' ∈ C → c' ∈ bnd_fib φ σ → T.Adj u' c' → u' = u ∧ c' = c) := by
  obtain ⟨hcC, hcσ⟩ := (bnd_aux_td_mem_fib φ σ c).mp hc
  have hT := H.1
  have hinn := bnd_aux_td_hyp_inn hτ H
  have hρ := bnd_aux_td_hyp_root H
  have huniq : ∀ u' c', u' ∈ C → c' ∈ bnd_fib φ σ → T.Adj u' c' → u' = u ∧ c' = c := by
    intro u' c' hu' hc' huc'
    obtain ⟨hc'C, hc'σ⟩ := (bnd_aux_td_mem_fib φ σ c').mp hc'
    have h1 : c' = c := H.2.2.2.2.2.2 u' c' u c hc'C hcC hu' hu huc' huc (hc'σ.trans hcσ.symm)
    subst h1
    exact ⟨(bnd_aux_td_attach_unique hT.isAcyclic hinn hu' hc'C huc' hu huc
      (SimpleGraph.Reachable.refl _)).1, rfl⟩
  have hiff : ∀ j, j ∈ bnd_fib φ σ ↔ (bnd_aux_td_out T C).Reachable c j := by
    intro j
    constructor
    · intro hj
      obtain ⟨hjC, hjσ⟩ := (bnd_aux_td_mem_fib φ σ j).mp hj
      obtain ⟨h1, h2, h3, h4⟩ := bnd_aux_td_rt_spec hT.connected hρ hjC
      have h5 : (bnd_aux_td_rt T C j).2 ∈ bnd_fib φ σ := (bnd_aux_td_mem_fib φ σ _).mpr
        ⟨h2, (bnd_aux_td_hyp_phi_reach H h4 hjC h2).symm.trans hjσ⟩
      have h6 := (huniq _ _ h1 h5 h3).2
      rw [h6] at h4
      exact h4.symm
    · intro hj
      have hjC := bnd_aux_td_out_reach_notMem hj hcC
      exact (bnd_aux_td_mem_fib φ σ j).mpr
        ⟨hjC, (bnd_aux_td_hyp_phi_reach H hj hcC hjC).symm.trans hcσ⟩
  refine ⟨hiff, fun a b hab ha hb ↦ ?_, huniq⟩
  have haC := ((bnd_aux_td_mem_fib φ σ a).mp ha).1
  by_cases hbC : b ∈ C
  · have h := huniq b a hbC ha hab.symm
    exact ⟨h.2, h.1⟩
  · have h1 : (bnd_aux_td_out T C).Adj a b := ⟨hab, haC, hbC⟩
    exact absurd ((hiff b).mpr (((hiff a).mp ha).trans h1.reachable)) hb

omit [NeZero L] in
/-- The data of a slot without labels. -/
theorem bnd_aux_td_e_empty {B : Finset ι} (hB : B = ∅) (p : SimpleGraph ι × (ι → InfraSite L)) :
    bnd_aux_td_e L C B p = none := by
  unfold bnd_aux_td_e
  split_ifs with h
  · obtain ⟨uc, -⟩ := h
    exact absurd hB (Finset.ne_empty_of_mem uc.2.2)
  · rfl

/-- The data of an occupied slot: the attaching edge, the branch tree, the branch positions. -/
theorem bnd_aux_td_hyp_e (hτ : bnd_IsTie τ) (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x)
    {σ : S} {u c : ι} (hu : u ∈ C) (hc : c ∈ bnd_fib φ σ) (huc : T.Adj u c) :
    bnd_aux_td_e L C (bnd_fib φ σ) (T, x) =
      (some (u, ⟨c, hc⟩, T.comap Subtype.val, fun i ↦ x i) : bnd_aux_td_dat L (bnd_fib φ σ)) := by
  have huniq := (bnd_aux_td_hyp_branch hτ H hu hc huc).2.2
  unfold bnd_aux_td_e
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    obtain ⟨e1, e2⟩ := huniq _ _ h1 h.choose.2.2 h2
    have hch : h.choose = (u, ⟨c, hc⟩) := Prod.ext e1 (Subtype.ext e2)
    rw [hch]
  · exact (h ⟨(u, ⟨c, hc⟩), hu, huc⟩).elim

/-- **The weight factorises over the slots**: stays weigh `1`, and an occupied slot weighs `z`
(its attaching bond) times the weight of its branch, which is an admissible tree rooted at the
site of the slot with the phantom parent `s`. -/
theorem bnd_aux_td_hyp_weight [Fintype S] (hτ : bnd_IsTie τ)
    (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x) (z : ℝ) :
    ∏ e ∈ blockEq_expf_edges T, bnd_ew L z (e.map x) =
      ∏ σ, bnd_aux_td_g L z τ s (pos σ) (bnd_fib φ σ)
        (bnd_aux_td_e L C (bnd_fib φ σ) (T, x)) := by
  refine bnd_aux_td_prod_edges T C (fun σ ↦ bnd_fib φ σ) (fun e ↦ bnd_ew L z (e.map x)) _
    (fun i hi ↦ ⟨φ ⟨i, hi⟩, (bnd_aux_td_mem_fib φ _ i).mpr ⟨hi, rfl⟩⟩)
    (fun σ i hi ↦ ((bnd_aux_td_mem_fib φ σ i).mp hi).1) ?_ ?_ ?_ ?_
  · intro σ σ' i hi hi'
    obtain ⟨h1, h2⟩ := (bnd_aux_td_mem_fib φ σ i).mp hi
    obtain ⟨h1', h2'⟩ := (bnd_aux_td_mem_fib φ σ' i).mp hi'
    exact h2.symm.trans h2'
  · intro σ σ' a b hab ha hb
    obtain ⟨ha1, ha2⟩ := (bnd_aux_td_mem_fib φ σ a).mp ha
    obtain ⟨hb1, hb2⟩ := (bnd_aux_td_mem_fib φ σ' b).mp hb
    exact ha2.symm.trans ((H.2.2.2.2.1 a b ha1 hb1 hab).trans hb2)
  · intro a b hab ha hb
    have h : x a = x b := (bnd_aux_td_hyp_x H ha).trans (bnd_aux_td_hyp_x H hb).symm
    simp only [Sym2.map_mk, bnd_ew, Sym2.mk_isDiag_iff.mpr h, ↓reduceIte]
  · intro σ
    by_cases hB : bnd_fib φ σ = ∅
    · left
      refine ⟨hB, ?_⟩
      rw [bnd_aux_td_e_empty hB]
      rfl
    · right
      obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty hB
      obtain ⟨u, c, hu, hc, huc⟩ := bnd_aux_td_hyp_exists H hi
      obtain ⟨hiff, hexit, -⟩ := bnd_aux_td_hyp_branch hτ H hu hc huc
      obtain ⟨hcC, hσ⟩ := (bnd_aux_td_mem_fib φ σ c).mp hc
      have huB : u ∉ bnd_fib φ σ := fun h ↦ ((bnd_aux_td_mem_fib φ σ u).mp h).1 hu
      refine ⟨u, c, huB, hc, huc, hexit, ?_⟩
      rw [bnd_aux_td_hyp_e hτ H hu hc huc]
      have hconn := bnd_aux_td_comap_conn (fun _ _ h ↦ h.1 : bnd_aux_td_out T C ≤ T)
        (bnd_fib φ σ) hc (fun j hj ↦ (hiff j).mp hj)
        (fun a b hab ha ↦ (hiff b).mpr (((hiff a).mp ha).trans hab.reachable))
      have hbond := bnd_aux_td_hyp_bond H hu hcC huc
      obtain ⟨hTB, hadmB⟩ := bnd_adm_branch L H.1 H.2.2.2.1 (bnd_fib φ σ) hc huB huc.symm
        hbond.1 hconn
      rw [bnd_aux_td_hyp_x H hu] at hadmB
      have hpos : x c = pos σ := (H.2.2.2.2.2.1 u c hcC hu huc).2.trans (congrArg pos hσ)
      have hz : bnd_ew L z (s(u, c).map x) = z := by
        have hnd : ¬ s(x u, x c).IsDiag := fun h ↦ hbond.1 (Sym2.mk_isDiag_iff.mp h).symm
        rw [Sym2.map_mk]
        unfold bnd_ew
        simp only [hnd, hbond.2, ↓reduceIte]
      simp only [bnd_aux_td_g]
      split_ifs with hcond
      · rw [hz]
        congr 1
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [Sym2.map_map]
        rfl
      · exact absurd ⟨hTB, hpos, hadmB⟩ hcond

/-- **Injectivity, adjacency**: two pairs with the same restriction to the root cluster and the
same data at every slot have the same edges. -/
theorem bnd_aux_td_hyp_adj (hτ : bnd_IsTie τ) {T' : SimpleGraph ι} {x' : ι → InfraSite L}
    (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x)
    (H' : bnd_aux_td_hyp L τ ρ s par C pos M φ T' x')
    (h0 : T.comap (Subtype.val : C → ι) = T'.comap (Subtype.val : C → ι))
    (he : ∀ σ, bnd_aux_td_e L C (bnd_fib φ σ) (T, x) = bnd_aux_td_e L C (bnd_fib φ σ) (T', x'))
    {a b : ι} (hab : T.Adj a b) : T'.Adj a b := by
  have key : ∀ a b, T.Adj a b → a ∈ C → (hb : b ∉ C) → T'.Adj a b := by
    intro a b hab ha hb
    have hbσ : b ∈ bnd_fib φ (φ ⟨b, hb⟩) := (bnd_aux_td_mem_fib φ _ b).mpr ⟨hb, rfl⟩
    obtain ⟨u', c', hu', hc', huc'⟩ := bnd_aux_td_hyp_exists H' hbσ
    have h1 := he (φ ⟨b, hb⟩)
    rw [bnd_aux_td_hyp_e hτ H ha hbσ hab, bnd_aux_td_hyp_e hτ H' hu' hc' huc'] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h1
    rw [h1.1, h1.2.1]
    exact huc'
  by_cases ha : a ∈ C
  · by_cases hb : b ∈ C
    · have h1 : (T.comap (Subtype.val : C → ι)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      rw [h0] at h1
      exact h1
    · exact key a b hab ha hb
  · by_cases hb : b ∈ C
    · exact (key b a hab.symm hb ha).symm
    · have haσ : a ∈ bnd_fib φ (φ ⟨a, ha⟩) := (bnd_aux_td_mem_fib φ _ a).mpr ⟨ha, rfl⟩
      have hbσ : b ∈ bnd_fib φ (φ ⟨a, ha⟩) :=
        (bnd_aux_td_mem_fib φ _ b).mpr ⟨hb, (H.2.2.2.2.1 a b ha hb hab).symm⟩
      obtain ⟨u, c, hu, hc, huc⟩ := bnd_aux_td_hyp_exists H haσ
      obtain ⟨u', c', hu', hc', huc'⟩ := bnd_aux_td_hyp_exists H' haσ
      have h1 := he (φ ⟨a, ha⟩)
      rw [bnd_aux_td_hyp_e hτ H hu hc huc, bnd_aux_td_hyp_e hτ H' hu' hc' huc'] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      have h2 : (T.comap (Subtype.val : bnd_fib φ (φ ⟨a, ha⟩) → ι)).Adj ⟨a, haσ⟩ ⟨b, hbσ⟩ := hab
      rw [h1.2.2.1] at h2
      exact h2

/-- **Injectivity, positions**: two pairs with the same data at every slot have the same
positions (the members of the root cluster sit at `s`). -/
theorem bnd_aux_td_hyp_xeq (hτ : bnd_IsTie τ) {T' : SimpleGraph ι} {x' : ι → InfraSite L}
    (H : bnd_aux_td_hyp L τ ρ s par C pos M φ T x)
    (H' : bnd_aux_td_hyp L τ ρ s par C pos M φ T' x')
    (he : ∀ σ, bnd_aux_td_e L C (bnd_fib φ σ) (T, x) = bnd_aux_td_e L C (bnd_fib φ σ) (T', x')) :
    x = x' := by
  funext i
  by_cases hi : i ∈ C
  · exact (bnd_aux_td_hyp_x H hi).trans (bnd_aux_td_hyp_x H' hi).symm
  · have hiσ : i ∈ bnd_fib φ (φ ⟨i, hi⟩) := (bnd_aux_td_mem_fib φ _ i).mpr ⟨hi, rfl⟩
    obtain ⟨u, c, hu, hc, huc⟩ := bnd_aux_td_hyp_exists H hiσ
    obtain ⟨u', c', hu', hc', huc'⟩ := bnd_aux_td_hyp_exists H' hiσ
    have h1 := he (φ ⟨i, hi⟩)
    rw [bnd_aux_td_hyp_e hτ H hu hc huc, bnd_aux_td_hyp_e hτ H' hu' hc' huc'] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact congrFun h1.2.2.2 ⟨i, hiσ⟩

omit [DecidableEq S] in
/-- The sum of the slot weights over the possible data is the slot weight of the statements:
`1` for an empty slot, `|M| z Σ_{c ∈ B} cnt(B, c, t, some s)` otherwise. -/
theorem bnd_aux_td_sum_D (z : ℝ) (τ : Sym2 ι → ℝ) (s t : InfraSite L) (B M : Finset ι) :
    ∑ d ∈ bnd_aux_td_D L B M, bnd_aux_td_g L z τ s t B d =
      if B = ∅ then 1 else
        (M.card : ℝ) * z * ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s) := by
  unfold bnd_aux_td_D
  split_ifs with hB
  · simp [bnd_aux_td_g]
  · rw [Finset.sum_map, Finset.sum_product]
    simp only [Function.Embedding.coeFn_mk]
    have h1 : ∀ u : ι, ∑ y ∈ (Finset.univ : Finset B) ×ˢ ((Finset.univ : Finset (SimpleGraph B)) ×ˢ
        (Finset.univ : Finset (B → InfraSite L))), bnd_aux_td_g L z τ s t B (some (u, y)) =
        z * ∑ c : B, bnd_cnt L z B (bnd_tauSub τ B) c t (some s) := by
      intro u
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_product, bnd_cnt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T' _ ↦ ?_
      split_ifs with hT'
      · rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        simp only [bnd_aux_td_g]
        split_ifs <;> simp_all
      · rw [mul_zero]
        refine Finset.sum_eq_zero fun x' _ ↦ ?_
        simp only [bnd_aux_td_g]
        split_ifs with hh
        · exact absurd hh.1 hT'
        · rw [mul_zero]
    rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_const, nsmul_eq_mul, mul_assoc]

open Classical in
omit [Fintype ι] [DecidableEq S] in
/-- There are `(|C| - 1)!` Penrose trees on the root cluster (`bnd_penrose_count`). -/
theorem bnd_aux_td_pen_card (hτ : bnd_IsTie τ) (hC : C.Nonempty) :
    (Finset.univ.filter fun P : SimpleGraph C ↦
      P.IsTree ∧ p2K_heavy (bnd_tauSub τ C) P = ∅).card = (C.card - 1).factorial := by
  have : Nonempty C := hC.to_subtype
  rw [← Fintype.card_coe C]
  exact bnd_penrose_count (bnd_tauSub τ C) (hτ.sub C).2

open Classical in
/-- **The decomposition at a fixed root cluster and slot map.** The weighted count of the pairs
`(T, x)` in `A` (all satisfying `bnd_aux_td_hyp`) is at most `(|C| - 1)!` times the product of
the slot weights: `(T, x)` is determined by its Penrose tree on `C` and its data at the slots
(`bnd_aux_td_hyp_adj`, `bnd_aux_td_hyp_xeq`), and its weight is the product of the slot weights
(`bnd_aux_td_hyp_weight`). -/
theorem bnd_aux_td_core [Fintype S] {z : ℝ} (hz : 0 ≤ z) (hτ : bnd_IsTie τ) (hρC : ρ ∈ C)
    (A : Finset (SimpleGraph ι × (ι → InfraSite L)))
    (hA : ∀ p ∈ A, bnd_aux_td_hyp L τ ρ s par C pos M φ p.1 p.2) :
    ∑ p ∈ A, ∏ e ∈ blockEq_expf_edges p.1, bnd_ew L z (e.map p.2) ≤
      ((C.card - 1).factorial : ℝ) * ∏ σ, (if bnd_fib φ σ = ∅ then 1 else
        ((M σ).card : ℝ) * z * ∑ c : bnd_fib φ σ,
          bnd_cnt L z (bnd_fib φ σ) (bnd_tauSub τ (bnd_fib φ σ)) c (pos σ) (some s)) := by
  rw [← bnd_aux_td_pen_card hτ ⟨ρ, hρC⟩]
  have hsum : ∀ σ, ∑ d ∈ bnd_aux_td_D L (bnd_fib φ σ) (M σ),
      bnd_aux_td_g L z τ s (pos σ) (bnd_fib φ σ) d = (if bnd_fib φ σ = ∅ then 1 else
        ((M σ).card : ℝ) * z * ∑ c : bnd_fib φ σ,
          bnd_cnt L z (bnd_fib φ σ) (bnd_tauSub τ (bnd_fib φ σ)) c (pos σ) (some s)) :=
    fun σ ↦ bnd_aux_td_sum_D z τ s (pos σ) (bnd_fib φ σ) (M σ)
  simp only [← hsum]
  refine bnd_aux_td_inj_le (κ := fun σ ↦ bnd_aux_td_dat L (bnd_fib φ σ)) A _ _
    (fun σ ↦ bnd_aux_td_D L (bnd_fib φ σ) (M σ))
    (fun σ ↦ bnd_aux_td_g L z τ s (pos σ) (bnd_fib φ σ))
    (fun σ d ↦ bnd_aux_td_g_nonneg hz τ s (pos σ) _ d) (fun p ↦ p.1.comap Subtype.val)
    (fun σ p ↦ bnd_aux_td_e L C (bnd_fib φ σ) p) ?_ ?_ ?_ ?_
  · rintro ⟨T, x⟩ hp
    have H := hA _ hp
    obtain ⟨hT, -, hclu, hadm, -⟩ := H
    subst hclu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bnd_clu_penrose L hτ hT hadm⟩
  · rintro ⟨T, x⟩ hp σ
    have H := hA _ hp
    unfold bnd_aux_td_D
    split_ifs with hB
    · rw [bnd_aux_td_e_empty hB]
      exact Finset.mem_singleton_self _
    · obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty hB
      obtain ⟨u, c, hu, hc, huc⟩ := bnd_aux_td_hyp_exists H hi
      obtain ⟨hcC, hσ⟩ := (bnd_aux_td_mem_fib φ σ c).mp hc
      have hM : u ∈ M σ := hσ ▸ (H.2.2.2.2.2.1 u c hcC hu huc).1
      rw [bnd_aux_td_hyp_e hτ H hu hc huc]
      exact Finset.mem_map.mpr ⟨(u, ⟨c, hc⟩, T.comap Subtype.val, fun i ↦ x i),
        Finset.mem_product.mpr ⟨hM, by simp⟩, rfl⟩
  · rintro ⟨T, x⟩ hp ⟨T', x'⟩ hp' h0 he
    have H := hA _ hp
    have H' := hA _ hp'
    simp only at h0 he
    have hT : T = T' := by
      ext a b
      exact ⟨bnd_aux_td_hyp_adj hτ H H' h0 he, bnd_aux_td_hyp_adj hτ H' H h0.symm
        fun σ ↦ (he σ).symm⟩
    exact Prod.ext hT (bnd_aux_td_hyp_xeq hτ H H' he)
  · rintro ⟨T, x⟩ hp
    exact bnd_aux_td_hyp_weight hτ (hA _ hp) z

end core

/-! ### The slot maps -/

section slots

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Sym2 ι → ℝ} {ρ : ι}
  {s : InfraSite L} {par : Option (InfraSite L)} {C : Finset ι} {T : SimpleGraph ι}
  {x : ι → InfraSite L}

/-- An attaching edge of an admissible pair, from its root cluster `C` (at the site `s`) to a
label `c ∉ C`: `c` sits at a neighbouring site `t ≠ par` if `u = ρ` or `s` is odd. -/
theorem bnd_aux_td_attach_site (hxs : x ρ = s) (hclu : bnd_clu L x T ρ = C)
    (hadm : bnd_adm L τ x T ρ par) {u c : ι} (hu : u ∈ C) (hc : c ∉ C) (huc : T.Adj u c) :
    x u = s ∧ x c ≠ x u ∧ x c ∈ bnd_nbr L s ∧
      ((u = ρ ∨ ¬ bnd_even L s) → par ≠ some (x c)) := by
  have hρu : (bnd_stay L x T).Reachable ρ u := by rwa [← hclu, bnd_aux_td_mem_clu] at hu
  have hxu : x u = s := (bnd_stay_reach_eq L hρu).symm.trans hxs
  have hne : x c ≠ x u := by
    intro h
    refine hc ?_
    rw [← hclu, bnd_aux_td_mem_clu]
    exact hρu.trans (show (bnd_stay L x T).Adj u c from ⟨huc, h.symm⟩).reachable
  refine ⟨hxu, hne, ?_, fun hor hp ↦ ?_⟩
  · have h := (hadm.1 u c huc).resolve_left (Ne.symm hne)
    rw [hxu] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · refine hadm.2.2.2.2 (x c) hp u c hρu ?_ huc hne rfl
    rw [hxs]
    exact hor

/-- The site of the attaching root of a label outside the root cluster at an odd site is a slot
of `bnd_slotL s par`. -/
theorem bnd_aux_td_rt_slotL (hs : ¬ bnd_even L s) (hT : T.IsTree) (hxs : x ρ = s)
    (hclu : bnd_clu L x T ρ = C) (hadm : bnd_adm L τ x T ρ par) (i : ι) (hi : i ∉ C) :
    x (bnd_aux_td_rt T C i).2 ∈ bnd_slotL L s par := by
  have hρ : ρ ∈ C := by rw [← hclu, bnd_aux_td_mem_clu]
  obtain ⟨h1, h2, h3, -⟩ := bnd_aux_td_rt_spec hT.connected hρ hi
  obtain ⟨-, -, h5, h6⟩ := bnd_aux_td_attach_site hxs hclu hadm h1 h2 h3
  exact Finset.mem_filter.mpr ⟨h5, h6 (Or.inr hs)⟩

/-- The attaching member and the site of the attaching root of a label outside the root cluster
at an even site form a slot of `bnd_slotH C ρ s par`. -/
theorem bnd_aux_td_rt_slotH (hT : T.IsTree) (hxs : x ρ = s) (hclu : bnd_clu L x T ρ = C)
    (hadm : bnd_adm L τ x T ρ par) (i : ι) (hi : i ∉ C) :
    ((bnd_aux_td_rt T C i).1, x (bnd_aux_td_rt T C i).2) ∈ bnd_slotH L C ρ s par := by
  have hρ : ρ ∈ C := by rw [← hclu, bnd_aux_td_mem_clu]
  obtain ⟨h1, h2, h3, -⟩ := bnd_aux_td_rt_spec hT.connected hρ hi
  obtain ⟨-, -, h5, h6⟩ := bnd_aux_td_attach_site hxs hclu hadm h1 h2 h3
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h5⟩, fun h ↦ h6 (Or.inl h.1) h.2⟩

/-- The slot map at an odd root cluster: the site of the attaching root. -/
def bnd_aux_td_phiL (L : ℕ) [NeZero L] {ι : Type} (s : InfraSite L)
    (par : Option (InfraSite L)) (C : Finset ι) (T : SimpleGraph ι) (x : ι → InfraSite L)
    (h : ∀ i, i ∉ C → x (bnd_aux_td_rt T C i).2 ∈ bnd_slotL L s par) :
    {i // i ∉ C} → bnd_slotL L s par :=
  fun i ↦ ⟨x (bnd_aux_td_rt T C i.1).2, h i.1 i.2⟩

/-- The slot map at an even root cluster: the attaching member and the site of the attaching
root. -/
def bnd_aux_td_phiH (L : ℕ) [NeZero L] {ι : Type} [DecidableEq ι] (ρ : ι) (s : InfraSite L)
    (par : Option (InfraSite L)) (C : Finset ι) (T : SimpleGraph ι) (x : ι → InfraSite L)
    (h : ∀ i, i ∉ C → ((bnd_aux_td_rt T C i).1, x (bnd_aux_td_rt T C i).2) ∈
      bnd_slotH L C ρ s par) :
    {i // i ∉ C} → bnd_slotH L C ρ s par :=
  fun i ↦ ⟨((bnd_aux_td_rt T C i.1).1, x (bnd_aux_td_rt T C i.1).2), h i.1 i.2⟩

/-- The attaching pair of the root of a branch is its attaching edge; the attaching pair is
constant along the edges outside `C`. -/
theorem bnd_aux_td_rt_facts (hτ : bnd_IsTie τ) (hT : T.IsTree) (hclu : bnd_clu L x T ρ = C)
    (hadm : bnd_adm L τ x T ρ par) :
    (∀ a b, a ∉ C → b ∉ C → T.Adj a b → bnd_aux_td_rt T C a = bnd_aux_td_rt T C b) ∧
      (∀ u c, c ∉ C → u ∈ C → T.Adj u c → bnd_aux_td_rt T C c = (u, c)) := by
  have hρ : ρ ∈ C := by rw [← hclu, bnd_aux_td_mem_clu]
  have hinn : ∀ a ∈ C, ∀ b ∈ C, (bnd_aux_td_inn T C).Reachable a b := by
    subst hclu
    have hc := (bnd_clu_penrose L hτ hT hadm).1.connected
    intro a ha b hb
    exact (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map (⟨Subtype.val, fun {c d} h ↦ ⟨h, c.2, d.2⟩⟩ :
      T.comap (Subtype.val : bnd_clu L x T ρ → ι) →g bnd_aux_td_inn T (bnd_clu L x T ρ))
  refine ⟨fun a b ha hb hab ↦ ?_, fun u c hc hu huc ↦ ?_⟩
  · have h : (bnd_aux_td_out T C).Adj a b := ⟨hab, ha, hb⟩
    exact bnd_aux_td_rt_eq_of_reach hT hinn hρ ha h.reachable
  · exact bnd_aux_td_rt_eq hT hinn hc hu huc (SimpleGraph.Reachable.refl _)

/-- The hypotheses of the decomposition hold for the slot map at an odd root cluster (the slot
of a branch is the site of its root; (A2) separates the branches). -/
theorem bnd_aux_td_phiL_hyp (hτ : bnd_IsTie τ) (hs : ¬ bnd_even L s) (hT : T.IsTree)
    (hxs : x ρ = s) (hclu : bnd_clu L x T ρ = C) (hadm : bnd_adm L τ x T ρ par)
    (h : ∀ i, i ∉ C → x (bnd_aux_td_rt T C i).2 ∈ bnd_slotL L s par) :
    bnd_aux_td_hyp L τ ρ s par C (fun σ ↦ σ.1) (fun _ ↦ C) (bnd_aux_td_phiL L s par C T x h)
      T x := by
  obtain ⟨hrt1, hrt2⟩ := bnd_aux_td_rt_facts hτ hT hclu hadm
  refine ⟨hT, hxs, hclu, hadm, fun a b ha hb hab ↦ ?_, fun u c hc hu huc ↦ ?_,
    fun u c u' c' hc hc' hu hu' huc huc' hφ ↦ ?_⟩
  · exact Subtype.ext (by simp only [bnd_aux_td_phiL, hrt1 a b ha hb hab])
  · exact ⟨hu, by simp only [bnd_aux_td_phiL, hrt2 u c hc hu huc]⟩
  · have hx : x c = x c' := by
      have h1 := congrArg Subtype.val hφ
      simp only [bnd_aux_td_phiL, hrt2 u c hc hu huc, hrt2 u' c' hc' hu' huc'] at h1
      exact h1
    by_contra hne
    obtain ⟨hxu, hcu, -, -⟩ := bnd_aux_td_attach_site hxs hclu hadm hu hc huc
    obtain ⟨-, hcu', -, -⟩ := bnd_aux_td_attach_site hxs hclu hadm hu' hc' huc'
    have hρu : (bnd_stay L x T).Reachable ρ u := by rwa [← hclu, bnd_aux_td_mem_clu] at hu
    have hρu' : (bnd_stay L x T).Reachable ρ u' := by rwa [← hclu, bnd_aux_td_mem_clu] at hu'
    exact hadm.2.2.1 u u' c c' (hρu.symm.trans hρu') (by rw [hxu]; exact hs) huc huc' hne hcu
      hcu' hx

/-- The hypotheses of the decomposition hold for the slot map at an even root cluster (the slot
of a branch is its member and the site of its root; (A1) separates the branches). -/
theorem bnd_aux_td_phiH_hyp (hτ : bnd_IsTie τ) (hT : T.IsTree) (hxs : x ρ = s)
    (hclu : bnd_clu L x T ρ = C) (hadm : bnd_adm L τ x T ρ par)
    (h : ∀ i, i ∉ C → ((bnd_aux_td_rt T C i).1, x (bnd_aux_td_rt T C i).2) ∈
      bnd_slotH L C ρ s par) :
    bnd_aux_td_hyp L τ ρ s par C (fun σ ↦ σ.1.2) (fun σ ↦ {σ.1.1})
      (bnd_aux_td_phiH L ρ s par C T x h) T x := by
  obtain ⟨hrt1, hrt2⟩ := bnd_aux_td_rt_facts hτ hT hclu hadm
  refine ⟨hT, hxs, hclu, hadm, fun a b ha hb hab ↦ ?_, fun u c hc hu huc ↦ ?_,
    fun u c u' c' hc hc' hu hu' huc huc' hφ ↦ ?_⟩
  · exact Subtype.ext (by simp only [bnd_aux_td_phiH, hrt1 a b ha hb hab])
  · simp only [bnd_aux_td_phiH, hrt2 u c hc hu huc, Finset.mem_singleton, and_self]
  · have h1 := congrArg Subtype.val hφ
    simp only [bnd_aux_td_phiH, hrt2 u c hc hu huc, hrt2 u' c' hc' hu' huc',
      Prod.mk.injEq] at h1
    obtain ⟨huu, hx⟩ := h1
    subst huu
    by_contra hne
    obtain ⟨-, hcu, -, -⟩ := bnd_aux_td_attach_site hxs hclu hadm hu hc huc
    obtain ⟨-, hcu', -, -⟩ := bnd_aux_td_attach_site hxs hclu hadm hu hc' huc'
    exact hadm.2.1 u c c' huc huc' hne hcu hcu' hx

end slots

open Classical in
/-- **Decomposition at an odd root cluster.** For the root `ρ` at an odd site `s`:
`cnt(ι, ρ, s, par) ≤ Σ_{C ∋ ρ} (|C| - 1)! Σ_{φ : ι ∖ C → slots} Π_σ fibL(|C|, s, σ, φ⁻¹ σ)`,
with the slots `bnd_slotL s par` (the directions of the branches; two branches of an odd cluster
never share a direction (A2), and none points to the parent (P)). -/
theorem bnd_cnt_decomp_odd (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {z : ℝ} (hz : 0 ≤ z)
    (ι : Type) [Fintype ι] [DecidableEq ι] (τ : Sym2 ι → ℝ) (hτ : bnd_IsTie τ) (ρ : ι)
    (s : InfraSite L) (hs : ¬ bnd_even L s) (par : Option (InfraSite L)) :
    bnd_cnt L z ι τ ρ s par ≤ ∑ C : Finset ι with ρ ∈ C, ((C.card - 1).factorial : ℝ) *
      ∑ φ : {i // i ∉ C} → bnd_slotL L s par,
        ∏ σ, bnd_fibL L z τ C.card s σ.1 (bnd_fib φ σ) := by
  have _ := hL
  have _ := hLe
  have hW : bnd_cnt L z ι τ ρ s par = ∑ p ∈ ((Finset.univ.filter fun T : SimpleGraph ι ↦
      T.IsTree) ×ˢ (Finset.univ.filter fun x : ι → InfraSite L ↦ x ρ = s)).filter
        (fun p ↦ bnd_adm L τ p.2 p.1 ρ par),
      ∏ e ∈ blockEq_expf_edges p.1, bnd_ew L z (e.map p.2) := by
    unfold bnd_cnt
    rw [Finset.sum_filter (fun p : SimpleGraph ι × (ι → InfraSite L) ↦ bnd_adm L τ p.2 p.1 ρ par),
      Finset.sum_product]
  rw [hW, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter fun C : Finset ι ↦ ρ ∈ C)
    (g := fun p ↦ bnd_clu L p.2 p.1 ρ) (fun p _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (bnd_aux_td_mem_clu L).mpr (SimpleGraph.Reachable.refl _)⟩)]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hρC := (Finset.mem_filter.mp hC).2
  set A := (((Finset.univ.filter fun T : SimpleGraph ι ↦ T.IsTree) ×ˢ
    (Finset.univ.filter fun x : ι → InfraSite L ↦ x ρ = s)).filter
      (fun p ↦ bnd_adm L τ p.2 p.1 ρ par)).filter (fun p ↦ bnd_clu L p.2 p.1 ρ = C) with hA
  have hgood : ∀ p ∈ A, p.1.IsTree ∧ p.2 ρ = s ∧ bnd_clu L p.2 p.1 ρ = C ∧
      bnd_adm L τ p.2 p.1 ρ par := by
    intro p hp
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.2, hp.1.2⟩
  have hmem : ∀ q : A, ∀ i, i ∉ C → q.1.2 (bnd_aux_td_rt q.1.1 C i).2 ∈ bnd_slotL L s par :=
    fun q i hi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hgood q.1 q.2
      exact bnd_aux_td_rt_slotL hs h1 h2 h3 h4 i hi
  set Φ : A → ({i // i ∉ C} → bnd_slotL L s par) := fun q ↦
    bnd_aux_td_phiL L s par C q.1.1 q.1.2 (hmem q) with hΦ
  rw [← Finset.sum_attach A, ← Finset.sum_fiberwise A.attach Φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun φ _ ↦ ?_
  have h := bnd_aux_td_core (s := s) (par := par) (pos := fun σ ↦ σ.1) (M := fun _ ↦ C)
    (φ := φ) hz hτ hρC
    ((A.attach.filter fun q ↦ Φ q = φ).map (Function.Embedding.subtype _)) ?_
  · rw [Finset.sum_map] at h
    exact h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have hqφ := (Finset.mem_filter.mp hq).2
    obtain ⟨h1, h2, h3, h4⟩ := hgood q.1 q.2
    rw [← hqφ]
    exact bnd_aux_td_phiL_hyp hτ hs h1 h2 h3 h4 (hmem q)

open Classical in
/-- **Decomposition at an even root cluster.** For the root `ρ` at an even site `s`:
`cnt(ι, ρ, s, par) ≤ Σ_{C ∋ ρ} (|C| - 1)! Σ_{φ : ι ∖ C → slots} Π_σ fibH(s, σ, φ⁻¹ σ)`,
with the slots `bnd_slotH C ρ s par` (member, direction): two branches at one member never share
a direction (A1), and none at the root points to the parent (P). -/
theorem bnd_cnt_decomp_even (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {z : ℝ}
    (hz : 0 ≤ z) (ι : Type) [Fintype ι] [DecidableEq ι] (τ : Sym2 ι → ℝ) (hτ : bnd_IsTie τ)
    (ρ : ι) (s : InfraSite L) (hs : bnd_even L s) (par : Option (InfraSite L)) :
    bnd_cnt L z ι τ ρ s par ≤ ∑ C : Finset ι with ρ ∈ C, ((C.card - 1).factorial : ℝ) *
      ∑ φ : {i // i ∉ C} → bnd_slotH L C ρ s par,
        ∏ σ, bnd_fibH L z τ s σ.1.2 (bnd_fib φ σ) := by
  have _ := hs
  have _ := hL
  have _ := hLe
  have hW : bnd_cnt L z ι τ ρ s par = ∑ p ∈ ((Finset.univ.filter fun T : SimpleGraph ι ↦
      T.IsTree) ×ˢ (Finset.univ.filter fun x : ι → InfraSite L ↦ x ρ = s)).filter
        (fun p ↦ bnd_adm L τ p.2 p.1 ρ par),
      ∏ e ∈ blockEq_expf_edges p.1, bnd_ew L z (e.map p.2) := by
    unfold bnd_cnt
    rw [Finset.sum_filter (fun p : SimpleGraph ι × (ι → InfraSite L) ↦ bnd_adm L τ p.2 p.1 ρ par),
      Finset.sum_product]
  rw [hW, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter fun C : Finset ι ↦ ρ ∈ C)
    (g := fun p ↦ bnd_clu L p.2 p.1 ρ) (fun p _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (bnd_aux_td_mem_clu L).mpr (SimpleGraph.Reachable.refl _)⟩)]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hρC := (Finset.mem_filter.mp hC).2
  set A := (((Finset.univ.filter fun T : SimpleGraph ι ↦ T.IsTree) ×ˢ
    (Finset.univ.filter fun x : ι → InfraSite L ↦ x ρ = s)).filter
      (fun p ↦ bnd_adm L τ p.2 p.1 ρ par)).filter (fun p ↦ bnd_clu L p.2 p.1 ρ = C) with hA
  have hgood : ∀ p ∈ A, p.1.IsTree ∧ p.2 ρ = s ∧ bnd_clu L p.2 p.1 ρ = C ∧
      bnd_adm L τ p.2 p.1 ρ par := by
    intro p hp
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.2, hp.1.2⟩
  have hmem : ∀ q : A, ∀ i, i ∉ C → ((bnd_aux_td_rt q.1.1 C i).1,
      q.1.2 (bnd_aux_td_rt q.1.1 C i).2) ∈ bnd_slotH L C ρ s par :=
    fun q i hi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hgood q.1 q.2
      exact bnd_aux_td_rt_slotH h1 h2 h3 h4 i hi
  set Φ : A → ({i // i ∉ C} → bnd_slotH L C ρ s par) := fun q ↦
    bnd_aux_td_phiH L ρ s par C q.1.1 q.1.2 (hmem q) with hΦ
  rw [← Finset.sum_attach A, ← Finset.sum_fiberwise A.attach Φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun φ _ ↦ ?_
  have h := bnd_aux_td_core (s := s) (par := par) (pos := fun σ ↦ σ.1.2)
    (M := fun σ ↦ {σ.1.1}) (φ := φ) hz hτ hρC
    ((A.attach.filter fun q ↦ Φ q = φ).map (Function.Embedding.subtype _)) ?_
  · rw [Finset.sum_map] at h
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h
    exact h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have hqφ := (Finset.mem_filter.mp hq).2
    obtain ⟨h1, h2, h3, h4⟩ := hgood q.1 q.2
    rw [← hqφ]
    exact bnd_aux_td_phiH_hyp hτ h1 h2 h3 h4 (hmem q)

end

end Ising3D
