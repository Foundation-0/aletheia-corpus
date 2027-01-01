import Boundary.Bridge
import UniversalDet.LimitHartogs

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Limit.Packing
variable {K L : Z}
variable {α : Type} {f g r : (α → Z) → Z}

/-- Evaluated graphs. A raw name F can always be replaced on A by
graphOn A (ev F), without changing any value. -/
def Injects (A B F : Z) :=
  (∀ x ∈ A, ev F x ∈ B) ∧ ∀ x ∈ A, ∀ y ∈ A, ev F x = ev F y → x = y

def Emb (D A B : Z) := ∃ F ∈ D, Injects A B F

theorem emb_of_fn (m : ModelsZF D) (ha : A ∈ D) {q : Z → Z} (hq : Fn D q)
    (maps : ∀ x ∈ A, q x ∈ B) (inj : ∀ x ∈ A, ∀ y ∈ A, q x = q y → x = y) :
    Emb D A B := by
  refine ⟨graphOn A q,graph_mem m ha hq,?_,?_⟩
  · intro x hx
    rw [ev_graph hx]
    exact maps x hx
  · intro x hx y hy e
    rw [ev_graph hx,ev_graph hy] at e
    exact inj x hx y hy e

theorem Emb.down (h : Emb D A B) (s : X ⊆ A) : Emb D X B := by
  obtain ⟨F,hf,k,t⟩ := h
  exact ⟨F,hf,fun _ a => k _ (s a),fun _ a _ b => t _ (s a) _ (s b)⟩

theorem singleton_union {p : Z → Prop} (a : x ∈ A) (h : ∀ y ∈ A, p y ↔ y = x) :
    ⋃₀ (A.sep p) = x := by
  ext z
  rw [mem_sUnion]
  exact ⟨fun ⟨y,t,e⟩ => (h y (mem_sep.mp t).1).mp (mem_sep.mp t).2 ▸ e,
    fun e => ⟨_,mem_sep.mpr ⟨a,(h x a).mpr rfl⟩,e⟩⟩

theorem Emb.lists (h : Emb D A B) (m : ModelsZF D) (ha : A ∈ D) (hb : B ∈ D) :
    Lists D B A := by
  obtain ⟨F,hf,k,t⟩ := h
  let q := fun y : Z => ⋃₀ (A.sep fun x => ev F x = y)
  refine ⟨graphOn B q,graph_mem m hb (by unfold q; model),?_,?_⟩
  · exact fun _ _ _ u v => (pair_graphOn.mp u).2.trans (pair_graphOn.mp v).2.symm
  · intro x a
    refine ⟨_,k _ a,pair_graphOn.mpr ⟨k _ a,?_⟩⟩
    exact (singleton_union a (fun y b => ⟨t y b x a,by rintro rfl; rfl⟩)).symm

def Hart (D X K : Z) :=
  K.IsOrdinal ∧ ¬ Emb D K X ∧ ∀ i ∈ K, Emb D i X

theorem hart_exists (m : ModelsZF D) (hx : X ∈ D) : ∃ K ∈ D, Hart D X K := by
  obtain ⟨b,hb,k⟩ := larger m hx
  obtain ⟨K,⟨hk,ok,no⟩,least⟩ := ZFSet.mem_wf.has_min
    {a : Z | a ∈ D ∧ a.IsOrdinal ∧ ¬ Emb D a X}
    ⟨_,hb,isOrdinal_toZFSet _,fun h => k (h.lists m hb hx)⟩
  exact ⟨K,hk,ok,no,fun i a => Classical.byContradiction
    fun bad => least i ⟨m.trans _ hk a,ok.mem a,bad⟩ a⟩

theorem Hart.unique (a : Hart D X K) (b : Hart D X L) : K = L := by
  rcases a.1.mem_trichotomous b.1 with k|k|k
  · exact (a.2.1 (b.2.2 _ k)).elim
  · exact k
  · exact (b.2.1 (a.2.2 _ k)).elim

open Classical in
def hart (D X : Z) : Z :=
  if h : ∃ K ∈ D, Hart D X K then h.choose else ∅

theorem hart_spec (m : ModelsZF D) (hx : X ∈ D) :
    hart D X ∈ D ∧ Hart D X (hart D X) := by
  have a := hart_exists m hx
  unfold hart
  rw [dite_eq_left a]
  exact a.choose_spec

theorem Rel.ord (m : ModelsZF D) (h : Tm D f) :
    Rel D (fun v => (f v).IsOrdinal) := by
  have p : Rel D (fun v => Listing.OrdinalTest (f v)) := by
    unfold Listing.OrdinalTest
    apply Rel.ball m h
    apply Rel.ball m (Tm.var none)
    apply Rel.conj
    · exact (Tm.var none).mem ((h.lift some).lift some)
    · model
  exact p.iff_of fun _ _ => Listing.ordinal_iff

theorem Rel.func (m : ModelsZF D) (a : Tm D f) (b : Tm D g) (h : Tm D r) :
    Rel D (fun v => IsFunc (f v) (g v) (r v)) := by
  have t : Rel D (fun v : (Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by
    obtain ⟨φ,k⟩ := Expressible.mapping (0 : Fin 3) 1 2
    refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,rename Sum.inl φ,?_⟩
    intro v hv
    rw [Holds,sat_rename]
    exact k _ m.trans _ v hv
  apply a.subst (P := fun v i => IsFunc i (g v) (r v))
  apply (b.lift some).subst (P := fun v j => IsFunc (v none) j (r (v ∘ some)))
  apply ((h.lift some).lift some).subst (P := fun v x => IsFunc (v (some none)) (v none) x)
  exact t.lift ![some (some none),some none,none]

theorem Tm.hartogs [Fintype α] (m : ModelsZF D) (h : Tm D f) :
    Tm D (fun v => hart D (f v)) := by
  have p : Rel D (fun v : Option Unit → Z => Hart D (v (some ())) (v none)) := by
    unfold Hart Emb Injects
    apply Rel.conj (Rel.ord m (Tm.var none))
    model
  refine ⟨fun _ hv => (hart_spec m (h.closed _ hv)).1,?_⟩
  apply (h.lift some).subst (P := fun v : Option α → Z => fun x => v none = hart D x)
  apply (p.lift (β := Option (Option α)) (Option.elim · (some none) (fun _ => none))).iff_of
  intro v hv
  have t := (hart_spec m (hv none)).2
  exact ⟨fun a => Hart.unique a t,fun e => e.symm ▸ t⟩

macro "zf" : tactic =>
  `(tactic| repeat' first
    | apply Rel.ord; assumption
    | apply Rel.func; assumption
    | apply Tm.hartogs; assumption
    | apply Tm.power; assumption
    | modelStep)


end
end UniversalDet.Boundary

