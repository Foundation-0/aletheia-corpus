import Foundations.TowerEvent

/-! Representatives of the generic ultrapower and evaluation on common
samples. A representative is a genuine function graph in M, on a
single support below the height. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

structure Rep (M : Z) (κ : Ord) where
  X : Z
  F : Z
  small : X ∈ rankIn M κ
  member : F ∈ M
  unique : UniqueValues F
  total : ∀ a ∈ CountableIn M X, ∃ x, pair a x ∈ F

def Reads (M t a x : Z) :=
  ∃ X ∈ M, ∃ F ∈ M, t = pair X F ∧ ∃ b ∈ M, Restricts X a b ∧ pair b x ∈ F

theorem reads_code (t a x : ι) : Expressible (fun W v => Reads W (v t) (v a) (v x)) := by
  unfold Reads Restricts
  firstOrder

namespace Rep
variable (f : Rep M κ)

def code := pair f.X f.F

theorem code_mem (m : ModelsZF M) : f.code ∈ M := m.ordered (low f.small) f.member

theorem code_inj {f h : Rep M κ} (e : f.code = h.code) : f = h := by
  cases f
  cases h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  rfl

def lookup (a : Z) : Z := by
  classical
  exact if h : ∃ x, pair a x ∈ f.F then h.choose else ∅

def get (a : Z) := f.lookup (a ∩ f.X)

theorem from_graph (e : pair (a ∩ f.X) x ∈ f.F) : f.get a = x := by
  have h := Exists.intro (p := fun y => pair (a ∩ f.X) y ∈ f.F) x e
  rw [get,lookup,dite_eq_left h]
  exact f.unique h.choose_spec e

theorem entry (m : ModelsZF M) (ha : a ∈ CountableIn M Y) :
    pair (a ∩ f.X) (f.get a) ∈ f.F := by
  obtain ⟨x,e⟩ := f.total _ (trace_count m ha (low f.small))
  rwa [f.from_graph e]

theorem get_mem (m : ModelsZF M) (ha : a ∈ CountableIn M Y) : f.get a ∈ M :=
  snd_in m.trans (m.trans _ f.member (f.entry m ha))

theorem reads (m : ModelsZF M) (ha : a ∈ CountableIn M Y) : Reads M f.code a x ↔ f.get a = x := by
  constructor
  · rintro ⟨X,_,F,_,e,b,_,t,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [t.unique trace] at k
    exact f.from_graph k
  rintro rfl
  exact ⟨_,low f.small,_,f.member,rfl,_,(countable_parts (trace_count m ha (low f.small))).1,
    trace,f.entry m ha⟩

theorem restrict (k : f.X ⊆ U) (a : Z) : f.get (a ∩ U) = f.get a := by
  unfold get
  simp only [trace_trace k]

def constant (m : ModelsZF M) (sk : SupercompactIn M κ) (hx : x ∈ M) : Rep M κ where
  X := ∅
  F := prod (CountableIn M ∅) {x}
  small := (Magidor.cut m sk).empty
  member := m.product (countable_in m m.empty) (single m hx)
  unique := fun {_ _ _} h k => (mem_singleton.mp (pair_mem_prod.mp h).2).trans
    (mem_singleton.mp (pair_mem_prod.mp k).2).symm
  total := fun _ h => ⟨_,pair_mem_prod.mpr ⟨h,mem_singleton.mpr rfl⟩⟩

theorem get_const (m : ModelsZF M) (sk : SupercompactIn M κ) (hx : x ∈ M)
    (ha : a ∈ CountableIn M Y) : (constant m sk hx).get a = x :=
  mem_singleton.mp (pair_mem_prod.mp ((constant m sk hx).entry m ha)).2

def seed (m : ModelsZF M) (hx : X ∈ rankIn M κ) : Rep M κ where
  X := X
  F := filterPairs (prod (CountableIn M X) (CountableIn M X)) fun x y => x = y
  small := hx
  member := have v := countable_in m (low hx)
            m.filter (m.product v v) _ (fun _ : Fin 1 => X) (fun _ => low hx)
              (.eq (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  unique := fun {_ _ _} h k => (pair_filterPairs.mp h).2.symm.trans (pair_filterPairs.mp k).2
  total := fun _ h => ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,h⟩,rfl⟩⟩

theorem get_seed (m : ModelsZF M) (hx : X ∈ rankIn M κ)
    (ha : a ∈ CountableIn M Y) : (seed m hx).get a = a ∩ X :=
  (pair_filterPairs.mp ((seed m hx).entry m ha)).2.symm

end Rep
end
end UniversalDet.Foundations.Tower
