import Erdos1183.TreeArity
import Erdos1183.TreeSpawn

/-! The primitive catalogue uses the actual sites of each request,
the slow keys it reads and a finite short description. A fixed node
stores its old set of translates as part of its address. -/

namespace Erdos1183.Tree
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {β κ Ω ι γ : Type*}

structure Catalogue (β κ Ω ι : Type*) where
  tests : Address → Finset β
  kind : β → κ
  types : ℕ → Finset κ
  grows : Monotone types
  sites : β → Finset ℕ
  reads : β → Finset ι
  event : β → Set Ω
  inside : ∀ v, ∀ x ∈ tests v, sites x ⊆ v.region
  listed : ∀ v, ∀ x ∈ tests v, kind x ∈ types v.n

namespace Catalogue
variable (C : Catalogue β κ Ω ι) {B : ℕ} {F : Profile B}
    {u v : Address} {x y : β} {n : ℕ}

def holds (v : Address) (x : β) := C.sites x ⊆ v.region ∧ C.kind x ∈ C.types v.n

noncomputable def system (F : Profile B) : Words.System Address β κ Ω where
  primitive := C.tests
  direct := fun v => (children F v).biUnion C.tests
  children := children F
  arity := fun v => arity F v.n
  kind := C.kind
  kinds := fun v => C.types v.n
  within := C.holds
  sep := fun x y => Disjoint (C.reads x) (C.reads y)
  event := C.event
  reach := fun v x hx => ⟨C.inside v x hx,C.listed v x hx⟩
  type_ok := fun _ _ h => h.2

theorem within (hu : u.n ≤ v.n) (hh : u.region ⊆ v.region)
    (hx : C.holds u x) : C.holds v x :=
  ⟨hx.1.trans hh,C.grows hu hx.2⟩

theorem direct (h : u ∈ children F v) : C.tests u ⊆ (C.system F).direct v :=
  fun _ hx => mem_biUnion.mpr ⟨u,h,hx⟩

variable [DecidableEq γ] {key : ℕ → γ}

/-- The keys for projected separation may depend on the parent scale.
The same projection must be used across the candidate children. -/
def Projects (n : ℕ) (key : ℕ → γ) : Prop :=
  ∀ x y, C.kind x ∈ C.types n → C.kind y ∈ C.types n →
    Disjoint ((C.sites x).image key) ((C.sites y).image key) →
    Disjoint (C.reads x) (C.reads y)

theorem projects_of_map (f : ι → γ)
    (hf : ∀ x, C.kind x ∈ C.types n → (C.reads x).image f ⊆ (C.sites x).image key) :
    C.Projects n key := by
  intro x y hx hy hd
  exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd
    (hf x hx (mem_image_of_mem _ ha)) (hf y hy (mem_image_of_mem _ hb))

theorem separated (h : C.Projects n key) (hu : u.n ≤ n) (hv : v.n ≤ n)
    (hd : Disjoint (u.region.image key) (v.region.image key))
    (hx : C.holds u x) (hy : C.holds v y) : Disjoint (C.reads x) (C.reads y) :=
  h x y (C.grows hu hx.2) (C.grows hv hy.2)
    (hd.mono (image_mono _ hx.1) (image_mono _ hy.1))

end Catalogue
end Erdos1183.Tree

