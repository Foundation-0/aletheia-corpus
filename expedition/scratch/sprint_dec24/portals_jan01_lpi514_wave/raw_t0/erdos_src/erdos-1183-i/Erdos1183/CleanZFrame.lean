import Erdos1183.CleanZGrid

/-!
The only independent prior entries used for a supermask shortage
are the fair signs of its band, outside the earlier site's inventory.
Both the original base word and target can read any disjoint entries.
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Law Schedule
open scoped Classical
noncomputable section

variable {Ω W M ι τ A : Type*} {κ : ι → Type*} {J : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq M] [DecidableEq W]
  {v : Grid Ω τ W M ι κ J} {k : W} {h l : List τ} {j : τ}

def active (v : Grid Ω τ W M ι κ J) (k : W) (j : τ) :=
  k ∈ univ.image (v.gate j).key

def present (v : Grid Ω τ W M ι κ J) (k : W) (h : List τ) :=
  ∀ j ∈ h, v.active k j

structure Frame (v : Grid Ω τ W M ι κ J) (h : List τ) (p : Bank A)
    (decode : (A → Bool) → Ω) where
  scope : τ → Finset A
  ext : τ → Finset A
  base : ∀ j, (A → Bool) → Word (v.gate j).size
  sign : ∀ j, Fin (v.gate j).size → A
  reads : ∀ j ∈ h, Reads (scope j) (fun x =>
    ((v.gate j).word (decode x),(v.gate j).target (decode x)))
  word : ∀ j ∈ h, ∀ x, (v.gate j).word (decode x) =
    flip (base j x) (draw (sign j) x)
  base_reads : ∀ j ∈ h, Reads (ext j) (base j)
  target : ∀ j ∈ h, Reads (ext j) ((v.gate j).target ∘ decode)
  private_sign : ∀ j ∈ h, ∀ i, sign j i ∉ ext j
  fair : ∀ j ∈ h, ∀ i, (p (sign j i)).1 = 1/2
  same : ∀ j ∈ h, ∀ i m, sign j i = sign j m →
    (v.gate j).main i = (v.gate j).main m
  named : ∀ j ∈ h, ∀ m ∈ h, ∀ i, sign j i ∈ scope m →
    (v.gate j).main i ∈ v.names m (v.gate j).height

namespace Frame
variable {p : Bank A} {decode : (A → Bool) → Ω} (a : v.Frame h p decode)
  [DecidableEq A]

def signs (l : List τ) (j : τ) : Fresh (v.gate j).size A :=
  ⟨a.sign j,v.stale l j⟩

def prior (l : List τ) := priorScope (fun _ j => a.scope j) l

omit [DecidableEq W] [DecidableEq A] in
theorem valid (ho : Occurs h l j) (hf : v.fresh l j) : (a.signs l j).Valid p 2 := by
  refine ⟨hf.2,?_,fun i _ => a.fair _ ho.member i⟩
  exact fun i _ m _ hn he => hn (hf.1 (a.same j ho.member i m he))

omit [DecidableEq W] in
theorem separate (ho : Occurs h l j) :
    Disjoint (a.ext j) (a.signs l j).scope ∧ Disjoint (a.prior l) (a.signs l j).scope := by
  constructor
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact a.private_sign _ ho.member _ hx
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨r,m,hm,he⟩ := prior_occurs hx
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,Schedule.named
    (S := fun d => v.names d (v.gate j).height)
    ⟨m,hm.member,a.named _ ho.member _ (ho.before hm).member _ he⟩⟩)

end Frame
end
end Erdos1183.Near.Opening.Grid
