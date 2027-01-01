import Erdos1183.WorldOwner
import Erdos1183.WorldOverlap

/-! Old masks are charged at selected physical sites only.
A common occurrence list determines their original heights. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}

def FeesAt (P : World) (i : ℕ) : Prop :=
  ∀ t ≥ i, (budget t:ℝ) ≤ (budget i:ℝ)*2^(1+(t-i)/64)

theorem current_fees : ∀ᶠ B in atTop, ∀ (P : World), P.B = B →
    ∀ i > B, P.FeesAt i := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 Growth.late
  filter_upwards [eventually_ge_atTop k] with B h
  intro P _ i hi t ht
  exact_mod_cast hk i (h.trans hi.le) t ht

structure Allocation (C : Y → Circuit P S L J ι) (p : Y → Bank ι)
    (t : ℕ) (O : ℕ → ℕ) (a : Register ℕ Y) : Prop where
  stop : a.stop = t
  origins : a.origin = O
  starts : a.startOf = epoch P.B
  scale : a.A = fun u => (budget u:ℝ)
  hit : ∀ y u, P.Spans L J u → ∀ x : S, (C y).allowed u (P.phase.key S u 0 x) →
    y ∈ a.hit x.val u
  price : ∀ y u, P.Spans L J u → ∀ x : S,
    (∏ k ∈ (C y).residual u (P.phase.key S u 0 x), (p y k).1) ≤ a.residual x.val u

variable {α : Type*} {R : α → Record} {g : Near.Schedule.Slot} {z : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2} [Fintype ι] [DecidableEq ι]
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ : List (P.Item S L)} {C : Y → Circuit P S L J ι} {p : Y → Bank ι}
  {a : Register ℕ Y} {hz : v.live z}

theorem claimed (ho : Occurs h l₀ z) (hf : (v.plan.hits l₀ z hz).fresh)
    (ha : (v.plan.form z hz).actual) (j : Fin z.val.1.n)
    (hj : j ∉ (v.plan.hits l₀ z hz).main) :
    v.origin h (z.val.1.point j) = z.val.1.i := by
  apply v.origin_of
  refine ⟨l₀,z,ho,?_,rfl⟩
  rw [Design.sites,dite_eq_left (show v.plan.active z from hz),Hits.sites,ite_eq_left ⟨hf,ha⟩]
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hj⟩)

theorem prod_seed {κ : ℕ → ℕ → Type*} [∀ u l, Fintype (κ u l)] {U : Finset Near.Schedule.Slot}
    {n : ℕ} (s : Finset ι) (f : Full ι κ U g n → ℝ) :
    (∏ e ∈ Full.seedSet U g n s, f e) = ∏ b ∈ s, f (.inl b) :=
  prod_image (Function.Injective.injOn Sum.inl_injective)

theorem charged (ha : Allocation C p g.1 (v.origin h) a)
    (hg : ∀ i > P.B, P.FeesAt i) (y : Y) (ho : Occurs h l₀ z)
    (hf : (v.plan.hits l₀ z hz).fresh) (he : (v.plan.form z hz).actual) :
    (v.lane (C y) ho.place hz).Recorded ((P.task J S L R).raw.whole (p y) g h.length)
      a y (v.plan.token z) (v.plan.hits l₀ z hz).main := by
  have hr (u : ℕ) (hu : u ∈ (v.lane (C y) ho.place hz).event.times) :
      z.val.1.i ≤ u ∧ P.Spans L J u := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
    have hl : z.val.1.i ≤ u := (Nat.le_add_right _ _).trans h₁.le
    exact ⟨hl,v.reach hz (z.scale.epoch.trans hl) h₂⟩
  refine ⟨ha.stop,ha.scale,fun u hu => hg _ z.good.active u (hr u hu).1,
    z.good.path.unique.injOn,?_,?_,?_⟩
  · intro j hj
    rw [ha.origins]
    exact v.claimed ho hf he j hj
  · intro j _ u hu hb
    exact ha.hit y _ (hr u hu).2 (z.good.path.site j) hb
  intro j _ u hu
  change (∏ i ∈ Full.seedSet (ports P J S L R) g h.length
    ((C y).residual u (z.good.path.key u 0 j)), (((P.task J S L R).raw.whole (p y) g h.length) i).1) ≤ _
  rw [prod_seed]
  exact ha.price y _ (hr u hu).2 (z.good.path.site j)

end Station
end World
end
end Erdos1183
