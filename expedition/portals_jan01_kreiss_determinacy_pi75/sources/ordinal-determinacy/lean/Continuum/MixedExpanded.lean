import Continuum.MixedAlphabet
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
open UniversalDet.Foundations UniversalDet.Foundations.Berkeley
namespace Linked
variable (c : Linked s₀ s₁ U D G P R H Q T)
local notation "L₁" => extension D G
local notation "L₂" => extension D H
local notation "I₀" => η.toZFSet
include c

theorem trace (h : I₀ ∈ D) :
    Berkeley.filter L₁ I₀ ∩ D = Berkeley.filter L₂ I₀ ∩ D := by
  have hx := c.in_ground h
  ext A
  rw [mem_inter,mem_inter,mem_filter,mem_filter,← c.letters h,
    same_countable c.left.present.union.model c.left.present.sub c.left.old hx,
    same_countable c.right.present.union.model c.right.present.sub c.right.old hx]
  exact ⟨fun ⟨⟨⟨s,_⟩,t⟩,a⟩ => ⟨⟨⟨s,c.right.present.sub a⟩,c.club hx a s t⟩,a⟩,
    fun ⟨⟨⟨s,_⟩,t⟩,a⟩ => ⟨⟨⟨s,c.left.present.sub a⟩,c.symm.club hx a s t⟩,a⟩⟩

theorem in_left (h : I₀ ∈ D) : Berkeley.filter L₁ I₀ ∩ D ∈ L₁ := by
  have m := c.left.present.union.model
  have x := c.in_ground h
  have hc := countable_in m x
  have e : Berkeley.filter L₁ I₀ ∩ D =
      Berkeley.filter L₁ I₀ ∩ ((CountableIn D (sets L₁ I₀)).powerset ∩ D) := by
    ext A
    rw [mem_inter,mem_inter,mem_inter,mem_powerset]
    refine ⟨fun ⟨a,b⟩ => ⟨a,?_,b⟩,fun a => ⟨a.1,a.2.2⟩⟩
    rw [← same_countable m c.left.present.sub c.left.old x]
    exact (mem_filter.mp a).1.1
  rw [e]
  exact c.left.zfc.1.intersection (Berkeley.filter_in c.left.zfc.1 (c.left.present.sub h))
    (c.left.present.sub (m.power _ hc))

theorem trace_ground (h : I₀ ∈ D) : Berkeley.filter L₁ I₀ ∩ D ∈ D :=
  c.meet (c.in_left h) (by rw [c.trace h]; exact c.symm.in_left h)

theorem levels (h : I₀ ∈ D) (k : α.toZFSet ∈ D) :
    Berkeley.level L₁ I₀ α = Berkeley.level L₂ I₀ α := by
  have m := c.left.present.union.model
  unfold Berkeley.level
  rw [Construct.stage_restrict m (base_in m (c.in_ground h)) (c.trace_ground h) k,
    Construct.stage_restrict m (base_in m (c.symm.in_ground h)) (c.symm.trace_ground h) k,
    c.trace h,c.letters h]

theorem carrier_eq : (N L₁).carrier = (N L₂).carrier := by
  ext z
  rw [Berkeley.mem_iff c.left.zfc.1,Berkeley.mem_iff c.right.zfc.1]
  constructor
  · rintro ⟨η,he,α,ha,k⟩
    have d := c.left.present.ordinals he
    have r := c.left.present.ordinals ha
    exact ⟨η,c.right.present.sub d,α,c.right.present.sub r,by rwa [c.levels d r] at k⟩
  rintro ⟨η,he,α,ha,k⟩
  have d := c.right.present.ordinals he
  have r := c.right.present.ordinals ha
  exact ⟨η,c.left.present.sub d,α,c.left.present.sub r,by rwa [← c.levels d r] at k⟩

theorem pair_flag (hx : X ∈ D) (ha : A ∈ D) :
    Berkeley.Flag L₁ (pair X A) ↔ Berkeley.Flag L₂ (pair X A) := by
  rw [flag_iff c.left.zfc.1,flag_iff c.right.zfc.1,and_iff_right (c.left.present.sub hx),
    and_iff_right (c.right.present.sub hx)]
  apply and_congr_right
  intro o
  rw [← o.toZFSet_rank_eq] at hx ⊢
  simpa only [mem_inter,and_iff_left ha] using
    (show A ∈ Berkeley.filter L₁ X.rank.toZFSet ∩ D ↔ A ∈ Berkeley.filter L₂ X.rank.toZFSet ∩ D
      from by rw [c.trace hx])

theorem expanded : N L₁ = N L₂ := by
  have p : (N L₁).predicate = (N L₂).predicate := by
    funext z
    apply propext
    change z ∈ (N L₁).carrier ∧ Berkeley.Flag L₁ z ↔ z ∈ (N L₂).carrier ∧ Berkeley.Flag L₂ z
    rw [← c.carrier_eq]
    apply and_congr_right
    intro t
    have u := c.meet (Berkeley.sub L₁ t) (Berkeley.sub L₂ (c.carrier_eq ▸ t))
    have m := c.left.present.union.model
    by_cases h : ∃ x y, z = pair x y
    · obtain ⟨x,y,rfl⟩ := h
      exact c.pair_flag (fst_in m.trans u) (snd_in m.trans u)
    have no (M : Z) : ¬Berkeley.Flag M z := by
      rintro ⟨d,_,_,_,_,_,A,_,k⟩
      exact h ⟨d,A,k⟩
    exact iff_of_false (no L₁) (no L₂)
  exact congrArg₂ Expanded.mk c.carrier_eq p

end Linked
end
end CanonicalContinuum.Long
