import UniversalDet.LimitRanks
import UniversalDet.LimitReflect
import UniversalDet.LimitRankInternal

/-!
# Limit-stage closure below an inaccessible cardinal

The successor operation is specified by a single syntactic formula.
The only induction assumptions are on the preceding stages. In particular
the restricted ranks, external reflection and definability of the bounded
recursion are conclusions of the preceding modules.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order
variable {Ω : Cardinal.{0}} {M : Z} {D : Ord → Z} {a : Ord} {φ : Rule}

/-- Exterior closure under ω-sequences in the convention of Statement. -/
def Closed (M : Z) := ∀ f : ℕ → Z, (∀ n, f n ∈ M) → seqZ f ∈ M

/-- The requirements at an intermediate stage, apart from large cardinals. -/
structure Stage (Ω : Cardinal.{0}) (M : Z) : Prop where
  model : ModelsZF M
  small : M ⊆ vonNeumann Ω.ord
  ords : ∀ i < Ω.ord, i.toZFSet ∈ M
  closed : Closed M

theorem Stage.same (s : Stage Ω M) (i : Ord) : i < Ω.ord ↔ i.toZFSet ∈ M := by
  refine ⟨s.ords i, fun hi => ?_⟩
  rw [← Ordinal.rank_toZFSet i]
  exact mem_vonNeumann.mp (s.small hi)

/-- Dependent choice, with a prescribed starting point and an internal
set graph. This even works for an external serial relation. -/
theorem Stage.dc (s : Stage Ω M) {X : Z} (hx : X ∈ M) (R : Z → Z → Prop)
    (total : ∀ x ∈ X, ∃ y ∈ X, R x y) {x : Z} (h : x ∈ X) :
    ∃ f ∈ M, IsFunc omegaZ X f ∧ pair (natZ 0) x ∈ f ∧
      ∀ (n : ℕ) (y z : Z), pair (natZ n) y ∈ f → pair (natZ (n+1)) z ∈ f → R y z := by
  have move (u : Letter X) : ∃ v : Letter X, R u.val v.val := by
    obtain ⟨v,hv,r⟩ := total _ u.property
    exact ⟨⟨v,hv⟩,r⟩
  let p : Play (Letter X) := Nat.rec ⟨x,h⟩ (fun _ u => (move u).choose)
  refine ⟨playZ p,s.closed _ (fun n => s.model.trans _ hx (p n).property),
    play_isFunc p,(seqZ_apply _ _ _).mpr rfl,?_⟩
  intro n y z hy hz
  obtain rfl := (seqZ_apply _ _ _).mp hy
  obtain rfl := (seqZ_apply _ _ _).mp hz
  exact (move (p n)).choose_spec

namespace Build

variable (s : Build D φ a)
include s

theorem restrict {b : Ord} (hb : b ≤ a) : Build D φ b where
  step := fun i hi => s.step i (hi.trans_le hb)
  limit := fun i hi => s.limit i (hi.trans hb)

theorem cuts (hΩ : Ω.IsInaccessible) (ha : a < Ω.ord) (lim : IsSuccLimit a)
    (prior : ∀ b < a, ModelsZF (D b))
    (small : D 0 ⊆ vonNeumann Ω.ord)
    (ords : ∀ b < a, ∀ i < Ω.ord, i.toZFSet ∈ D b) : InternalCuts (D a) := by
  have allsmall : ∀ t ≤ a, D t ⊆ vonNeumann Ω.ord :=
    fun _ h _ hx => small (s.descend bot_le h hx)
  intro n v hv
  obtain ⟨η,lt,inside,e⟩ := reflect_with hΩ ha allsmall (fun _ _ => False) hv
  refine ⟨η, (s.limit _ le_rfl lim _).mpr ?_, inside, e a le_rfl⟩
  intro b hb
  have m := prior b hb
  exact s.final_rank hb m (m.rank_mem (ords b hb η lt)) (ords b hb a ha)
    (fun i hi => e i hi.le)

/-- ZF at the limit, independently of all sequence closure assumptions. -/
theorem limit_model (hΩ : Ω.IsInaccessible) (ha : a < Ω.ord) (lim : IsSuccLimit a)
    (prior : ∀ b < a, ModelsZF (D b))
    (small : D 0 ⊆ vonNeumann Ω.ord)
    (ords : ∀ b < a, ∀ i < Ω.ord, i.toZFSet ∈ D b) : ModelsZF (D a) := by
  have d : Intersection D a (D a) := ⟨lim.pos,prior,s.limit _ le_rfl lim⟩
  exact d.model (s.cuts hΩ ha lim prior small ords)

/-- The induction step at every nonzero limit. -/
theorem limit_stage (hΩ : Ω.IsInaccessible) (ha : a < Ω.ord) (lim : IsSuccLimit a)
    (prior : ∀ b < a, Stage Ω (D b)) : Stage Ω (D a) := by
  have d : Intersection D a (D a) :=
    ⟨lim.pos,fun b hb => (prior b hb).model,s.limit _ le_rfl lim⟩
  have small := (prior _ lim.pos).small
  exact ⟨s.limit_model hΩ ha lim d.prior small (fun b hb => (prior b hb).ords),
    fun _ hx => small (d.below lim.pos hx),
    fun i hi => (d.mem _).mpr fun b hb => (prior b hb).ords i hi,
    d.countable (fun b hb => (prior b hb).closed)⟩

end Build
end
end UniversalDet.Limit
