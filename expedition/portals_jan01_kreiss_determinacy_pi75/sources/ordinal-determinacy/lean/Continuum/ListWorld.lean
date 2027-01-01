import Continuum.LongBase
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0

def seed (V J I : Z) (α : UniversalDet.Ord) :=
  base (rankIn J α) (lists V I (rankIn J α))

def part (V J I : Z) (α : UniversalDet.Ord) := Construct.sectionL V (seed V J I α) ∅

def world (V J I : Z) := V.sep fun x =>
  ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ x ∈ part V J I α

theorem in_world : x ∈ world V J I ↔
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ x ∈ part V J I α :=
  ⟨fun h => (mem_sep.mp h).2,fun ⟨α,l,k⟩ => mem_sep.mpr ⟨Construct.subset _ _ _ k,α,l,k⟩⟩

structure Setup (V J I : Z) : Prop where
  model : ModelsZF V
  sub : J ⊆ V
  tr : J.IsTransitive
  width : I ∈ V
  ord : I.IsOrdinal
  ranks : ∀ α : UniversalDet.Ord, α.toZFSet ∈ V → rankIn J α ∈ V

theorem setup {E₀ : Expanded} {L₀ : Language} (m : ModelsZF V) (h : Search.Code.Describes L₀ V E₀)
    (t : E₀.carrier.IsTransitive) (k : I ∈ V) (o : I.IsOrdinal) : Setup V E₀.carrier I := by
  refine ⟨m,h.sub,t,k,o,?_⟩
  intro α a
  have e : rankIn E₀.carrier α =
      (rankIn V α).sep fun x => Holds V L₀.inside (fun _ => x) := by
    ext z
    rw [mem_sep,rankIn_iff,rankIn_iff]
    exact ⟨fun ⟨u,l⟩ => ⟨⟨h.sub u,l⟩,(h.inside _ (h.sub u)).mpr u⟩,
      fun ⟨⟨v,l⟩,u⟩ => ⟨(h.inside _ v).mp u,l⟩⟩
  rw [e]
  exact (pure_expr L₀.inside (fun _ => (none : Option (Fin 0)))).sep m (m.rank_mem a)
    Fin.elim0 (fun i => i.elim0)

theorem auxiliary (m : ModelsZF V) (k : Κ ∈ V) : Setup V (Berkeley.N V).carrier Κ :=
  setup m (Berkeley.describes m) (Berkeley.transitive m) k (isOrdinal_toZFSet _)

namespace Setup
variable (c : Setup V J I)
include c

theorem seed_mem (k : A₀ ∈ V) : seed V J I α ∈ V :=
  base_mem c.model (c.ranks _ k) (lists_mem c.model c.width (c.ranks _ k))

theorem seed_tr (α : UniversalDet.Ord) : (seed V J I α).IsTransitive :=
  trans (rankIn_trans c.tr _) c.ord

theorem zf (k : A₀ ∈ V) : ModelsZF (part V J I α) :=
  Construct.model c.model (c.seed_mem k) c.model.empty (c.seed_tr _)

theorem ordinals (k : A₀ ∈ V) (b : β.toZFSet ∈ V) : β.toZFSet ∈ part V J I α :=
  Construct.ordinal c.model (c.seed_mem k) c.model.empty (c.seed_tr _) b

theorem seed_in (k : A₀ ∈ V) : seed V J I α ∈ part V J I α := by
  have a : Ordinal.toZFSet (0 : UniversalDet.Ord) ∈ V := by simpa using c.model.empty
  have h := Construct.stage_mem c.model (c.seed_mem k) c.model.empty a
  rw [Construct.initial] at h
  exact h

theorem rank_in (k : A₀ ∈ V) : rankIn J α ∈ part V J I α :=
  (c.zf k).trans _ (c.seed_in k) (in_base.mpr (.inl rfl))

theorem family_in (k : A₀ ∈ V) : lists V I (rankIn J α) ∈ part V J I α :=
  (c.zf k).trans _ (c.seed_in k) (in_base.mpr (.inr (.inl rfl)))

theorem width_in (k : A₀ ∈ V) : I ∈ part V J I α := by
  have h := c.ordinals k (c.model.rankOrdinal c.width)
  rw [c.ord.toZFSet_rank_eq] at h
  exact h

theorem inside : J ⊆ world V J I := by
  intro x h
  have a := Gap.up c.model (c.model.rankOrdinal (c.sub h))
  exact in_world.mpr ⟨_,a,(c.zf a).trans _ (c.rank_in a) (rankIn_iff.mpr ⟨h,Order.lt_succ _⟩)⟩

theorem world_tr : (world V J I).IsTransitive := by
  intro x h y k
  obtain ⟨_,a,b⟩ := in_world.mp h
  exact in_world.mpr ⟨_,a,(c.zf a).trans _ b k⟩

theorem world_ord (k : A₀ ∈ V) : A₀ ∈ world V J I := in_world.mpr ⟨_,k,c.ordinals k k⟩

end Setup
end
end CanonicalContinuum.Long
