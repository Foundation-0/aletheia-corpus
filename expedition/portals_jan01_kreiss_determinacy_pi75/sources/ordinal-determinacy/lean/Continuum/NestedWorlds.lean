import Continuum.ListWorld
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

theorem lower_rank (m : ModelsZF K) (h : rankIn J β ∈ K) (i : A₀ ∈ K) (l : α ≤ β) :
    rankIn J α ∈ K := by
  have e : rankIn J α = rankIn J β ∩ rankIn K α := by
    ext z
    rw [mem_inter,rankIn_iff,rankIn_iff,rankIn_iff]
    exact ⟨fun ⟨a,d⟩ => ⟨⟨a,d.trans_le l⟩,m.trans _ h (rankIn_iff.mpr ⟨a,d.trans_le l⟩),d⟩,
      fun z => ⟨z.1.1,z.2.2⟩⟩
  rw [e]
  exact m.intersection h (m.rank_mem i)

theorem lists_smaller (e : X ⊆ Y) : lists V I X ⊆ lists V I Y := by
  intro f h
  obtain ⟨a,p⟩ := lists_iff.mp h
  exact lists_iff.mpr ⟨a,fun _ r => Coding.prod_sub (fun _ v => v) e (p.1 r),p.2⟩

theorem lower_lists (m : ModelsZF K) (h : lists V I Y ∈ K) (i : I ∈ K)
    (x : X ∈ K) (e : X ⊆ Y) : lists V I X ∈ K := by
  have r : lists V I X = (lists V I Y).sep (IsFunc I X) := by
    ext f
    rw [mem_sep]
    exact ⟨fun a => ⟨lists_smaller e a,(lists_iff.mp a).2⟩,
      fun a => lists_iff.mpr ⟨(lists_iff.mp a.1).1,a.2⟩⟩
  rw [r]
  have t : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    IsFunc (v (some 0)) (v (some 1)) (v none)) := by firstOrder
  exact t.sep m h ![I,X] (by intro j; fin_cases j; exact i; exact x)

namespace Setup
variable (c : Setup V J I)
include c

theorem earlier (i : A₀ ∈ V) (j : β.toZFSet ∈ V) (l : α ≤ β) :
    seed V J I α ∈ part V J I β := by
  have m := c.zf j
  have a := lower_rank m (c.rank_in j) (c.ordinals j i) l
  have b : rankIn J α ⊆ rankIn J β := fun _ h =>
    rankIn_iff.mpr ⟨(rankIn_iff.mp h).1,(rankIn_iff.mp h).2.trans_le l⟩
  exact base_mem m a (lower_lists m (c.family_in j) (c.width_in j) a b)

theorem monotone (i : A₀ ∈ V) (j : β.toZFSet ∈ V) (l : α ≤ β) :
    part V J I α ⊆ part V J I β := by
  intro x h
  obtain ⟨γ,k,t⟩ := (Construct.mem_section c.model (c.seed_mem i) c.model.empty).mp h
  have m := c.zf j
  exact m.trans _ (Construct.stage_value m (c.earlier i j l) m.empty (c.ordinals j k)).1 t

theorem old_lists (i : A₀ ∈ V) (e : X ⊆ rankIn J α) (p : F ∈ V)
    (h : IsFunc I X F) : F ∈ part V J I α :=
  (c.zf i).trans _ (c.family_in i) (lists_smaller e (lists_iff.mpr ⟨p,h⟩))

theorem lists_from_J (p : F ∈ V) (h : IsFunc I J F) : F ∈ world V J I := by
  have b := c.model.union _ (c.model.union _ p)
  have e : IsFunc I (rankIn J (⋃₀ ⋃₀ F).rank) F := by
    refine ⟨?_,h.2⟩
    intro z t
    obtain ⟨i,r,x,q,rfl⟩ := mem_prod.mp (h.1 t)
    exact pair_mem_prod.mpr ⟨r,rankIn_iff.mpr ⟨q,rank_lt_of_mem (beneath t)⟩⟩
  have k := c.model.rankOrdinal b
  exact in_world.mpr ⟨_,k,c.old_lists k (fun _ i => i) p e⟩

end Setup
end
end CanonicalContinuum.Long
