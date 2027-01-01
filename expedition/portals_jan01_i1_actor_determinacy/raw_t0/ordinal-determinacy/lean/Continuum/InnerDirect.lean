import Continuum.RankTag

/- Reflect to the parameter-free inner world before restricting the graph. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

theorem HighCut.big (m : ModelsZF W) (x : HighCut W δ) : Omega.Big W δ :=
  ⟨x.2.2.1,x.2.1,Magidor.regular m x.2⟩

theorem short_sub (m : ModelsZFC W) (x : HighCut W δ) (h : α < δ) (a : A ∈ W)
    (n : A.Nonempty) (s : A ⊆ rankIn W α) : Coding.Short W δ A :=
  Coding.Short.sub (show Coding.Short W δ (rankIn W α) from Magidor.small_rank m x.2 h)
    m.1 (m.1.rank_mem ((x.big m.1).low m.1 h)) a n s

theorem direct (m : ModelsZFC W) (x : HighCut W δ)
    (k : ModelsZF K) (s : K ⊆ W) (a : δ.toZFSet ∈ K) : Direct K δ := by
  have g := x.big m.1
  have r (β : Ord) (l : β < δ) : rankIn K β ∈ K := k.rank_mem (Limit.Packing.low k a l)
  refine ⟨g.limit m.1,a,fun β h => by rw [cut_eq_rankIn]; exact r β h,?_⟩
  intro β h F f c
  rw [cut_eq_rankIn] at c ⊢
  by_cases n : (rankIn K β).Nonempty
  · have i := s (r β h)
    have v := short_sub m x h i n (fun _ t =>
      rankIn_iff.mpr ⟨s (rankIn_iff.mp t).1,(rankIn_iff.mp t).2⟩)
    obtain ⟨y,j,q⟩ := Gap.bounded m g i v (s f) (isFunc_iff.mp c).2.2
    obtain ⟨γ,u,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
    refine ⟨γ,u,?_⟩
    intro w b θ p
    obtain ⟨z,t,o⟩ := q _ b
    rw [isFunc_unique c o p] at t
    exact (Ordinal.toZFSet_mem_toZFSet_iff.mp t).le
  exact ⟨_,g.uncountable,fun w h => (n ⟨w,h⟩).elim⟩

structure InnerWorld (W K : Z) : Prop where
  outer : ModelsZFC W
  model : ModelsZF K
  sub : K ⊆ W
  ords : ∀ β : Ord, β.toZFSet ∈ W → β.toZFSet ∈ K
  defined : ∃ L, Search.Code.Describes L W (Long.bare K)

theorem lists_world (h : Referee.ListsFrom (Long.listModel W ρ) W ρ)
    (p : Long.widthAt W high ρ) : InnerWorld W (Long.listModel W ρ) :=
  ⟨h.outer,h.ground,h.sub,fun _ a => (Long.auxiliary h.outer.1 (h.sub h.width)).world_ord a,
    list_definition h.outer.1 p⟩

theorem InnerWorld.cut (h : InnerWorld W K) (x : HighCut W δ) : Reflected K δ := by
  obtain ⟨L,t⟩ := h.defined
  exact ⟨direct h.outer x h.model h.sub (h.ords _ x.1.1),inner t x.1.2.2 x.1.2.2⟩

theorem InnerWorld.reflects (h : InnerWorld W K) (x : HighCut W δ) : Reflects K δ := by
  have c := h.cut x
  exact ⟨c.mem,Down.model c.elem (rankIn_trans h.model.trans _) h.model
    (rankIn_iff.mpr ⟨h.model.omega_mem,(Ordinal.rank_toZFSet _).trans_lt x.2.1⟩),c.elem⟩

end
end CanonicalContinuum.Reuse
