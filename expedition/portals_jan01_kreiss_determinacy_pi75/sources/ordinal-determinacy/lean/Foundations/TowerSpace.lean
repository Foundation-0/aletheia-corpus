import Foundations.StructuralTowers

/-! The countable stationary tower in the ground model. A condition
keeps the support explicit, so even the empty support causes no exceptions. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

structure Positive (M X A : Z) : Prop where
  member : A ∈ M
  domain : A ⊆ CountableIn M X
  meets : ∀ C, ClosedUnbounded M X C → ∃ a ∈ C, a ∈ A

def Stat (M w X A : Z) :=
  ∃ V ∈ M, ClubCode.Space M w X V ∧ (∀ a ∈ A, a ∈ V) ∧
    ∀ C ∈ M, ClubCode.Club M w X C → ∃ a ∈ C, a ∈ A

theorem stat_code (w x a : ι) :
    Expressible (fun M v => Stat M (v w) (v x) (v a)) := by
  unfold Stat
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.conj (by firstOrder)
  apply Expressible.univ
  apply Expressible.impl (ClubCode.club_code _ _ _)
  firstOrder

theorem stat_iff (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M) :
    Stat M omegaZ X A ↔ Positive M X A := by
  constructor
  · rintro ⟨V,hv,t,d,k⟩
    obtain rfl := ClubCode.unique m hv t
    exact ⟨ha,fun {_} => d _,fun _ c => k _ c.member ( (ClubCode.club m hx c.member).mpr c)⟩
  intro h
  exact ⟨_,countable_in m hx,ClubCode.space M X,fun _ w => h.domain w,
    fun _ c k => h.meets _ ((ClubCode.club m hx c).mp k)⟩

def space (M : Z) (κ : Ord) :=
  (rankIn M κ).sep fun p =>
    ∃ X ∈ rankIn M κ, ∃ A ∈ M, p = pair X A ∧ Stat M omegaZ X A

theorem space_mem (m : ModelsZF M) (hk : κ.toZFSet ∈ M) :
    space M κ ∈ M := by
  have code : Expressible (fun W (v : Option (Fin 2) → Z) =>
      ∃ X ∈ v (some 0), ∃ A ∈ W, v none = pair X A ∧ Stat W (v (some 1)) X A) := by
    apply Expressible.bounded
    apply Expressible.bound
    apply Expressible.conj (by firstOrder)
    exact stat_code _ _ _
  exact code.sep m (m.rank_mem hk) ![rankIn M κ,omegaZ]
    (by intro i; fin_cases i; exact m.rank_mem hk; exact m.omega_mem)

theorem unpack (m : ModelsZF M) (h : p ∈ space M κ) :
    ∃ X ∈ rankIn M κ, ∃ A, p = pair X A ∧ Positive M X A := by
  obtain ⟨X,hx,A,ha,e,k⟩ := (mem_sep.mp h).2
  exact ⟨_,hx,_,e,(stat_iff m (low hx) ha).mp k⟩

theorem Positive.small (u : Positive M X A) (d : ModelsZF (rankIn M κ))
    (hx : X ∈ rankIn M κ) : A ∈ rankIn M κ := by
  have h := u.domain
  rw [Cross.same d hx] at h
  exact Cross.subset_in (countable_in d hx) u.member h

theorem Positive.condition (u : Positive M X A) (m : ModelsZF M)
    (sk : SupercompactIn M κ) (hx : X ∈ rankIn M κ) : pair X A ∈ space M κ :=
  have d := Magidor.cut m sk
  mem_sep.mpr ⟨d.ordered hx (u.small d hx),_,hx,_,u.member,rfl,
    (stat_iff m (low hx) u.member).mpr u⟩

theorem positive_of_pair (m : ModelsZF M) (h : pair X A ∈ space M κ) :
    X ∈ rankIn M κ ∧ Positive M X A := by
  obtain ⟨Y,hy,B,e,k⟩ := unpack m h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨hy,k⟩

end
end UniversalDet.Foundations.Tower
