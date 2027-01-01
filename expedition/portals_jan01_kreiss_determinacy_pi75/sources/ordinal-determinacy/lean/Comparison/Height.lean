import Comparison.Stages
import UniversalDet.LimitRankInternal

/-! Realize preparations at all sufficiently large internal ranks.
The choice of the first height is independent of the tuple programs. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Heights
variable {θ Λ : Ord}


theorem ranks {P : Z → Z → Prop} (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (p : Prepare D P) :
    ∃ θ : Ord, θ.toZFSet ∈ D ∧ ∀ Λ ≥ θ, Λ.toZFSet ∈ D →
      X ∈ rankIn D Λ ∧ ∃ K ∈ CountableIn D (rankIn D Λ),
      (∃ H ∈ CountableIn D (rankIn D Λ), K ⊆ H ∧ Hull H (rankIn D Λ)) ∧
      ∀ H ∈ CountableIn D (rankIn D Λ), K ⊆ H → Hull H (rankIn D Λ) → P (rankIn D Λ) H := by
  obtain ⟨Y,hy,K,hk,v⟩ := p
  obtain ⟨A,ha,_,x,y⟩ := m.bound hx hy
  refine ⟨A.rank,m.rankOrdinal ha,?_⟩
  intro Λ le h
  have z := m.rank_mem h
  have tr := rankIn_trans m.trans Λ
  have l : Y ⊆ rankIn D Λ :=
    tr _ (rankIn_iff.mpr ⟨hy,(rank_lt_of_mem y).trans_le le⟩)
  have k := small_mono hk l
  obtain ⟨B,b,s,e⟩ := Language.countable_elementary m dc z (empty_small m) k
  exact ⟨rankIn_iff.mpr ⟨hx,(rank_lt_of_mem x).trans_le le⟩,_,k,⟨_,b,s,e.hull tr⟩,
    fun _ t f q => v _ z tr l _ t f q.closed⟩

theorem first (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hi : I ∈ D)
    (ne : I.Nonempty) (o : I.IsOrdinal) (hd : d ∈ D) :
    ∃ w : Weak.Program D (Cut.Sets D I), w.Wins .second (Cut.game D I) ∧
    ∃ θ : Ord, θ.toZFSet ∈ D ∧ ∀ Λ ≥ θ, Λ.toZFSet ∈ D →
    ∃ K, SmallStage D I (rankIn D Λ) d K ∧ w.code ∈ rankIn D Λ ∧
      powers D (prod I I) ∈ rankIn D Λ ∧
      (∃ B ∈ CountableIn D (rankIn D Λ), K ⊆ B ∧ Hull B (rankIn D Λ)) ∧
      ∀ B ∈ CountableIn D (rankIn D Λ), K ⊆ B → Hull B (rankIn D Λ) →
        w.code ∈ B ∧ d ∈ B ∧ ∀ a ∈ I, ∃ T ∈ B, IsMeasure D I T ∧ Realizes I B T a := by
  obtain ⟨w,win⟩ := Cut.choose_wins m dc ta hi ne o
  have a : powers D I ∈ D := m.power _ hi
  have p := Prepare.both m dc (Prepare.named m (w.internal m)) (Prepare.both m dc
    (Prepare.named m hd) (Prepare.bound m (m.power _ (m.product hi hi))))
  have q := Prepare.both m dc (Prepare.named m hi) (Prepare.both m dc (Prepare.named m m.omega_mem)
    (Prepare.both m dc (Prepare.named m a) (Prepare.both m dc (Prepare.named m (countable_in m a))
      (Prepare.bound m (m.power _ (m.product m.omega_mem a))))))
  obtain ⟨θ,hθ,t⟩ := ranks m dc hi (Prepare.both m dc p
    (Prepare.both m dc q (Cut.capture_rule m dc hi ne win)))
  refine ⟨w,win,θ,hθ,?_⟩
  intro Λ le h
  obtain ⟨ii,K,hk,e,k⟩ := t Λ le h
  obtain ⟨B,b,s,v⟩ := e
  obtain ⟨⟨wb,db,box⟩,_⟩ := k B b s v
  have tr := rankIn_trans m.trans Λ
  have r : SmallStage D I (rankIn D Λ) d K := by
    refine ⟨m.rank_mem h,tr,tr _ ii,v.sub db,hk,?_⟩
    intro H hh l g
    obtain ⟨_,⟨i,o,x,y,z⟩,f⟩ := k _ hh l g
    refine ⟨⟨m,m.trans _ (m.rank_mem h),g,i,o,x,y,z⟩,?_⟩
    intro a ha
    obtain ⟨_,_,_,u,j⟩ := f a ha
    exact ⟨_,u,sep_subset,j⟩
  exact ⟨_,r,v.sub wb,box,⟨_,b,s,v⟩,fun H hh l g =>
    ⟨(k H hh l g).1.1,(k H hh l g).1.2.1,fun _ ha => r.capture hh l g ha⟩⟩
end Heights

end
end UniversalDet.TA
