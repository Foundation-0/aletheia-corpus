import Foundations.TowerExactHull

/-! Simultaneously arrange the extension property for any ground
countable list of dense sets by choosing the witnessing clubs inside M. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def GoodClub : Forcing.Binary (Fin 4) := fun M v D T =>
  ClubCode.Club M (v 0) (v 1) T ∧ ∀ a ∈ T, Good M (v 2) D (v 3) a

theorem good_club_code : Definable GoodClub := by
  intro β v d t
  unfold GoodClub
  apply Expressible.conj (ClubCode.club_code _ _ _)
  apply Expressible.boundedAll
  exact good_code _ _ _ _

theorem many (m : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hu : U ∈ M) (s : rankIn M κ ⊆ U) (hl : L ∈ CountableIn M I)
    (d : ∀ D ∈ L, DenseSet M κ D) (c : ClosedUnbounded M U C) :
    HoldsClub M U (fun a => ∀ D ∈ L, Good M (rankIn M κ) D C a) := by
  let B := (CountableIn M U).powerset ∩ M
  have hb := m.1.power _ (countable_in m.1 hu)
  have e : InModel M ![omegaZ,U,rankIn M κ,C] := by
    intro i; fin_cases i; exact m.1.omega_mem; exact hu; exact m.1.rank_mem sk.2.1.1; exact c.member
  have l := (countable_parts hl).1
  obtain ⟨F,hf,u,p⟩ := Omega.select m l hb (relation_mem m.1 good_club_code e l hb) (by
    intro D hd
    obtain ⟨T,t,k⟩ := capture m sk unb hu s (m.1.trans _ l hd) (d _ hd) c
    have h : T ∈ B := mem_inter.mpr ⟨mem_powerset.mpr t.domain,t.member⟩
    exact ⟨_,h,relation_iff.mpr ⟨hd,h,(ClubCode.club m.1 hu t.member).mpr t,k⟩⟩)
  have z := count_of_lists m.1 (values_mem m.1 l hb hf)
    (show values L B F ⊆ B from sep_subset)
    (values_list m.1 l hb hf (lists_of_count m.1 hl) (isFunc_unique u))
  obtain ⟨T,t,k⟩ := common_club m hu hu z (by
    intro A h
    obtain ⟨b,D,_,r⟩ := mem_sep.mp h
    exact (ClubCode.club m.1 hu (mem_inter.mp b).2).mp (relation_iff.mp (p r)).2.2.1)
  refine ⟨_,t,?_⟩
  intro a ha D hd
  obtain ⟨x,_,rfl,w⟩ := k _ ha
  obtain ⟨A,r,_⟩ := u.2 _ hd
  have a' : A ∈ values L B F := mem_sep.mpr (show A ∈ B ∧ ∃ i ∈ L, pair i A ∈ F from
    ⟨(pair_mem_prod.mp (u.1 r)).2,_,hd,r⟩)
  exact (relation_iff.mp (p r)).2.2.2 _ (w _ a')

def Supports (K a : Z) :=
  ∀ p ∈ a, ∀ X ∈ K, ∀ A ∈ K, p = pair X A → X ∈ a

theorem Stage.supports (s : Stage M K W) : Sustains M K W (Supports K) := by
  let T : Rule3 (Fin 1) := fun _ v p _ z =>
    ∀ X ∈ v 0, ∀ A ∈ v 0, p = pair X A → X = z
  have t : Described3 T := by
    intro β v p y z
    unfold T
    firstOrder
  have h := s.answers t (v := fun _ : Fin 1 => K) (fun _ => s.old s.cut) (by
    intro p hp _ _
    by_cases e : p ∈ prod K K
    · obtain ⟨X,hx,A,_,rfl⟩ := mem_prod.mp e
      exact ⟨_,s.sub hx,fun _ _ _ _ a => (pair_inj.mp a).1.symm⟩
    refine ⟨_,hp,?_⟩
    rintro X hx A ha rfl
    exact (e (pair_mem_prod.mpr ⟨hx,ha⟩)).elim)
  refine h.mono ?_
  intro a _ k p hp X hx A ha eq
  obtain ⟨z,hz,r⟩ := k _ hp _ hp
  exact (r _ hx _ ha eq).symm ▸ hz

end
end UniversalDet.Foundations.Tower
