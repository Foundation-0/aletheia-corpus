import Revised.Games.Table
import Revised.Opponent

/-! A diagonal payoff without an internal choice of fresh plays.
Give the play to the opponent of its earliest compatible strategy.
For a fixed strategy, each earlier opposing one blocks at most one
of the continuum many messages on the free coordinates. -/
namespace UniversalDet.Revised.Games
noncomputable section
open ZFSet Search.Code Search.Code.Small Companion TA Boundary Integration Foundations
open Classical
variable {W D K H I e F R i j p u : Z} {Ω : Cardinal.{0}}

def Covers (W H I F : Z) :=
  F ∈ W ∧ UniqueValues F ∧ ∀ Y ∈ powers W H, ∃ i ∈ I, pair i Y ∈ F

def Short (W H I F : Z) :=
  Covers W H I F ∧ ∀ i ∈ I, ∀ f, ¬ Covers W H i f

theorem shortest (m : ModelsZFC W) (hh : H ∈ W) :
    ∃ I ∈ W, I.IsOrdinal ∧ ∃ F, Short W H I F := by
  obtain ⟨J,hj,o,e,he⟩ := Listing.wellorder m.1 m.2 (m.1.power _ hh)
  obtain ⟨fn,cov⟩ := (Bounds.bijection e).1
  obtain ⟨I,⟨hi,oi,F,h⟩,low⟩ := ZFSet.mem_wf.has_min
    {i : Z | i ∈ W ∧ i.IsOrdinal ∧ ∃ f, Covers W H i f}
    ⟨J,hj,o,_,he,(isFunc_iff.mp fn).2.1,cov⟩
  exact ⟨I,hi,oi,F,h,fun _ k f z => low _ ⟨m.1.trans _ hi k,oi.mem k,f,z⟩ k⟩

theorem collision (m : ModelsZF W) (q : UniqueValues F) {b : Seat}
    (a : i ∈ I) (c : j ∈ I) {p t : Z}
    (u : p ∈ sequences W bits) (v : t ∈ sequences W bits)
    (x : pair i p ∈ table W I F b) (y : pair i t ∈ table W I F b)
    (w : pair j p ∈ table W I F (other b)) (z : pair j t ∈ table W I F (other b)) :
    p = t := by
  obtain ⟨l,k,rfl⟩ := as_play u
  obtain ⟨r,s,rfl⟩ := as_play v
  obtain ⟨S,_,f,g⟩ := (table_iff m a k).mp x
  obtain ⟨T,_,h,d⟩ := (table_iff m a s).mp y
  obtain ⟨A,_,p,e⟩ := (table_iff m c k).mp w
  obtain ⟨B,_,u,t⟩ := (table_iff m c s).mp z
  obtain rfl := (injective (q f h)).2
  obtain rfl := (injective (q p u)).2
  apply congrArg playZ
  cases b
  · exact (against_unique g e).trans (against_unique d t).symm
  exact (against_unique e g).trans (against_unique t d).symm

def blocked (W I F R i : Z) (b : Seat) :=
  filterPairs (prod i (powers W (roster W))) fun j Y =>
    ∃ p ∈ sequences W bits, pair i p ∈ table W I F b ∧
      pair j p ∈ table W I F (other b) ∧ pair p Y ∈ R

theorem blocked_mem (m : ModelsZF W) (hi : I ∈ W) (hf : F ∈ W)
    (hr : R ∈ W) (a : i ∈ I) (b : Seat) : blocked W I F R i b ∈ W := by
  let P : Forcing.Binary (Fin 5) := fun _ v j Y =>
    ∃ p ∈ v 0, pair (v 1) p ∈ v 2 ∧ pair j p ∈ v 3 ∧ pair p Y ∈ v 4
  have g : Forcing.Definable P := by intro β f x y; unfold P; firstOrder
  have t := m.trans _ hi a
  have v : InModel W ![sequences W bits,i,table W I F b,table W I F (other b),R] := by
    intro n
    fin_cases n
    · exact sequences_in m (bits_mem m)
    · exact t
    · exact table_mem m hi hf _
    · exact table_mem m hi hf _
    exact hr
  exact internal_pairs m (m.product t (m.power _ (roster_mem m))) (@g) v

theorem fresh (m : ModelsZF W) (he : e ∈ W) (onto : Onto omegaZ (roster W) e)
    (hi : I ∈ W) (o : I.IsOrdinal) (c : Short W (roster W) I F)
    (b : Seat) (s : Strategy Move) (hs : strategyZ s ∈ W) :
    ∃ x : Play Move, playZ x ∈ W ∧ Follows b s x ∧ ∃ i ∈ I, pair i (playZ x) ∈ table W I F b ∧
      ∀ j ∈ I, pair j (playZ x) ∈ table W I F (other b) → i ∈ j := by
  obtain ⟨i,a,r⟩ := c.1.2.2 _ (tagged m b hs)
  obtain ⟨R,hr,fn,read⟩ := Opponent.reads m (roster_mem m) he onto b s hs
  have uniq : UniqueValues (blocked W I F R i b) := by
    intro j y z l k
    obtain ⟨d,p,pw,x,v,f⟩ := pair_filterPairs.mp l
    obtain ⟨_,t,tw,u,w,g⟩ := pair_filterPairs.mp k
    have q := o.isTransitive _ a (pair_mem_prod.mp d).1
    obtain rfl := collision m c.1.2.1 a q pw tw x u v w
    exact (fn.2 _ pw).unique f g
  by_contra none
  apply c.2 _ a _ ⟨blocked_mem m hi c.1.1 hr a b,uniq,?_⟩
  intro Y hy
  obtain ⟨x,hx,k,f⟩ := read Y hy
  have t : pair i (playZ x) ∈ table W I F b := (table_iff m a hx).mpr ⟨s,hs,r,k⟩
  by_contra no
  apply none
  refine ⟨x,hx,k,i,a,t,?_⟩
  intro j hj h
  rcases (o.mem a).mem_trichotomous (o.mem hj) with l|l|l
  · exact l
  · subst j
    obtain ⟨_,_,u,_⟩ := (table_iff m a hx).mp h
    have e := (injective (c.1.2.1 r u)).1
    cases b <;> contradiction
  exact (no ⟨j,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,hy⟩,
    _,all_sequences _ hx,t,h,f⟩⟩).elim

def game (W I F : Z) :=
  (sequences W bits).sep fun p => ∃ i ∈ I, pair i p ∈ table W I F .second ∧
      ∀ j ∈ I, pair j p ∈ table W I F .first → i ∈ j

theorem undetermined (m : ModelsZFC W) (he : e ∈ W) (onto : Onto omegaZ (roster W) e) :
    ∃ A, IsPayoff W bits A ∧ ¬ WinnerIn W bits A := by
  obtain ⟨I,hi,o,F,c⟩ := shortest m (roster_mem m.1)
  have k := fresh m.1 he onto hi o c
  have a := table_mem m.1 hi c.1.1 .first
  have d := table_mem m.1 hi c.1.1 .second
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1) ∧
      ∀ j ∈ v (some 0), pair j (v none) ∈ v (some 2) → i ∈ j) := by firstOrder
  have hw : game W I F ∈ W := code.sep m.1 (sequences_in m.1 (bits_mem m.1))
    ![I,table W I F .second,table W I F .first] (by intro n; fin_cases n; exact hi; exact d; exact a)
  refine ⟨_,⟨hw,fun p hp => ?_⟩,?_⟩
  · obtain ⟨x,_,e⟩ := as_play (mem_sep.mp hp).1
    exact ⟨x,e⟩
  rintro (⟨s,hs,w⟩|⟨s,hs,w⟩)
  · obtain ⟨x,hx,l,i,r,f,h⟩ := k .first s hs
    obtain ⟨j,v,t,u⟩ := (mem_sep.mp (w x hx l)).2
    exact mem_irrefl _ ((o.mem r).isTransitive _ (u _ r f) (h _ v t))
  obtain ⟨x,hx,l,i,r,f,h⟩ := k .second s hs
  exact w x hx l (mem_sep.mpr ⟨all_sequences _ hx,i,r,f,h⟩)

end
end UniversalDet.Revised.Games
