import Exclusion.Descending

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

open Search.Code.Foundation

/-- The complete ordinal of predecessor labels, without gaps. -/
theorem index (m : ModelsZF D) (dc : DC D) (h : K ∈ D) (o : K.IsOrdinal)
    (total : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      P = Q ∨ Ketonen D K P Q ∨ Ketonen D K Q P) :
    ∃ I ∈ D, ∃ r ∈ D, TA.Index (measures D K) I r ∧
      (∀ j ∈ I, ∃ N ∈ measures D K, ev r N = j) ∧
      ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
        (Ketonen D K P Q ↔ ev r P ∈ ev r Q) := by
  have a := measures_internal m h
  have b := desc_in m h
  have g := TA.good m dc a b (no_path m dc o h)
  obtain ⟨I,hi,spec⟩ := allLabels m a b
  let r := (prod (measures D K) I).sep fun z =>
    Label D (measures D K) (desc D K) (left z) (right z)
  have old : r ∈ D := by
    have l : Fn D left := by unfold left; model
    have t : Fn D right := by unfold right; model
    apply Rel.sep m (m.product a hi)
    unfold Label Labels
    model
  have on (P j) (p : P ∈ measures D K) :
      pair P j ∈ r ↔ j ∈ D ∧ Label D (measures D K) (desc D K) P j := by
    simp only [r,mem_sep,pair_mem_prod,p,true_and,left_pair,right_pair]
    exact ⟨fun z => ⟨m.trans _ hi z.1,z.2⟩,
      fun z => ⟨(spec _).mpr ⟨z.1,P,g p,z.2⟩,z.2⟩⟩
  have fn : IsFunc (measures D K) I r := by
    refine ⟨sep_subset,?_⟩
    intro P p
    obtain ⟨j,u,e⟩ := (good_iff.mp (g p)).2
    refine ⟨j,(on _ _ p).mpr ⟨u,e⟩,?_⟩
    intro k a
    obtain ⟨w,q⟩ := (on _ _ p).mp a
    exact Label.unique m p w u q e
  have onto (j) (a : j ∈ I) : ∃ N ∈ measures D K, ev r N = j := by
    obtain ⟨z,N,t,l⟩ := (spec _).mp a
    have n := (good_iff.mp t).1
    exact ⟨_,n,ev_eq (isFunc_iff.mp fn).2.1 ((on _ _ n).mpr ⟨z,l⟩)⟩
  have under {P Q} (p : P ∈ measures D K) (q : Q ∈ measures D K)
      (l : Ketonen D K P Q) : ev r P ∈ ev r Q := by
    obtain ⟨x,t⟩ := (on _ _ p).mp (entry fn p)
    obtain ⟨y,z⟩ := (on _ _ q).mp (entry fn q)
    obtain ⟨j,b,w⟩ := z.next q y p ((desc_iff p q).mpr l)
    rw [Label.unique m p x (m.trans _ y b) t w]
    exact b
  have prev {x y} (a : x ∈ I) (b : y ∈ x) : y ∈ I := by
    obtain ⟨h,P,t,z⟩ := (spec _).mp a
    obtain ⟨Q,q,_,w⟩ := z.prev (good_iff.mp t).1 h b
    exact (spec _).mpr ⟨m.trans _ h b,_,g q,w⟩
  have relation {x y} (a : x ∈ I) (b : y ∈ I) (l : x.rank < y.rank) : x ∈ y := by
    obtain ⟨P,p,rfl⟩ := onto _ a
    obtain ⟨Q,q,rfl⟩ := onto _ b
    rcases total P Q (measures_iff.mp p) (measures_iff.mp q) with e|e|e
    · subst P; exact (lt_irrefl _ l).elim
    · exact under p q e
    exact (lt_asymm l (rank_lt_of_mem (under q p e))).elim
  have ord : I.IsOrdinal := by
    apply Listing.ordinal_iff.mp
    intro x hx y hy
    refine ⟨prev hx hy,?_⟩
    intro z hz
    exact relation (prev (prev hx hy) hz) hx
      (lt_trans (rank_lt_of_mem hz) (rank_lt_of_mem hy))
  refine ⟨I,hi,r,old,⟨ord,fn,?_⟩,onto,?_⟩
  · intro P Q j x y
    have p := (pair_mem_prod.mp (fn.1 x)).1
    have q := (pair_mem_prod.mp (fn.1 y)).1
    have e := ev_eq (isFunc_iff.mp fn).2.1 x
    have d := ev_eq (isFunc_iff.mp fn).2.1 y
    rcases total P Q (measures_iff.mp p) (measures_iff.mp q) with a|a|a
    · exact a
    · exact (mem_irrefl j (by simpa only [e,d] using under p q a)).elim
    exact (mem_irrefl j (by simpa only [e,d] using under q p a)).elim
  intro P Q p q
  have u := measures_iff.mpr p
  have v := measures_iff.mpr q
  refine ⟨under u v,?_⟩
  intro e
  rcases total _ _ p q with w|w|w
  · subst P; exact (mem_irrefl _ e).elim
  · exact w
  exact (mem_asymm e (under v u w)).elim

end
end VerificationMaster.Exclusion
