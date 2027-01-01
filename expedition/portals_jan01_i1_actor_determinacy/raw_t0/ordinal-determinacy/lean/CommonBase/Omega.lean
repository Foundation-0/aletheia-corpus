import CommonBase.Heights
import Literature.LowBase

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Heights

theorem presented (m : ModelsZF D) (k : OmegaOne D K) : Presentation D K := by
  obtain ⟨p,f,g,h,a,b,c⟩ := Heights.presentation m k
  have u : SuslinSelect.Closed D K (Heights.tree D K) :=
    ⟨k.old,k.ord,h,a,b⟩
  exact ⟨_,p,_,isOrdinal_succ k.ord,f,g,K,_,u,c⟩

theorem omega (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (k : OmegaOne D K) :
    (∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V) ∧
      TA.Square.UAAt D K :=
  one w lr ad k (presented lr.1.1 k)

theorem supported (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (k : OmegaOne D K)
    (u : IsMeasure D I U) (v : IsMeasure D J V)
    (a : ∃ X ∈ U, Emb D X K) (b : ∃ Y ∈ V, Emb D Y K) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  lift lr.1.1 k.old (omega w lr ad k).1 u v a b

theorem below_two (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (k : OmegaOne D K) (h : Hart D K H) (i : I ∈ H) (j : J ∈ H)
    (u : IsMeasure D I U) (v : IsMeasure D J V) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  supported w lr ad k u v ⟨_,u.unit,h.2.2 _ i⟩ ⟨_,v.unit,h.2.2 _ j⟩

theorem low_segment (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    ∃ K H, OmegaOne D K ∧ H ∈ D ∧ Hart D K H ∧
    (∀ I ∈ H, TA.Square.UAAt D I) ∧
    (∀ I ∈ H, ∀ J ∈ H, ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) := by
  have m := lr.1.1
  obtain ⟨K,k⟩ := first_uncountable m
  obtain ⟨H,h,o⟩ := hart_exists m k.old
  have a := omega w lr ad k
  exact ⟨K,H,k,h,o,fun _ i => Propagation.restrict m k.old (m.trans _ h i) (o.2.2 _ i) a.2,
    fun _ i _ j _ _ u v => below_two w lr ad k o i j u v⟩

/-- The remaining comparisons can be localized to larger initial ordinals
below Θ. The restriction handles arbitrary singular ordinal supports too. -/
theorem remaining (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (k : OmegaOne D K) (t : Theta D T) :
    OrdinalUA D ↔ ∀ L ∈ T, K ∈ L → Initial D L → TA.Square.UAAt D L := by
  have m := lr.1.1
  constructor
  · intro q L l _ _
    apply (ua_at_iff m (m.trans _ t.1 l)).mpr
    exact q L (m.trans _ t.1 l) (t.2.1.mem l)
  intro q
  have small (L) : L ∈ T → TA.Square.UAAt D L := by
    induction L using ZFSet.mem_wf.induction with
    | h L ih =>
      intro l
      have z := m.trans _ t.1 l
      by_cases y : K ∈ L
      · by_cases a : Initial D L
        · exact q L l y a
        obtain ⟨x,e,r⟩ := not_forall₂.mp (fun b => a ⟨(t.2.1.mem l).mem_trans (one_initial m k).1 y,b⟩)
        exact Propagation.restrict m (m.trans _ z e) z (not_not.mp r) (ih _ e (t.2.1.mem_trans e l))
      have r := (k.ord.notMem_iff_subset (t.2.1.mem l)).mp y
      exact Propagation.restrict m k.old z
        (emb_of_fn m z (q := fun x => x) (by model) (fun _ x => r x) fun _ _ _ _ e => e)
        (omega w lr ad k).2
  intro I i o U V u v
  exact square_of_test m u v (Reduction.global m t small
    (fun _ _ a _ p => Support.small lr ad a p) I i o U V u v)

end
end VerificationMaster.CommonBase
