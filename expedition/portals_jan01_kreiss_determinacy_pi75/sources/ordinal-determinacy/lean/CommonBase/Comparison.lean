import CommonBase.Least

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback

/-- There are no comparison or ultrapower assumptions. The support bound
is the absence of an injection from the base into any smaller measure set. -/
theorem compare (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K)
    (g : ∀ i ∈ K, CutTree.Available D i)
    (p : P ∈ D) (o : J.IsOrdinal) (f : IsFunc (Cantor D) J P)
    (onto : K ⊆ im (Cantor D) (ev P)) (s : SuslinSelect.StrictSuslin D P)
    (e : Sample.Fits D T K) (a : ∀ i ∈ K, ¬ Emb D K (measures D i)) :
    First D K ∧ Ranked D K T ∧
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  have u := SelectionBase.base w lr ad t k c g p o f onto s
  have v := total w lr ad t k c g p o f onto s
  have d := Sample.dependent w lr
  have b := CutRanks.small_of_thin m d (m.trans _ t.1 k) (t.2.1.mem k) v a
  have r := ranking w lr ad t k c g p o f onto s e
  refine ⟨⟨g,failure w lr ad t k c e⟩,r,from_rank w lr ad t k c u.2 b r ?_⟩
  intro L l _ n
  exact (Sample.realize m ad t d k e l n.1).presentation

def Presentation (D K : Z) :=
  ∃ P ∈ D, ∃ J, J.IsOrdinal ∧ IsFunc (Cantor D) J P ∧
    K ⊆ im (Cantor D) (ev P) ∧ SuslinSelect.StrictSuslin D P

theorem canonical (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (g : CutTree.Available D omegaZ) :
    ∃ K ∈ T, Initial D K ∧ First D K ∧
      (∀ I ∈ T, First D I → I = K) ∧
      (Presentation D K → (∀ U V, IsMeasure D K U → IsMeasure D K V →
        ProductTest D K K U V) ∧ TA.Square.UAAt D K) ∧
      (Presentation D K → Sample.Fits D T K → Ranked D K T) ∧
      (Presentation D K → Sample.Fits D T K → CutRanks.Thin D K →
        (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
        TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D) := by
  obtain ⟨K,⟨k,h⟩,r⟩ := exists_first w lr ad t
  have m := lr.1.1
  have c := initial m (m.trans _ t.1 k) (t.2.1.mem k) h g
  refine ⟨K,k,c,h,fun _ i v => r _ ⟨i,v⟩,?_,?_,?_⟩
  · rintro ⟨P,p,J,o,f,u,s⟩
    exact SelectionBase.base w lr ad t k c h.1 p o f u s
  · rintro ⟨P,p,J,o,f,u,s⟩ e
    exact ranking w lr ad t k c h.1 p o f u s e
  rintro ⟨P,p,J,o,f,u,s⟩ e a
  exact (compare w lr ad t k c h.1 p o f u s e a).2.2

end
end VerificationMaster.CommonBase
