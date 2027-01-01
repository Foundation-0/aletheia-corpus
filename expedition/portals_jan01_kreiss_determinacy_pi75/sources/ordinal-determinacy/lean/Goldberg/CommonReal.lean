import Goldberg.AllOrdinals

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


theorem single_image (m : ModelsZF D) (ad : AD D) (a : OmegaOne D K) :
    let X := K ∪ degrees D
    let U := enlargeTo D X (clubFilter D K)
    let V := enlargeTo D X (Boundary.martin D)
    X ∈ D ∧ ImageOf D (Cantor D) X ∧ IsMeasure D X U ∧ IsMeasure D X V ∧
      ¬ ProductTest D X X U V ∧ ¬ Square D X X U V ∧ ¬ Boundary.Internal D X X U V := by
  obtain ⟨e,h,_⟩ := Literature.joined_club m ad a
  obtain ⟨x,u,v,f,g⟩ := h
  exact ⟨x,e,u,v,f,g,fun j => f ((internal_iff m u v).mp j)⟩

theorem commonreal (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    TA.UA D ∧ OrdinalUA D ∧
      (∀ I J U V, I.IsOrdinal → J.IsOrdinal → IsMeasure D I U → IsMeasure D J V →
        ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) ∧
      ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D ∧ ClubPart D ∧
      ∃ K, OmegaOne D K ∧ Boundary.push D K (Boundary.martin D) (ck D K) = clubFilter D K ∧
        Literature.Obstruction D K (clubFilter D K) ∧
        let X := K ∪ degrees D
        let U := enlargeTo D X (clubFilter D K)
        let V := enlargeTo D X (Boundary.martin D)
        X ∈ D ∧ ImageOf D (Cantor D) X ∧ IsMeasure D X U ∧ IsMeasure D X V ∧
          ¬ ProductTest D X X U V ∧ ¬ Square D X X U V ∧ ¬ Boundary.Internal D X X U V := by
  have m := lr.1.1
  obtain ⟨a,b,c,d,e⟩ := relative w lr ad
  obtain ⟨_,k⟩ := first_uncountable m
  obtain ⟨p,_,h⟩ := Literature.clubexample m ad k
  exact ⟨a,b,fun _ _ _ _ => ordinal_pair w lr ad,c,d,e,Literature.club m ad,
    _,k,p,h,single_image m ad k⟩

end
end VerificationMaster.Goldberg
