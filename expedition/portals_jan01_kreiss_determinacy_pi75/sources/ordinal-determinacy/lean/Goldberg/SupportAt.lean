import Goldberg.Raw

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {M N O : Z}

theorem stream_unique (m : ModelsZF D) (k : K ∈ D) (b : B ∈ D)
    (e : ∀ t ∈ D, t ∈ B ↔ IsFunc omegaZ K t) : B = sequences D K := by
  ext t
  exact ⟨fun j => stream.mpr ⟨m.trans _ b j,(e _ (m.trans _ b j)).mp j⟩,
    fun j => (e _ (m.trans _ (sequences_in m k) j)).mpr (stream.mp j).2⟩

theorem dual_of_rep (p : RealCover D I P) (s : Represented D K fun x y => ev P x ∈ ev P y)
    (t : Represented D K fun x y => ev P x ∉ ev P y) :
    ∃ S ∈ D, ∃ T ∈ D, Dual (Cantor D) (sequences D K) I P S T := by
  obtain ⟨S,a,l⟩ := s
  obtain ⟨T,b,r⟩ := t
  exact ⟨_,a.old,_,b.old,p.2.1,fun _ i => im_iff.mp (p.2.2 i),
    ⟨fun _ j => a.typed j,a.limit⟩,⟨fun _ j => b.typed j,b.limit⟩,
    fun _ i _ j => ⟨l _ i _ j,r _ i _ j⟩⟩

theorem supported_at (m : ModelsZF D) (p : RankedCover D I P) :
    ∃ K ∈ D, SupportAt D I K := by
  obtain ⟨K,d,a,b⟩ := common_labels m p.2.1 p.2.2
  refine ⟨K,d.label,d.ord,_,sequences_in m d.label,?_,P,p.1.1,dual_of_rep p.1 a b⟩
  exact fun _ j => ⟨fun v => (stream.mp v).2,fun e => stream.mpr ⟨j,e⟩⟩

theorem support_enlarge (m : ModelsZF D) (d : Bound D L) (k : K ∈ D) (h : K ⊆ L)
    (p : SupportAt D I K) :
    ∃ P ∈ D, ∃ S ∈ D, ∃ T ∈ D, Dual (Cantor D) (sequences D L) I P S T := by
  obtain ⟨o,B,b,e,P,r,S,s,T,t,f,q,a,c,w⟩ := p
  have eq := stream_unique m k b e
  subst B
  have v : RealCover D I P := ⟨r,f,fun _ i => im_iff.mpr (q _ i)⟩
  exact ⟨_,r,dual_of_rep v (raise_labels
    ⟨_,⟨k,o,s,fun {z} j => a.1 z j,a.2⟩,fun _ i _ j => (w _ i _ j).1⟩ d h)
    (raise_labels ⟨_,⟨k,o,t,fun {z} j => c.1 z j,c.2⟩,fun _ i _ j => (w _ i _ j).2⟩ d h)⟩

end
end VerificationMaster.Goldberg
