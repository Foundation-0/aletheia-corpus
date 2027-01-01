import Goldberg.Transfer

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

namespace Report
variable (rp : Report D A R L K S H E)
include rp

theorem approach (b : x ∈ sequences D L) (e : t ∈ sequences D K)
    (c : Clusters A E x t) (q : z ∈ Cantor D) :
    ∃ v ∈ sequences D K, Approaches D A R E x z v := by
  have ar := rp.active
  have m := ar.model
  have k := ar.labels
  have h := rp.replies
  obtain ⟨X,Y,g,p⟩ := drift m ar.dc ar.ad k.1 k.2.1 ar.states h ar.samples
    (stream.mp b).1 (stream.mp e).1 rp.states rp.old rp.scores c q
  obtain ⟨i,j,f,l,z',_⟩ := id g
  have w := h.1
  obtain ⟨v,a,d⟩ := internal_limit m k.1 (b := packet H X Y)
    (by unfold packet; model) (flow_steady k.2.1 h g)
  refine ⟨v,a,?_⟩
  intro n t
  obtain ⟨n,rfl⟩ := omegaZ_cases t
  have o := (natural_bound m).ord
  have u : Soon fun r => SameTo (natZ n) (packet H X Y (natZ r)) v :=
    Soon.finite (p := fun i r => ev (packet H X Y (natZ r)) i = ev v i) t
      (fun _ l => d _ (o.mem_trans l t))
  obtain ⟨r,s⟩ := u
  have r' := natZ_in_omega (max r (n+1))
  have sub := (o.mem r').subset_of_mem (natZ_lt.mpr (show n < max r (n+1) by omega))
  obtain ⟨y,u,w',e'⟩ := rp.realizes_prefix _ (value f r') _ (value l r') _ t
  refine ⟨_,value f r',_,value l r',_,u,w',fun _ e => p _ r' _ (sub e),
    fun _ e => (z' _ r').2 _ (sub e),?_⟩
  intro i v
  exact (s _ (le_max_left _ _) _ v).symm.trans (e' _ v)
end Report

end
end VerificationMaster.Goldberg
