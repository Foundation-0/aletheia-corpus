import Goldberg.Visible

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def ClosedEdges (D L R : Z) :=
  ∀ x ∈ sequences D L, ∀ z ∈ Cantor D, ∀ y ∈ sequences D L,
    (∀ n ∈ omegaZ, ∃ a ∈ sequences D L, ∃ b ∈ Cantor D, ∃ c ∈ sequences D L,
      pair (pair a b) c ∈ R ∧ SameTo n x a ∧ Prefix b z n ∧ SameTo n y c) →
    pair (pair x z) y ∈ R

def Postfixed (D R A : Z) :=
  ∀ x ∈ A, ∀ z ∈ Cantor D, ∃ y ∈ A, pair (pair x z) y ∈ R

def survives (D L R : Z) := (sequences D L).sep fun x =>
  ∃ A ∈ powers D (sequences D L), x ∈ A ∧ Postfixed D R A

theorem survives_old (m : ModelsZF D) (l : L ∈ D) (r : R ∈ D) :
    survives D L R ∈ D := by
  have c := cantor_mem m
  have a := sequences_in m l
  have b := m.power _ a
  apply Rel.sep m a
  unfold Postfixed
  model

theorem survives_greatest (a : A ∈ D) (u : A ⊆ sequences D L) (s : Postfixed D R A) :
    A ⊆ survives D L R :=
  fun _ i => mem_sep.mpr ⟨u i,_,mem_powers.mpr ⟨a,u⟩,i,s⟩

theorem survives_step : Postfixed D R (survives D L R) := by
  intro x j z e
  obtain ⟨_,A,g,t,s⟩ := mem_sep.mp j
  obtain ⟨y,b,q⟩ := s _ t _ e
  obtain ⟨a,u⟩ := mem_powers.mp g
  exact ⟨_,survives_greatest a u s b,q⟩

def passing (D L K A E : Z) := (sequences D L).sep fun x =>
  ∃ t ∈ sequences D K, Clusters A E x t

theorem passing_old (m : ModelsZF D) (l : L ∈ D) (d : K ∈ D) (a : A ∈ D) (e : E ∈ D) :
    passing D L K A E ∈ D := by
  have w := m.omega_mem
  have b := sequences_in m d
  apply Rel.sep m (sequences_in m l)
  unfold Clusters SameTo
  model


namespace Report
variable (rp : Report D A R L K S H E)
include rp

theorem preserve (c : ClosedEdges D L R) : Postfixed D R (passing D L K A E) := by
  intro x a z q
  obtain ⟨b,t,e,h⟩ := mem_sep.mp a
  obtain ⟨v,l,p⟩ := rp.approach b e h q
  have u := rp.see p
  have g := rp.state l u
  refine ⟨visible D v,mem_sep.mpr ⟨g,_,l,?_⟩,c _ b _ q _ g ?_⟩
  · intro n i
    obtain ⟨_,_,_,_,_,j,_,_,_,f,s⟩ := u _ i
    exact ⟨_,j,f,s⟩
  intro n i
  obtain ⟨_,f,_,j,_,y,r,d,s,k,_⟩ := u _ i
  exact ⟨_,rp.states f,_,j,_,rp.states y,r,d,s,k⟩

end Report

end
end VerificationMaster.Goldberg
