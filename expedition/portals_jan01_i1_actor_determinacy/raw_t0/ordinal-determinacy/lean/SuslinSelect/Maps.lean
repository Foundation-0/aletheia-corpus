import SuslinSelect.Replies
import SuslinSelect.Compose

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

theorem col_mem (m : ModelsZF D) (n : ℕ) (a : x ∈ Cantor D) :
    col D (natZ n) x ∈ Cantor D :=
  mem_powers.mpr ⟨(col_fn m (natZ_mem m n)).val (mem_powers.mp a).1,sep_subset⟩

theorem RealLim.column {f : ℕ → Z} (m : ModelsZF D) (n : ℕ) (h : RealLim f x) :
    RealLim (fun i => col D (natZ n) (f i)) (col D (natZ n) x) := by
  intro j a
  exact (h _ (num_mem m (natZ_in_omega n) a)).map fun _ z => by simp only [col,mem_sep,z]

theorem DataLim.player {f : ℕ → Z} (r : Seat) (h : DataLim f x) :
    RealLim (fun i => side r (f i)) (side r x) := by
  intro i a
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  exact (h _ (natZ_in_omega (playerIndex r n))).map fun _ z => by rw [side_nat,side_nat,z]

theorem link_col (m : ModelsZF D) (n : ℕ) (a : x ∈ Cantor D) (b : y ∈ Cantor D)
    (e : i ∈ omegaZ) (g : j ∈ omegaZ) :
    num D i j ∈ link D (natZ n) x y ↔
      j ∈ (if i = natZ 0 then natZ n else if i = natZ 1 then x else y) := by
  let F := graphOn omegaZ fun k => if k = natZ 0 then natZ n else if k = natZ 1 then x else y
  have t : ev F i ∈ Cantor D := by
    rw [ev_graph e]
    split
    · exact tag_real m n
    split <;> assumption
  rw [link,left_pair,right_pair,CodesAD.triple]
  change num D i j ∈ joinReal D F ↔ _
  have u := unjoin m e t
  rw [ev_graph e] at u
  rw [←u,col,mem_sep,and_iff_right g]

theorem RealLim.linked {f g : ℕ → Z} (m : ModelsZF D) (n : ℕ)
    (a : x ∈ Cantor D) (b : y ∈ Cantor D)
    (l : RealLim f x) (r : RealLim g y) (v : Soon fun i => f i ∈ Cantor D ∧ g i ∈ Cantor D) :
    RealLim (fun i => link D (natZ n) (f i) (g i)) (link D (natZ n) x y) := by
  intro i h
  obtain ⟨k,rfl⟩ := omegaZ_cases h
  have e := natZ_in_omega k.unpair.1
  have j := natZ_in_omega k.unpair.2
  refine (v.both ((l _ j).both (r _ j))).map ?_
  rintro w ⟨⟨q,d⟩,p,t⟩
  have o := link_col m n q d e j
  have u := link_col m n a b e j
  rw [num_eq m,Nat.pair_unpair] at o u
  rw [o,u]
  split
  · exact Iff.rfl
  split <;> assumption

theorem Bound.lift (d : Bound D K) (v : p ∈ sequences D omegaZ) : p ∈ sequences D K := by
  obtain ⟨a,h⟩ := stream.mp v
  refine stream.mpr ⟨a,?_,h.2⟩
  intro z t
  obtain ⟨i,b,j,c,rfl⟩ := mem_prod.mp (h.1 t)
  exact pair_mem_prod.mpr ⟨b,d.omega c⟩

end
end VerificationMaster.SuslinSelect
