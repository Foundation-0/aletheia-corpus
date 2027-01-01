import SuslinSelect.Histories

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

def Describes (D s w : Z) :=
  ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, num D i j ∉ s ↔ ev w i = j

theorem negative_iff (m : ModelsZF D) (σ : Strat) (l : Pos) (a : j ∈ omegaZ) :
    num D (natZ (Stronger.Cone.code l)) j ∉ negative D (strategyZ σ) ↔ (σ l).val = j := by
  obtain ⟨i,rfl⟩ := omegaZ_cases a
  have p := negative_zero m σ l i
  rw [num_eq m,←val_spec, natZ_inj,eq_comm]
  exact (by simp [bit] : _ ↔ bit (negative D (strategyZ σ))
    (Nat.pair (Stronger.Cone.code l) i) = 0).trans p

theorem describe (m : ModelsZF D) (w' : w ∈ sequences D omegaZ) (b : s ∈ Cantor D)
    (e : Describes D s w) : negative D (table D w) = s := by
  have f := table_typed m w'
  have h := (table_fn m).val (stream.mp w').1
  obtain ⟨σ,g⟩ := graph_strategy m f
  ext n
  by_cases a : n ∈ omegaZ
  · obtain ⟨k,rfl⟩ := omegaZ_cases a
    obtain ⟨l,v⟩ := number_onto k.unpair.1
    have t : (σ l).val = ev w (natZ (Stronger.Cone.code l)) := by
      exact ((table_entry m w' l).mp (by rw [←g]; exact (strategyZ_at _ _ _).mpr rfl)).symm
    have u := (negative_iff m σ l (natZ_in_omega k.unpair.2)).trans
      ((congrArg (· = natZ k.unpair.2) t).to_iff.trans
      (e _ (natZ_in_omega _) _ (natZ_in_omega _)).symm)
    rw [v,num_eq m,Nat.pair_unpair,g] at u
    exact not_iff_not.mp u
  exact iff_of_false (fun v => a ((mem_powers.mp (negative_real m h)).2 v))
    (fun v => a ((mem_powers.mp b).2 v))

theorem describe_exists (m : ModelsZF D) (f : IsFunc (Positions D omegaZ) omegaZ F)
    (a : s ∈ Cantor D) (e : negative D F = s) :
    ∃ w ∈ sequences D omegaZ, Describes D s w ∧ table D w = F := by
  obtain ⟨σ,rfl⟩ := graph_strategy m f
  let w := (prod omegaZ omegaZ).sep fun z => num D (left z) (right z) ∉ s
  have b := (mem_powers.mp a).1
  have t := table_mem m
  have r : w ∈ D := by
    apply Rel.sep m (m.product m.omega_mem m.omega_mem)
    unfold num left right
    model
  have p (l : Pos) (j) :
      pair (natZ (Stronger.Cone.code l)) j ∈ w ↔ (σ l).val = j := by
    rw [show w = _ from rfl, mem_sep,pair_mem_prod,left_pair,right_pair,←e]
    constructor
    · exact fun d => (negative_iff m _ _ d.1.2).mp d.2
    rintro rfl
    exact ⟨⟨natZ_in_omega _,(σ l).property⟩,(negative_iff m _ _ (σ l).property).mpr rfl⟩
  have fn : IsFunc omegaZ omegaZ w := by
    refine ⟨sep_subset,?_⟩
    intro i h
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    obtain ⟨l,rfl⟩ := number_onto n
    exact ⟨_,(p l _).mpr rfl,fun _ v => ((p l _).mp v).symm⟩
  have old := stream.mpr ⟨r,fn⟩
  have val (l : Pos) : ev w (natZ (Stronger.Cone.code l)) = (σ l).val :=
    ev_eq (isFunc_iff.mp fn).2.1 ((p l _).mpr rfl)
  refine ⟨_,old,?_,?_⟩
  · intro i h j k
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    obtain ⟨l,rfl⟩ := number_onto n
    rw [←e,negative_iff m σ l k,val]
  ext z
  constructor
  · intro h
    obtain ⟨x,k,y,_,rfl⟩ := mem_prod.mp ((table_typed m old).1 h)
    obtain ⟨l,rfl⟩ := Companion.as_list k
    exact (strategyZ_at _ _ _).mpr ((val l).symm.trans ((table_entry m old _).mp h))
  intro h
  obtain ⟨x,k,y,_,rfl⟩ := mem_prod.mp (f.1 h)
  obtain ⟨l,rfl⟩ := Companion.as_list k
  exact (table_entry m old _).mpr ((val l).trans ((strategyZ_at _ _ _).mp h))

end
end VerificationMaster.SuslinSelect
