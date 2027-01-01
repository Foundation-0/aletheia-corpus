import Literature.Digits
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

/-- Put z in column zero of a representative of y's degree. -/
theorem paired (m : ModelsZF D) (hy : y ∈ Cantor D) (hz : z ∈ degree D y) :
    ∃ v ∈ Cantor D, degree D v = degree D y ∧ col D (natZ 0) v = z := by
  let f := fun i : Z => if i = natZ 0 then z else y
  have zero := natZ_mem m 0
  have b := (mem_powers.mp hy).1
  obtain ⟨c,h⟩ := mem_sep.mp hz
  have k := (mem_powers.mp c).1
  have g : Fn D f := by unfold f; model
  let F := graphOn omegaZ f
  let v := joinReal D F
  have hv : v ∈ Cantor D := join_real m (graph_mem m m.omega_mem g)
  have a : ev F (natZ 0) = z := by simp [F,ev_graph (natZ_in_omega _),f]
  have e : ev F (natZ 1) = y := by simp [F,ev_graph (natZ_in_omega _),f,natZ_inj]
  have l : Computes v y := e ▸ (show Computes v (ev F (natZ 1)) from join_computes m (natZ_in_omega _))
  have r : col D (natZ 0) v = z := (unjoin m (natZ_in_omega _) (a.symm ▸ c)).trans a
  refine ⟨_,hv,(degree_equiv hv hy).mpr ⟨?_,l⟩,r⟩
  have tail : Nat.Primrec (fun n => n.unpair.2) := .right
  have flag : Nat.Primrec (fun n => if n.unpair.1 = 0 then 0 else 1) :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1))
  have o : Nat.RecursiveIn {oracle y} (oracle y) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply ((mix_prim 0).recursiveIn.comp
    (flag.recursiveIn.pair (((RecursiveIn.iff_nat.mp h).comp tail.recursiveIn).pair
      (o.comp tail.recursiveIn)))).of_eq
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, n = Nat.pair i j := ⟨_,_,(Nat.pair_unpair n).symm⟩
  have tr : ev F (natZ i) ∈ Cantor D := by
    change ev (graphOn omegaZ f) _ ∈ _
    rw [ev_graph (natZ_in_omega _)]
    unfold f
    split <;> assumption
  have bitEq : natZ (Nat.pair i j) ∈ v ↔ natZ j ∈ f (natZ i) := by
    have u := unjoin m (natZ_in_omega _) tr
    rw [ev_graph (natZ_in_omega i)] at u
    rw [← u,col,mem_sep,and_iff_right (natZ_in_omega _),num_eq m]
  by_cases q : i = 0
  · subst i
    simp [Seq.seq,oracle,mix,bit,bitEq,f]
  · simp [Seq.seq,oracle,mix,bit,bitEq,f,natZ_inj,q]

theorem picked (m : ModelsZF D) (ad : AD D) {σ : Strat} (s : strategyZ σ ∈ D)
    {P : Z → Prop} (h : AE (Boundary.martin D) P) :
    ∃ y ∈ Cantor D, Computes y (negative D (strategyZ σ)) ∧ P (degree D y) := by
  have v := martin m ad
  obtain ⟨d,t,a,r⟩ := ((martin_fine m v (negative_real m s)).and v h).get v
  obtain ⟨y,u,rfl⟩ := im_iff.mp t
  exact ⟨_,u,(mem_sep.mp a).2,r⟩

end Game

end
end UniversalDet.Literature
