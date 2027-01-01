import MLLift

/-! Both universal verdicts and nonlinearity in the same restoration as the
    pinned joint theorem. All rank and cardinal comparisons refer to W. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open Boundary ZFSet Search.Code Search.Code.Small Forcing Measure TA Iteration
open Construction Foundations Companion ClubGame Descent
variable {D W K G A U : Z} {Ω : Cardinal.{0}} {κ : Ord}

def Simultaneous (D W I : Z) :=
  ∃ M, D ⊆ M ∧ M ⊆ W ∧ ∃ A ∈ W, IsFunc I (powers W I) A ∧
    ∀ B ∈ W, B.Nonempty → NamedFamily M W B → TailFamily W I B →
      Patterns W I A B

def Restoration (D W I : Z) :=
  WellOrdered (OrdNormal D I) (Mitchell D I) ∧
  ∃ A ∈ W, IsFunc I (powers W I) A ∧
    ∀ V, OrdNormal W I V → Conclusion D W I A V

theorem simultaneous (a : Actual D W G) (c : CardinalIn W κ)
    (big : Ordinal.omega0 < κ) (reg : RegularBound W κ) :
    Simultaneous D W κ.toZFSet :=
  from_transport a c big reg (a.transport (Relabel.all_lifts a) big)

theorem restoration (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (c : CardinalIn W κ) (big : Ordinal.omega0 < κ) (u : OrdNormal W κ.toZFSet U) :
    Restoration D W κ.toZFSet :=
  restoration_of_transport j a c big u (a.transport (Relabel.all_lifts a) big)

def Mate (D W I U : Z) :=
  ∃ V, OrdNormal W I V ∧ U ≠ V ∧ U ∩ powers D I = V ∩ powers D I ∧
    (∃ r ∈ W, AtRank W I U r ∧ AtRank W I V r) ∧
    ¬ Mitchell W I U V ∧ ¬ Mitchell W I V U

theorem incomparable (w : ModelsZF W) (c : CardinalIn W κ) (big : Ordinal.omega0 < κ)
    (t : Conclusion D W κ.toZFSet A U) : Mate D W κ.toZFSet U := by
  obtain ⟨_,_,_,_,r,hr,rankU,B,_,u,defn,anti,pats,_⟩ := t
  have i : ∅ ∈ κ.toZFSet := by
    simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans big)
  obtain ⟨X,x,hx⟩ := pats ∅ (mem_powers.mpr
    ⟨w.empty,fun _ h => (notMem_empty _ h).elim⟩)
  obtain ⟨Y,y,hy⟩ := pats _ (mem_powers.mpr ⟨c.1,fun _ h => h⟩)
  have ne : X ≠ Y := by
    intro eq
    exact notMem_empty _ ((hx ∅ i).mpr (eq.symm ▸ (hy ∅ i).mp i))
  have pick : ∃ V ∈ B, U ≠ V := by
    by_cases e : U = X
    · exact ⟨Y,y,e.symm ▸ ne⟩
    exact ⟨X,x,e⟩
  obtain ⟨V,v,d⟩ := pick
  obtain ⟨n,eq,rankV⟩ := (defn _).mp v
  exact ⟨V,n,d,eq.symm,⟨r,hr,rankU,rankV⟩,anti U u V v,anti V v U u⟩

def Results (D W : Z) :=
  ∀ κ : Ord, CardinalIn W κ → Ordinal.omega0 < κ →
    (RegularBound W κ → Simultaneous D W κ.toZFSet) ∧
    ∀ U, OrdNormal W κ.toZFSet U →
      Restoration D W κ.toZFSet ∧ Mate D W κ.toZFSet U

theorem results (j : Integration.Joint Ω D K W) (b : Limit.Basis D) : Results D W := by
  obtain ⟨G,a⟩ := existsActual j b
  intro κ c big
  refine ⟨simultaneous a c big,?_⟩
  intro U u
  have r := restoration j a c big u
  obtain ⟨A,_,_,all⟩ := r.2
  exact ⟨r,incomparable j.zfc.1 c big (all U u)⟩

theorem main (v : Vopenka Ω) (h : Berkeley.TowerTheorem)
    (neeman : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    ∃ D K W, Integration.Joint Ω D K W ∧ Results D W := by
  obtain ⟨D,K,W,j,b⟩ := jointWithBasis v h neeman
  exact ⟨D,K,W,j,results j b⟩

#print axioms simultaneous
#print axioms restoration
#print axioms incomparable
#print axioms main
end
end UniversalDet.MitchellChoice
