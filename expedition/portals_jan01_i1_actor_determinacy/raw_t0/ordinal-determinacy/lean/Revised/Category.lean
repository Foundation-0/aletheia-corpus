import Category.Consequences

/-! Cantor nonmeagerness and the local consequence of the Baire
property needed for the difference argument. -/
namespace UniversalDet.Revised.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary
open Stronger.Category Stronger.Category.Consequences
variable {D A : Z}

theorem cantor (m : ModelsZF D) : ¬ Meager D (Cantor D) := by
  intro h
  have e : (∅ : Z) ∈ Cantor D :=
    mem_powers.mpr ⟨m.empty,fun _ t => (notMem_empty _ t).elim⟩
  obtain ⟨_,a,_,b⟩ := baire m (natZ_in_omega 0) e h
  exact b a

theorem cylinder (m : ModelsZF D) (ad : AD D) (h : A ∈ powers D (Cantor D))
    (large : ¬ Meager D A) : ∃ n ∈ omegaZ, ∃ x ∈ Cantor D,
      Meager D ((Cantor D).sep fun y => prefixEq n x y ∧ y ∉ A) := by
  obtain ⟨ha,sub⟩ := mem_powers.mp h
  rcases decision m ad (fun u _ => u ∈ A) (by model) with
    ⟨n,hn,x,hx,y,hy,B,b,e⟩|⟨B,b,e⟩
  · obtain ⟨F,hf,fn,d,c⟩ := b
    refine ⟨n,hn,x,hx,F,hf,fn,d,?_⟩
    intro u hu
    obtain ⟨a,t,v⟩ := mem_sep.mp hu
    apply c
    by_contra k
    obtain ⟨C,f,p⟩ := e u a t k
    obtain ⟨w,hw,g,l⟩ := baire m hn hy f
    exact v (p w hw g l)
  obtain ⟨u,hu,r⟩ := avoid_meager large b
  obtain ⟨C,c,p⟩ := e u (sub hu) initial r
  obtain ⟨v,hv,t⟩ := avoid_meager large c
  exact (p v (sub hv) initial t hv).elim

end
end UniversalDet.Revised.Category
