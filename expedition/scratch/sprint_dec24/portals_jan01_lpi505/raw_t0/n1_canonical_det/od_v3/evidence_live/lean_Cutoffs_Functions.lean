import Cutoffs.Basic
import Boundary.Uniform
import UniversalDet.MeasureTrace
import Comparison.Ranks

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- The raw ultrafilter formulation does not assume countable completeness. -/
structure FilterOn (D I U : Z) : Prop where
  internal : U ∈ D
  subsets : U ⊆ powers D I
  unit : I ∈ U
  proper : ∅ ∉ U
  upward : ∀ A ∈ U, ∀ B ∈ powers D I, A ⊆ B → B ∈ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  decides : ∀ A ∈ powers D I, A ∈ U ∨ I \ A ∈ U

def Measurable (D : Z) (β : Ord) :=
  Ordinal.omega0 < β ∧ CardinalIn D β ∧ ∃ U, FilterOn D β.toZFSet U ∧
    (∀ x ∈ β.toZFSet, ({x} : Z) ∉ U) ∧ CompleteBelow D β.toZFSet U

theorem FilterOn.measure (m : ModelsZF D) (u : FilterOn D I U) (big : omegaZ ∈ I)
    (h : CompleteBelow D I U) : IsMeasure D I U := by
  refine ⟨⟨u.subsets,u.unit,u.proper,u.upward,u.inter,u.decides,?_⟩,u.internal⟩
  intro f hf a
  have fi : IsFunc omegaZ U (seqZ f) := play_isFunc (X := U) (fun n => ⟨f n,a n⟩)
  obtain ⟨S,t,k⟩ := h _ big _ hf fi
  apply u.upward _ t _ (mem_powers.mpr ⟨Measure.meet_mem m (mem_powers.mp (u.subsets u.unit)).1
    u.internal hf a,sep_subset⟩)
  exact fun _ b => mem_sep.mpr ⟨(mem_powers.mp (u.subsets t)).2 b,
    fun n => k _ (natZ_in_omega n) _ ((seqZ_apply f n _).mpr rfl) b⟩

theorem measurable_iff (m : ModelsZF D) :
    Measurable D β ↔ Ordinal.omega0 < β ∧ CardinalIn D β ∧ ∃ U, IsMeasure D β.toZFSet U ∧
      (∀ x ∈ β.toZFSet, ({x} : Z) ∉ U) ∧ CompleteBelow D β.toZFSet U := by
  constructor
  · rintro ⟨b,c,U,u,t,k⟩
    exact ⟨b,c,U,u.measure m (Ordinal.toZFSet_mem_toZFSet_iff.mpr b) k,t,k⟩
  rintro ⟨b,c,U,u,t,k⟩
  exact ⟨b,c,U,⟨u.internal,u.onAlgebra,u.unit,u.proper,u.upward,u.inter,u.decides⟩,t,k⟩

namespace Normalize

def maps (D I : Z) := (powers D (prod I I)).sep (IsFunc I I)
def desc (D I U : Z) := (prod (maps D I) (maps D I)).sep fun p =>
  ∃ F ∈ maps D I, ∃ G ∈ maps D I, p = pair F G ∧ AE U fun i => ev G i ∈ ev F i

theorem mapping : F ∈ maps D I ↔ F ∈ D ∧ IsFunc I I F := by
  rw [maps,mem_sep,mem_powers]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.1⟩,a.2⟩⟩

theorem edge (f : F ∈ maps D I) (g : G ∈ maps D I) :
    pair F G ∈ desc D I U ↔ AE U fun i => ev G i ∈ ev F i := by
  constructor
  · intro a
    obtain ⟨x,_,y,_,e,t⟩ := (mem_sep.mp a).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact t
  exact fun a => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨f,g⟩,_,f,_,g,rfl,a⟩

theorem maps_mem (m : ModelsZF D) (hi : I ∈ D) : maps D I ∈ D :=
  Rel.sep m (m.power _ (m.product hi hi)) (by zf)

theorem no_path (m : ModelsZF D) (u : IsMeasure D I U) :
    NoPath D (maps D I) (desc D I U) := by
  intro w hw h
  have r := play_isFunc w
  have eq (n : ℕ) : ev (playZ w) (natZ n) = (w n).val :=
    ev_eq (isFunc_iff.mp r).2.1 ((seqZ_apply _ _ _).mpr rfl)
  let P (n i : Z) := ev (ev (playZ w) (insert n n)) i ∈ ev (ev (playZ w) n) i
  have a : AE U fun i => ∀ n ∈ omegaZ, P n i := by
    apply AE.count m u (omega_small m (X := omegaZ) (fun _ t => t)) (P := P)
    · unfold P; uniform
    intro n b
    obtain ⟨j,rfl⟩ := omegaZ_cases b
    unfold P
    simp only [← natZ_step,eq]
    exact (edge (w j).property (w (j+1)).property).mp (h j)
  obtain ⟨i,_,l⟩ := a.get u
  obtain ⟨x,⟨n,rfl⟩,min⟩ := ZFSet.mem_wf.has_min
    {x : Z | ∃ n : ℕ, ev (ev (playZ w) (natZ n)) i = x} ⟨_,0,rfl⟩
  exact min _ ⟨n+1,rfl⟩ (by rw [natZ_step]; exact l _ (natZ_in_omega n))

theorem minimal (m : ModelsZF D) (dc : DC D) (u : IsMeasure D I U)
    (P : Z → Prop) (h : ∃ F ∈ maps D I, P F) :
    ∃ F ∈ maps D I, P F ∧ ∀ G ∈ maps D I, P G → ¬ AE U fun i => ev G i ∈ ev F i := by
  have hs := maps_mem m (dom u)
  have hu := u.internal
  have hr : desc D I U ∈ D := Rel.sep m (m.product hs hs) (by model)
  obtain ⟨_,_,r,_,k⟩ := rank_exists m dc hs hr (no_path m u)
  obtain ⟨F,a,t⟩ := h
  obtain ⟨x,⟨G,b,c,rfl⟩,lo⟩ := ZFSet.mem_wf.has_min
    {x : Z | ∃ G ∈ maps D I, P G ∧ ev r G = x} ⟨_,F,a,t,rfl⟩
  exact ⟨G,b,c,fun H d s e =>
    lo _ ⟨H,d,s,rfl⟩ (k.decreases ((edge b d).mpr e) (entry k.fn b) (entry k.fn d))⟩

end Normalize

end
end UniversalDet.Cutoffs
