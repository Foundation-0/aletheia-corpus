import UniversalDet.MeasureCoding

/-! Arbitrarily long ordinal-indexed lists with wellorderable range.
The input list belongs to D. We build the actual function of indices,
transport it through the ordinal product coding and recover the same
list by composition in J. -/
namespace UniversalDet.Measure
noncomputable section
open ZFSet Search.Code Iteration
variable {D J B F I R T : Z} {q : Z → Z} {α β : Ord}

def indices (I T B F R : Z) :=
  filterPairs (prod I T) fun x i => ∃ U ∈ B, pair x U ∈ R ∧ pair i U ∈ F

theorem indices_mem (m : ModelsZF D) (hi : I ∈ D) (ht : T ∈ D) (hb : B ∈ D)
    (hf : F ∈ D) (hr : R ∈ D) : indices I T B F R ∈ D := by
  let k := fun j : Fin 3 => some (some (some j))
  have p : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
    ∃ U ∈ v (k 0), pair (v (some none)) U ∈ v (k 1) ∧ pair (v none) U ∈ v (k 2)) := by
    firstOrder
  obtain ⟨φ,hφ⟩ := p
  have hv : InModel D ![B,R,F] := by intro j; fin_cases j; exact hb; exact hr; exact hf
  have b := m.product hi ht
  apply m.filter b _ _ hv φ
  intro x hx i h j hj
  exact hφ _ m.trans _ (bindVar i (bindVar x (bindVar j ![B,R,F])))
    (((hv.cons (m.trans _ b hj)).cons hx).cons h)

theorem indices_iff {x i : Z} (bnd : ∀ x ∈ I, q x ∈ B) :
    pair x i ∈ indices I T B F (graphOn I q) ↔ x ∈ I ∧ i ∈ T ∧ pair i (q x) ∈ F := by
  rw [indices,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨⟨hx,hi⟩,U,_,a,b⟩
    exact ⟨hx,hi,(pair_graphOn.mp a).2 ▸ b⟩
  · rintro ⟨hx,hi,p⟩
    exact ⟨⟨hx,hi⟩,_,bnd x hx,pair_graphOn.mpr ⟨hx,rfl⟩,p⟩

theorem indices_function (bnd : ∀ x ∈ I, q x ∈ B) (f : Onto T B F)
    (one : ∀ i k U : Z, pair i U ∈ F → pair k U ∈ F → i = k) :
    IsFunc I T (indices I T B F (graphOn I q)) := by
  refine ⟨by unfold indices filterPairs; exact sep_subset,?_⟩
  intro x hx
  obtain ⟨i,hi,a⟩ := f.2 _ (bnd x hx)
  exact ⟨i,(indices_iff bnd).mpr ⟨hx,hi,a⟩,fun k h =>
    one _ _ _ ((indices_iff bnd).mp h).2.2 a⟩

theorem indices_recover (bnd : ∀ x ∈ I, q x ∈ B) (f : Onto T B F) :
    compose I T B (indices I T B F (graphOn I q)) F = graphOn I q := by
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,U,_,rfl,i,_,a,b⟩ := mem_pairSep.mp h
    exact pair_graphOn.mpr ⟨hx,isFunc_unique f.1 b ((indices_iff bnd).mp a).2.2⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp h
    obtain ⟨i,hi,a⟩ := f.2 _ (bnd x hx)
    exact pair_mem_compose.mpr ⟨hx,bnd _ hx,i,hi,(indices_iff bnd).mpr ⟨hx,hi,a⟩,a⟩

theorem OrdinalEquality.recovers (eq : OrdinalEquality D J)
    (m : ModelsZF D) (n : ModelsZF J) (sub : J ⊆ D)
    (ha : α.toZFSet ∈ J) (hb : β.toZFSet ∈ J) (hB : B ∈ J) (hf : F ∈ J)
    (f : Onto β.toZFSet B F) (one : ∀ i k U : Z, pair i U ∈ F → pair k U ∈ F → i = k)
    (bnd : ∀ x ∈ α.toZFSet, q x ∈ B) (hg : graphOn α.toZFSet q ∈ D) :
    graphOn α.toZFSet q ∈ J := by
  have funT := indices_function bnd f one
  have h := indices_mem m (sub ha) (sub hb) (sub hB) (sub hf) hg
  have code := eq.relation m n sub ha hb h funT.1
  have g := n.compose_mem ha hb hB code hf
  rwa [indices_recover bnd f] at g

end
end UniversalDet.Measure
