import Foundations.Sections

/-! The canonical list of a square from Limit.Packing. Its entries
are absolute when the ordinal and the length agree. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Search.Code.Listing Limit.Packing Iteration
variable {M V K P D F G A : Z} {γ : Ord} {ι : Type}

def Ordered (M K P D F : Z) :=
  IsFunc D P F ∧ ∀ i ∈ D, ∃ A ∈ M, Unused P i F A ∧ ∃ x ∈ A, Best K A x ∧ pair i x ∈ F

theorem ordered_code (k p d f : ι) :
    Expressible (fun M v => Ordered M (v k) (v p) (v d) (v f)) := by
  unfold Ordered Unused Best Below Limit.Packing.Row Limit.Packing.Le
  firstOrder

theorem canonical (o : D.IsOrdinal) (p : Ordered M K P D F)
    (q : Ordered V K P D G) : F = G := by
  have eq : ∀ i ∈ D, ∀ x, pair i x ∈ F ↔ pair i x ∈ G := by
    intro i
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hi x
      obtain ⟨A,_,a,y,_,u,k⟩ := p.2 _ hi
      obtain ⟨B,_,b,z,_,v,l⟩ := q.2 _ hi
      have r := a.change (g := G) (fun j hj x _ => ih j hj (o.isTransitive _ hi hj) x)
      have e : A = B := by
        ext w
        exact ⟨fun h => (b.2 _ (r.1 _ h)).mpr ((r.2 _ (r.1 _ h)).mp h),
          fun h => (r.2 _ (b.1 _ h)).mpr ((b.2 _ (b.1 _ h)).mp h)⟩
      subst B
      obtain rfl := best_unique u v
      exact ⟨fun h => (isFunc_unique p.1 k h) ▸ l,fun h => (isFunc_unique q.1 l h) ▸ k⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,a,x,_,rfl⟩ := mem_prod.mp (p.1.1 h)
    exact (eq _ a _).mp h
  intro h
  obtain ⟨i,a,x,_,rfl⟩ := mem_prod.mp (q.1.1 h)
  exact (eq _ a _).mpr h

theorem enumerate (m : ModelsZF M) (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ) :
    ∃ D ∈ M, D.IsOrdinal ∧ D ⊆ γ.toZFSet ∧ ∃ F ∈ M,
      Ordered M γ.toZFSet (prod γ.toZFSet γ.toZFSet) D F ∧
        Covers D (prod γ.toZFSet γ.toZFSet) F := by
  let K := γ.toZFSet
  have ord := isOrdinal_toZFSet γ
  let s := selector m card.1 ord
  obtain ⟨D,hd,F,hf,p,eq,c⟩ := listing m (m.product card.1 card.1) s
  have d := ordinal_iff.mp p.1
  have uniq (i j x : Z) (u : pair i x ∈ F) (v : pair j x ∈ F) : i = j :=
    index_unique s ((eq _ _).mp u) ((eq _ _).mp v)
  have sub : D ⊆ K := by
    rcases d.mem_trichotomous ord with lt|e|gt
    · exact ord.isTransitive _ lt
    · exact e ▸ (fun _ k => k)
    obtain ⟨t,ht,r⟩ := bounded ord p gt uniq
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
    rw [← Ordinal.toZFSet_add_one] at r
    have h := (card.limit m big).succ_lt hi
    have b := low m card.1 h
    have back := reverse_list m card.1 (m.product b b) hf uniq r
    obtain ⟨a,ha,f,a',u,k⟩ := Iteration.packs m card big _ h _ h
    have w : Lists M a.toZFSet (prod (i+1).toZFSet (i+1).toZFSet) := ⟨f,a',u,k⟩
    exact ((w.chain back m (low m card.1 ha) (m.product b b) card.1).contra m card ha).elim
  refine ⟨_,hd,d,sub,_,hf,⟨p.2.1,?_⟩,c⟩
  intro i hi
  obtain ⟨A,ha,a,x,hx,g,r⟩ := p.2.2 i hi
  change pair A x ∈ picks M K at g
  unfold picks at g
  exact ⟨_,ha,a,_,hx,(pair_filterPairs.mp g).2,r⟩

end
end UniversalDet.Foundations.Join
