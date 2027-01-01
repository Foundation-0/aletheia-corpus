import VerificationMaster.Small

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


open Foundations Foundations.Hull Comparison.Hull Limit.Packing
theorem compress (m : ModelsZFC M) (x : X ∈ M) (t : X.IsTransitive) (b : Full M X)
    (sk : Sieve.supercompact (Sieve.inside M) δ.toZFSet)
    (a : δ.toZFSet ∈ X) (L : List Z) (p : ∀ i ∈ L, i ∈ X) :
    ∃ D ∈ M, D.IsTransitive ∧ Full M D ∧ Fits M δ.toZFSet D ∧
      ∃ j, graphOn D j ∈ M ∧ Elementary (fun _ => False) D X j ∧
      (∃ α : Ord, α.toZFSet ∈ D ∧ j α.toZFSet = δ.toZFSet ∧ ∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) ∧
        ∀ i ∈ L, ∃ r ∈ D, j r = i := by
  let W := room (space M X)
  have w := room_mem m.1 (space_mem m.1 x)
  have i : X ⊆ W := fun _ a => incl (letter a)
  obtain ⟨U,v⟩ := samples m w sk
  have k := v.law
  have z : δ.toZFSet ⊆ W := fun _ h => i (t _ a h)
  have gt : omegaZ ∈ δ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (uncountable m.1 sk.1)
  have r := (v.requires m.1 (ready m x)).and k <|
    (v.contains gt (fun _ h => z ((isOrdinal_toZFSet _).isTransitive _ gt h))).and k <|
    (v.initial m.1 sk.1.1.1.1 z).and k <|
    (v.fine _ (i a)).and k <|
    (v.many L (fun _ h => i (p _ h))).and k <|
    (v.traces m x b i).and k v.small
  obtain ⟨H,h,r,y,d,l,f,g,q⟩ := r.get k
  have hm := (mem_powers.mp h).1
  have s : H ∩ X ⊆ X := fun _ c => (mem_inter.mp c).2
  have u := witnesses m.1 x (fun _ h => y _ h) r
  have e := trace_extensional t s u
  have j := m.1.intersection hm x
  refine ⟨_,(internal m j).1,transitive _,full m x hm g,
    size m j e (subfits m.1 q j (fun _ c => (mem_inter.mp c).1)),_,
    inverse m j e,elementary t s u,first e t l a d,?_⟩
  intro y hy
  have z : y ∈ H ∩ X := mem_inter.mpr ⟨f _ hy,p _ hy⟩
  exact ⟨_,mem_model.mpr ⟨_,z,rfl⟩,uncollapse_collapse e z⟩

end
end VerificationMaster.SC
