import Standard.Transfer

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit
variable {Ω : Cardinal.{0}} {U V A : Z} {j : Z → Z} {S : Z → Prop}

theorem predicate (e : Elementary S U V j) {x : Z} (h : x ∈ U) : S x ↔ S (j x) :=
  e.2 1 (.pred 0) (fun _ => x) (fun _ => h)

/-- Tag the enumeration graph itself. Its first component forces movement to a
different member even if two structures have the same underlying domain. -/
theorem from_predicate (v : Vopenka Ω) : StructureVopenka Ω := by
  refine ⟨v.1,?_⟩
  intro A a
  obtain ⟨f⟩ := size_iff.mp a.2.1
  let P (z : Z) := ∃ i, z = pair i.val (f i).val
  obtain ⟨κ,hκ,_,get⟩ := v.2 P
  let i : Ω.ord.toZFSet := ⟨κ.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr hκ⟩
  have hp := (base_zf v.1).ordered (base_ord _ hκ) (a.1 (f i).property)
  obtain ⟨η,hη,h,_⟩ := limit_above v.1 (mem_vonNeumann.mp hp)
  have b := mem_vonNeumann.mpr h
  have u := isTransitive_vonNeumann η
  have k : κ < η := by
    simpa only [Ordinal.rank_toZFSet] using mem_vonNeumann.mp (fst_in u b)
  obtain ⟨ζ,_,j,e,m⟩ := get η k hη
  have w := isTransitive_vonNeumann ζ
  obtain ⟨l,t⟩ := (predicate e b).mp ⟨i,rfl⟩
  rw [e.ordered u w (fst_in u b) (snd_in u b) b] at t
  obtain ⟨p,q⟩ := pair_inj.mp t
  have ne : i ≠ l := by
    rintro rfl
    have s : j κ.toZFSet = κ.toZFSet := p
    exact k.asymm (Ordinal.toZFSet_mem_toZFSet_iff.mp (s ▸ m.2 : η.toZFSet ∈ κ.toZFSet))
  obtain ⟨M,_,hm⟩ := a.2.2 _ (f i).property
  obtain ⟨N,_,hn⟩ := a.2.2 _ (f l).property
  refine ⟨M,N,hm.symm ▸ (f i).property,hn.symm ▸ (f l).property,?_,j,
    restriction e u w (hm.symm ▸ snd_in u b) (by rw [hm,hn,q])⟩
  rintro rfl
  exact ne (f.injective (Subtype.ext (hm.symm.trans hn)))

end
end UniversalDet.Standard
