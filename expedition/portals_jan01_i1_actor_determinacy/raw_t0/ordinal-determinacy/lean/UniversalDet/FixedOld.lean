import UniversalDet.FixedTrace

/-!
# A countable trace of the table belongs to the ground

For a nonempty subset of an enumerated set, replace missing entries
of the enumeration by a fixed member. No choice of such members over
all traces is needed.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

theorem count_sub (m : ModelsZF M) (hz : z ∈ CountableIn M X) (ha : a ∈ M)
    (sub : a ⊆ z) : a ∈ CountableIn M X := by
  obtain ⟨_,s⟩ := countable_parts hz
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => s (sub h)),ha⟩,?_⟩
  by_cases ne : ∃ x ∈ a, x = x
  · obtain ⟨y,hy,_⟩ := ne
    obtain ⟨f,hf,fn,onto⟩ := (mem_sep.mp hz).2.resolve_left
      (fun h => h ⟨_,sub hy,rfl⟩)
    let g := (prod omegaZ a).sep fun u =>
      ∃ i ∈ omegaZ, ∃ x ∈ a, u = pair i x ∧
        (pair i x ∈ f ∨ (x = y ∧ ¬ ∃ t ∈ a, pair i t ∈ f))
    have hg : g ∈ M := by
      have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
          ∃ i ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair i x ∧
            (pair i x ∈ v (some 2) ∨ (x = v (some 3) ∧
              ¬ ∃ t ∈ v (some 1), pair i t ∈ v (some 2)))) := by firstOrder
      exact code.sep m (m.product m.omega_mem ha) ![omegaZ,a,f,y] (by
        intro i; fin_cases i; exact m.omega_mem; exact ha; exact hf; exact m.trans _ ha hy)
    have entry (i x : Z) (hi : i ∈ omegaZ) (hx : x ∈ a) (l : pair i x ∈ f) :
        pair i x ∈ g :=
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,i,hi,x,hx,rfl,Or.inl l⟩
    refine Or.inr ⟨g,hg,⟨sep_subset,?_⟩,?_⟩
    · intro i hi
      by_cases k : ∃ t ∈ a, pair i t ∈ f
      · obtain ⟨t,ht,h⟩ := k
        refine ⟨t,entry _ _ hi ht h,?_⟩
        intro x h'
        obtain ⟨_,_,_,_,e,l⟩ := (mem_sep.mp h').2
        obtain ⟨rfl,rfl⟩ := pair_inj.mp e
        exact (fn.2 _ hi).unique (l.resolve_right (fun a' => a'.2 ⟨_,ht,h⟩)) h
      refine ⟨y,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hy⟩,i,hi,y,hy,rfl,Or.inr ⟨rfl,k⟩⟩,?_⟩
      intro x h'
      obtain ⟨_,_,_,hx,e,l⟩ := (mem_sep.mp h').2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact (l.resolve_left (fun h => k ⟨_,hx,h⟩)).1
    intro x hx
    obtain ⟨i,hi,hit⟩ := onto _ (sub hx)
    exact ⟨i,hi,entry _ _ hi hx hit⟩
  exact Or.inl ne

theorem old_part (d : ModelsZF D) (m : ModelsZF M) (sub : D ⊆ M) (old : OldPlays D M)
    (hx : X ∈ D) (hz : z ∈ CountableIn D X) (he : E ∈ M) : E ∩ z ∈ D := by
  have eq := same_countable d sub old hx
  have c := count_sub m (eq.symm ▸ hz : z ∈ CountableIn M X)
    (m.intersection he (sub (countable_parts hz).1)) (fun _ h => (mem_inter.mp h).2)
  rw [eq] at c
  exact (countable_parts c).1

end
end UniversalDet.Fixed
