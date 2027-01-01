import VerificationMaster.AtBound

namespace VerificationMaster.Selection
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small ExteriorHigh Foundations Descriptive
variable {M X K A B U Z' : Z} {χ : Ord} {μ : List (Letter X) → Z} {x : Play (Letter X)}

def dimensions (d : List (Letter X) → ℕ) : Z :=
  ZFSet.range fun l => pair (posZ l) (natZ (d l))

theorem natural (m : ModelsZF M) : seqZ natZ ∈ M := by
  have e : seqZ natZ = graphOn omegaZ id := by
    ext z
    rw [seqZ,mem_range,graphOn,mem_range]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨⟨_,natZ_in_omega n⟩,rfl⟩
    rintro ⟨⟨a,h⟩,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    exact ⟨_,rfl⟩
  rw [e]
  exact Boundary.graph_mem m m.omega_mem (Boundary.Tm.var ())

theorem lengths (m : ModelsZF M) (hx : X ∈ M) :
    dimensions (X := X) List.length ∈ M := by
  let C := Companion.Positions M X
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ s ∈ v (some 0), ∃ n ∈ v (some 1), v none = pair s n ∧ IsFunc n (v (some 2)) s) :=
    by firstOrder
  have t : C ∈ M := Companion.positions_in m hx
  have e : dimensions (X := X) List.length = (prod C omegaZ).sep fun z =>
      ∃ s ∈ C, ∃ n ∈ omegaZ, z = pair s n ∧ IsFunc n X s := by
    ext z
    rw [dimensions,mem_range,mem_sep]
    constructor
    · rintro ⟨l,rfl⟩
      have f := posZ_isFunc l
      have h := natZ_in_omega l.length
      have a : posZ l ∈ C := (positions_spec m hx _).mpr ⟨_,h,f⟩
      exact ⟨pair_mem_prod.mpr ⟨a,h⟩,_,a,_,h,rfl,f⟩
    rintro ⟨_,s,_,n,k,rfl,g⟩
    obtain ⟨i,rfl⟩ := omegaZ_cases k
    obtain ⟨l,d,rfl⟩ := posZ_onto g
    exact ⟨l,by simp [d]⟩
  rw [e]
  exact code.sep m (m.product t m.omega_mem) ![C,omegaZ,X]
    (by intro i; fin_cases i; exact t; exact m.omega_mem; exact hx)

theorem sequence (m : ModelsZF M) (hx : X ∈ M) (r : labels μ ∈ M) (a : playZ x ∈ M) :
    seqZ (fun i => μ (prefixAt x i)) ∈ M := by
  let Y := ⋃₀ ⋃₀ labels μ
  have t : Y ∈ M := m.union _ (m.union _ r)
  have b : Expressible (fun W (v : Option (Fin 5) → Z) =>
      ∃ n ∈ v (some 0), ∃ u ∈ v (some 1), v none = pair n u ∧
      ∃ s ∈ W, Cut (v (some 2)) n (v (some 3)) s ∧ pair s u ∈ v (some 4)) := by
    unfold Cut
    firstOrder
  have e : seqZ (fun i => μ (prefixAt x i)) = (prod omegaZ Y).sep fun z =>
      ∃ n ∈ omegaZ, ∃ u ∈ Y, z = pair n u ∧
      ∃ s ∈ M, Cut X n (playZ x) s ∧ pair s u ∈ labels μ := by
    ext z
    rw [seqZ,mem_range,mem_sep]
    constructor
    · rintro ⟨n,rfl⟩
      have w := natZ_in_omega n
      let l := prefixAt x n
      have h : pair (posZ l) (μ l) ∈ labels μ := mem_range.mpr ⟨l,rfl⟩
      have u : μ l ∈ Y := mem_sUnion.mpr ⟨_,mem_sUnion.mpr ⟨_,h,
        show ({posZ l,μ l} : Z) ∈ pair (posZ l) (μ l) by simp [pair]⟩,by simp⟩
      exact ⟨pair_mem_prod.mpr ⟨w,u⟩,_,w,_,u,rfl,_,posZ_internal m hx l,(cut_play x n).mpr rfl,h⟩
    rintro ⟨_,i,w,u,_,rfl,s,_,c,h⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases w
    obtain rfl := (cut_play x n).mp c
    obtain rfl := SieveTransport.label_iff.mp (SieveTransport.at_iff.mpr h)
    exact ⟨_,rfl⟩
  rw [e]
  exact b.sep m (m.product m.omega_mem t) ![omegaZ,Y,X,playZ x,labels μ]
    (by intro i; fin_cases i; exact m.omega_mem; exact t; exact hx; exact a; exact r)

end
end VerificationMaster.Selection
