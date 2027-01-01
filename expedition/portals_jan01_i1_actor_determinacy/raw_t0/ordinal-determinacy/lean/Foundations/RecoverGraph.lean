import Foundations.Incidence

/-! Interior recovery by double transposition. Only the one record
on an ordinal must be returned to the inner model. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}

def RecordsIn (V J C G : Z) :=
  ∀ γ : Ord, γ.toZFSet ∈ J → ∀ L ∈ J, record V γ.toZFSet L C G ∈ J

theorem recover (e : Tagged M (fun _ => ∅) (fun _ => False) δ θ ζ i)
    (v : ModelsZF V) (n : ModelsZF J) (sub : J ⊆ V) (vm : V ⊆ M)
    (old : OldPlays J V) (lit : Measures V J)
    (he : η.toZFSet ∈ J) (hc : C ∈ J) (alg : Algebra J η.toZFSet C)
    (pad : C.rank < θ) (image : i C ∈ J) (hg : graphOn C i ∈ V)
    (h : RecordsIn V J C (graphOn C i)) : graphOn C i ∈ J := by
  have c := rankIn_iff.mpr ⟨vm (sub hc),pad⟩
  have hq : ∀ a ∈ C, i a ∈ i C :=
    fun _ ha => (e.elem.mem (e.source _ c ha) c).mp ha
  have ha := (alg _).mpr ⟨he,fun _ k => k⟩
  have a := e.source _ c ha
  have ia := n.trans _ image (hq _ ha)
  obtain ⟨μ,hμ,B,hB,F,hF,rangeB,onto,_⟩ := lit.enumerate η he _ hc alg
  have hd (ξ : Z) (hξ : ξ ∈ i η.toZFSet) : derived C i ξ ∈ B := by
    have hu := derived_mem v (sub hc) (sub (n.trans _ ia hξ)) hg
    have u := derived_ultra e n old (fun _ k => vm (sub k)) hc alg he pad hξ
    exact (rangeB _).mpr ⟨lit.absorb η he C hc alg _ hu u,u.down sub⟩
  have list : ∃ γ : Ord, γ.toZFSet ∈ J ∧ Limit.Packing.Lists J γ.toZFSet
      (prod (i η.toZFSet) B) := by
    have aa := images_ordinal e a
    have hi : (i η.toZFSet).rank.toZFSet ∈ J := by rwa [aa]
    have l := pairList n hi hμ hB hF onto
    rwa [aa] at l
  obtain ⟨γ,hγ,L,hl,uniq,covers⟩ := list
  have r := decode v n sub ia hB hl hg uniq covers hd (h γ hγ L hl)
  have t := transpose_mem n hc image ia hB r
  have hs : ∀ x ∈ C, i x ⊆ i η.toZFSet :=
    fun x hx => subset_map e.elem e.source e.target (e.source _ c hx) a ((alg x).mp hx).2
  rwa [double_transpose hq hs hd] at t

end
end UniversalDet.Foundations.Extender
