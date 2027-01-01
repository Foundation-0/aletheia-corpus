import Foundations.NamedTest

/-! Absoluteness of the incidence test and its transfer to a tower image. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {a : Z}

theorem read_up (v : V.IsTransitive) (d : D.IsTransitive) (hgv : G ∈ V) (hl : L ∈ D) (hg : G ∈ D)
    (r : Reads V L C G a) : Reads D L C G a := by
  obtain ⟨p,_,l,x,_,U,_,rfl,b,t⟩ := r
  have hp := snd_in d (d _ hl l)
  refine ⟨_,hp,l,x,fst_in d hp,U,snd_in d hp,rfl,b,?_⟩
  intro z hz
  refine (t z hz).trans ?_
  constructor
  · rintro ⟨y,_,k,e⟩
    exact ⟨_,snd_in d (d _ hg k),k,e⟩
  · rintro ⟨y,hy,k,e⟩
    exact ⟨y,snd_in v (v _ hgv k),k,e⟩

theorem read_move (v : ModelsZF V) (j : Image V) (hx : X ∈ V)
    (hl : L ∈ V) (hc : C ∈ V) (hg : G ∈ V) (ha : a ∈ j.target) :
    a ∈ j.map (record V X L C G) ↔
      a ∈ j.map X ∧ Reads j.target (j.map L) (j.map C) (j.map G) a := by
  have p : Expressible (fun W (w : Fin 5 → Z) => ∀ z ∈ W, z ∈ w 0 ↔
      z ∈ w 1 ∧ Reads W (w 2) (w 3) (w 4) z) := by
    apply Expressible.univ
    apply Expressible.iff
    · apply Expressible.member
    apply Expressible.conj
    · apply Expressible.member
    exact reads_code (some 2) (some 3) (some 4) none
  have k : InModel V ![record V X L C G,X,L,C,G] := by
    intro i; fin_cases i; exact record_mem v hx hl hc hg; exact hx; exact hl; exact hc; exact hg
  exact (p.transfer j.elem v.trans j.trans _ k).mp (fun _ _ => mem_sep) a ha

end
end UniversalDet.Foundations.Extender
