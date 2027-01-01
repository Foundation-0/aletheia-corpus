import Foundations.PovedaForecast

/-! The simultaneous prediction property in the reflecting source.
The direct image is the witness in the larger rank. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def Matches (M K U F L X Y : Z) :=
  ∃ S ∈ M, (∀ x ∈ S, x ∈ U) ∧ SmallSet M K S ∧ Segment K S ∧ (∀ y ∈ Y, y ∈ S) ∧
    ∀ i ∈ X, ∀ z ∈ S, Tower.Link F i S z → pair i z ∈ L

theorem matches_code (k u f l x y : ι) :
    Expressible (fun W v => Matches W (v k) (v u) (v f) (v l) (v x) (v y)) := by
  unfold Matches SmallSet Onto Segment
  apply Expressible.bound
  iterate 4 apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (Tower.link_code _ _ _ _)
  firstOrder

def Predicts (M K U I F L : Z) :=
  UniqueValues L ∧
  ∀ X ∈ M, (∀ i ∈ X, i ∈ I) → SmallSet M K X →
  ∀ Y ∈ M, (∀ z ∈ Y, z ∈ U) → SmallSet M K Y → Matches M K U F L X Y

theorem predicts_code (k u i f l : ι) :
    Expressible (fun W v => Predicts W (v k) (v u) (v i) (v f) (v l)) := by
  unfold Predicts SmallSet Onto
  apply Expressible.conj (Search.Code.Collapse.unique_expressible _)
  iterate 2
    apply Expressible.univ
    iterate 2 apply Expressible.impl (by firstOrder)
  apply matches_code

theorem Focus.predict (w : Focus M κ η ζ) (hk : K ∈ rankIn M η) (e : w.j K = rankIn M κ)
    (hu : U ∈ rankIn M η) (s : rankIn M κ ⊆ w.j U)
    (hi : I ∈ rankIn M η) (hf : F ∈ rankIn M η) (u : UniqueValues (w.j F)) :
    ∃ L ∈ rankIn M η, Predicts (rankIn M η) K U I F L := by
  obtain ⟨hs,b⟩ := w.seed_small hk e hu
  obtain ⟨L,hL,v,o⟩ := w.forecast hi hu hf hs u
  refine ⟨_,hL,v,?_⟩
  intro X hx ix sx Y hy iy sy
  apply ((matches_code (0 : Fin 6) 1 2 3 4 5).transfer w.e w.d.trans w.v.trans
    ![K,U,F,L,X,Y] (by intro i; fin_cases i; exact hk; exact hu; exact hf; exact hL; exact hx; exact hy)).mpr
  change Matches (rankIn M ζ) (w.j K) (w.j U) (w.j F) (w.j L) (w.j X) (w.j Y)
  rw [w.small_image hk e hx sx,w.small_image hk e hy sy]
  refine ⟨_,hs,fun _ i => Persist.seed_in w.d w.image hu i,b,by rw [e]; exact w.segment hu s,
    fun _ i => subset_seed w.j (fun _ j => iy _ j) i,?_⟩
  intro i j z k l
  obtain ⟨a,rfl⟩ := mem_range.mp j
  obtain ⟨y,rfl⟩ := mem_range.mp k
  exact w.e.entry w.d.trans w.v.trans hL (o _ (ix _ a.property) _ y.property l)

end
end UniversalDet.Foundations.Poveda
