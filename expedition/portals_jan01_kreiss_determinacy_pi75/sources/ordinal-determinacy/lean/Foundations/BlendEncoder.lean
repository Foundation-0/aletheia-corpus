import Foundations.BlendDecode

/-! Include an encoding operation for every sampled operation. -/
namespace UniversalDet.Foundations.Blend
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}

def Writes (M K U D F u z C : Z) :=
  ∀ B ∈ K, ∀ e ∈ M, Lookup M D u B e → C ∈ B ∧ Encodes U K e F z C

theorem writes_code (k u d f a z c : ι) :
    Expressible (fun W r => Writes W (r k) (r u) (r d) (r f) (r a) (r z) (r c)) := by
  unfold Writes
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (lookup_code _ _ _ _)
  apply Expressible.conj (by firstOrder)
  apply encodes_code

theorem writer (m : ModelsZFC M) (hk : K ∈ M) (hu : U ∈ M)
    (k : K.IsTransitive) (s : K ⊆ U) (d : Catalog M K U D) (hf : F ∈ ops M U) :
    ∃ g ∈ ops M U, ∀ u ∈ U, ∀ z ∈ U, ∀ C ∈ U, Tower.Link g u z C → Writes M K U D F u z C := by
  let T : Rule3 (Fin 4) := fun W v a z c => Writes W (v 0) (v 1) (v 2) (v 3) a z c
  have c : Described3 T := by
    intro β r x y z
    exact writes_code (r 0) (r 1) (r 2) (r 3) x y z
  have f := (book_iff.mp hf).1
  have h : InModel M ![K,U,D,F] := by
    intro j; fin_cases j; exact hk; exact hu; exact d.member; exact f
  obtain ⟨_,g,q⟩ := binary m hu hu c h (by
    intro u i z j
    by_cases w : ∃ B ∈ K, ∃ e ∈ M, Lookup M D u B e
    · obtain ⟨_,p,_,t,l⟩ := w
      obtain ⟨_,a,b⟩ := encode m.1 hk hu t f (m.1.trans _ hu j) l d
      refine ⟨_,s (k _ p a),?_⟩
      intro B _ e _ v
      obtain ⟨rfl,rfl⟩ := lookup_unique d l v
      exact ⟨a,b⟩
    exact ⟨_,i,fun _ a _ b l => (w ⟨_,a,_,b,l⟩).elim⟩)
  exact ⟨_,g,fun _ i _ j _ _ t => q _ i _ j _ t⟩

def Encoders (M K U Γ D : Z) :=
  ∀ X ∈ conditions M U Γ, ∀ f ∈ Γ, ∀ u ∈ X, ∀ z ∈ X, ∃ C ∈ X, Writes M K U D f u z C

theorem Room.encoders (ρ : Room M U W) (hk : K ∈ M) (k : K.IsTransitive) (s : K ⊆ U)
    (d : Catalog M K U D) : HoldsClub M W (fun a => Encoders M K U (a ∩ ops M U) D) := by
  let T : Rule3 (Fin 3) := fun W v f _ g =>
    ∀ u ∈ v 1, ∀ z ∈ v 1, ∀ C ∈ v 1, Tower.Link g u z C → Writes W (v 0) (v 1) (v 2) f u z C
  have c : Described3 T := by
    intro β r x y z
    unfold T
    iterate 3 apply Expressible.boundedAll
    apply Expressible.impl (Tower.link_code _ _ _ _)
    apply writes_code
  have h : InModel M ![K,U,D] := by
    intro j; fin_cases j; exact hk; exact ρ.ground; exact d.member
  apply (ρ.select c h).mono
  intro a _ q X x f i u r z j
  obtain ⟨l,t⟩ := mem_inter.mp i
  obtain ⟨_,v,w⟩ := q _ l _ l (writer ρ.model hk ρ.ground k s d t)
  have y := inside x
  obtain ⟨_,b,e⟩ := value (mem_inter.mp v).2 (y r) (y j)
  exact ⟨_,(parts x).2.2 _ v _ r _ j _ b e,w _ (y r) _ (y j) _ b e⟩

end
end UniversalDet.Foundations.Blend
