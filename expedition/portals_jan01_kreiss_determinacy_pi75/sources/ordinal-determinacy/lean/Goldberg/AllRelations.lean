import Goldberg.FullParts

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

def fullDomain (U w o X Y : Z) :=
  ∃ J ∈ U, Listing.OrdinalTest J ∧ ∃ E ∈ U, actualParts U w o X J E ∧ ∃ F ∈ U,
    IsFunc Y J F ∧ (∀ i ∈ J, ∀ x ∈ Y, ∀ y ∈ Y, pair x i ∈ F → pair y i ∈ F → x = y) ∧
      ∀ A ∈ E, ∃ B ∈ U, (∀ x ∈ B, x ∈ Y) ∧ ∀ x ∈ Y, x ∈ B ↔ ∃ i ∈ A, pair x i ∈ F

theorem fullDomain_code (w o x y : α) :
    Expressible (fun U v => fullDomain U (v w) (v o) (v x) (v y)) := by
  unfold fullDomain
  apply Expressible.bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply Expressible.bound
  apply Expressible.conj (actualParts_code _ _ _ _ _)
  firstOrder

theorem fullDomain_zf (m : ModelsZF D) (ad : AD D) (a : Y ∈ D)
    (b : J ∈ D) (o : J.IsOrdinal) (p : RealCover D J P) (e : Emb D Y J) :
    fullDomain D omegaZ ∅ (Cantor D) Y := by
  obtain ⟨F,h,c,d⟩ := e
  refine ⟨_,b,Listing.ordinal_iff.mpr o,_,m.power _ b,actualParts_zf m ad b o p,
    _,graph_mem m a (q := ev F) (by model),graph_fn c,?_,?_⟩
  · intro _ _ _ i _ j u v
    exact d _ i _ j ((pair_graphOn.mp u).2.symm.trans (pair_graphOn.mp v).2)
  intro A l
  have y := (mem_powers.mp l).1
  refine ⟨Y.sep (fun x => ev F x ∈ A),Rel.sep m a (by model),
    fun _ k => (mem_sep.mp k).1,?_⟩
  intro x i
  rw [mem_sep,and_iff_right i]
  exact ⟨fun r => ⟨_,r,pair_graphOn.mpr ⟨i,rfl⟩⟩,
    fun ⟨_,r,k⟩ => (pair_graphOn.mp k).2 ▸ r⟩

theorem Window.full (d : Window D U) (ad : AD D) (a : A ∈ D) (s : A ⊆ Y)
    (v : fullDomain U omegaZ ∅ (Cantor D) Y) : A ∈ U := by
  obtain ⟨J,_,r,E,b,p,F,f,h,i,c⟩ := v
  obtain rfl := d.parts_eq ad (Listing.ordinal_iff.mp r) b p
  have m := d.model
  have z := d.old f
  have t : im A (ev F) ∈ powers D J := by
    refine mem_powers.mpr ⟨im_mem m a (by model),?_⟩
    intro _ g
    obtain ⟨_,k,rfl⟩ := im_iff.mp g
    exact value h (s k)
  obtain ⟨B,u,y,l⟩ := c _ t
  have e : B = A := by
    ext x
    constructor
    · intro q
      obtain ⟨_,j,k⟩ := (l _ (y _ q)).mp q
      obtain ⟨_,g,rfl⟩ := im_iff.mp j
      exact (i _ (value h (s g)) _ (s g) _ (y _ q) (Boundary.entry h (s g)) k) ▸ g
    intro q
    exact (l _ (s q)).mpr ⟨_,im_iff.mpr ⟨_,q,rfl⟩,Boundary.entry h (s q)⟩
  exact e ▸ u

theorem full_square (m : ModelsZF D) (ad : AD D) (a : I ∈ D) (o : I.IsOrdinal)
    (p : RankedCover D I P) : fullDomain D omegaZ ∅ (Cantor D) (prod I I) := by
  have h := lex_ordered m a o
  exact fullDomain_zf m ad h.domain h.old h.ordinal (box_order m a o p).1
    (emb_of_fn m h.domain (score_fn m h.domain h.edges)
      (fun _ r => h.value r) (fun _ r _ t => lex_unique m a o r t))

end
end VerificationMaster.Goldberg
