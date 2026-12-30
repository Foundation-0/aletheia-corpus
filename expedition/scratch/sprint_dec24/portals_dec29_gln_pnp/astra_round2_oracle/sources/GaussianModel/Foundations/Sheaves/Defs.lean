import GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import GaussianModel.Foundations.Classes.IntegerMatrices

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

namespace Sheaf

def box (Q : ι → L.Sub Unit) : L.Sub ι := inter fun i => (Q i).comap (.pull fun _ => i)

@[simp] theorem mem_box {Q : ι → L.Sub Unit} {x} : x ∈ box Q ↔ ∀ i, (fun _ => x i) ∈ Q i := by simp [box]

class Core (L : Lin) [World L] where
  lin : Lin
  sat : Hom lin L
  sheaf {ι : Type} [Finite ι] : L.Sub ι → lin.Sub ι
  height {ι : Type} [Finite ι] : lin.Sub ι → ℝ
  ideal : L.Div → lin.Sub Unit
  isBundle_sat {ι : Type} [Finite ι] (F : lin.Sub ι) : Bdl (sat F)
  sat_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → sat (sheaf X) = X
  le_sheaf {ι : Type} [Finite ι] {F : lin.Sub ι} {X : L.Sub ι} : Bdl X → sat F ≤ X → F ≤ sheaf X
  sheaf_of_not_isBundle {ι : Type} [Finite ι] {X : L.Sub ι} : ¬Bdl X → sheaf X = ⊥
  height_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : lin.Sub ι) : height (F ⊓ ker f) + height (F.map f) = height F
  height_lt {ι : Type} [Finite ι] {F G : lin.Sub ι} : F < G → sat G ≤ sat F → height G < height F
  sat_ideal (V) : sat (ideal V) = ⊤
  ideal_zero : ideal 0 = ⊤
  ideal_sup (V V') : ideal (V ⊔ V') = ideal V ⊓ ideal V'
  height_sheaf_inf_box {ι : Type} [Finite ι] {V : ι → L.Div} {X : L.Sub ι} :
    (∀ i, 0 ≤ V i) → Bdl X → height (sheaf X ⊓ box fun i => ideal (V i)) = -deg (fun i => -V i) X
  exists_image {ι : Type} [Finite ι] (F : lin.Sub ι) : ∃ (κ : Type) (_ : Finite κ) (V : κ → L.Div) (X : L.Sub κ) (f : Mat κ ι),
    (∀ k, 0 ≤ V k) ∧ Bdl X ∧ (sheaf X ⊓ box fun k => ideal (V k)).map f = F

export Core (sat sheaf height ideal isBundle_sat sat_sheaf le_sheaf sheaf_of_not_isBundle height_exact height_lt sat_ideal ideal_zero ideal_sup)
attribute [simp] isBundle_sat sat_sheaf sat_ideal ideal_zero

variable [World L]

abbrev _root_.GaussianFoundations.Lin.Sheaf (L : Lin) [World L] [Core L] (ι : Type) := (Core.lin L).Sub ι

def ideals [Core L] (V : ι → L.Div) : L.Sheaf ι := box fun i => ideal (V i)

def len [Core L] (F G : L.Sheaf ι) : ℝ := height G - height (F ⊔ G)

class Moves (L : Lin) [World L] extends Core L where
  move : Equiv.Perm Site → Hom (Core.lin L) (Core.lin L)
  move_sheaf {ι : Type} [Finite ι] (g) (X : L.Sub ι) : move g (sheaf X) = sheaf (perm g X)
  move_ideal (g) (V : L.Div) : move g (ideal V) = ideal V

export Moves (move move_sheaf move_ideal)
attribute [simp] move_sheaf move_ideal

def Lies [Moves L] (S : Set Site) : Class (Core.lin L) where
  Mem F := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → move g F = F
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

def Apart [Moves L] (F : L.Sheaf ι) (G : L.Sheaf κ) : Prop := ∃ S, Lies S F ∧ Lies Sᶜ G

end Sheaf
open Sheaf

class Sheaves (L : Lin) [World L] extends Moves L where
  product {ι κ : Type} [Finite ι] [Finite κ] : L.Sheaf ι → L.Sheaf κ → L.Sheaf (ι × κ)
  product_of_not_apart {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : ¬Apart F G → product F G = ⊥
  product_comm {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) :
    product F G = (product G F).reindex (Equiv.prodComm κ ι)
  product_assoc {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (F : L.Sheaf ι) (G : L.Sheaf κ) (H : L.Sheaf μ) :
    product F (product G H) = (product (product F G) H).reindex (Equiv.prodAssoc ι κ μ)
  move_product {ι κ : Type} [Finite ι] [Finite κ] (g) (F : L.Sheaf ι) (G : L.Sheaf κ) :
    move g (product F G) = product (move g F) (move g G)
  sat_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Apart F G → sat (product F G) = (sat F).tens (sat G)
  height_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} :
    Apart F G → height (product F G) = rk (sat G) * height F + rk (sat F) * height G
  product_mono_left {ι κ : Type} [Finite ι] [Finite κ] {F F' : L.Sheaf ι} {G : L.Sheaf κ} : Apart F' G → F ≤ F' → product F G ≤ product F' G
  map_product {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ] (f : Mat ι ι') {F : L.Sheaf ι} {G : L.Sheaf κ} :
    Apart F G → product (F.map f) G = (product F G).map (f.left κ)
  sheaf_product {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {G : L.Sheaf κ} : Apart (sheaf X) G → product (sheaf X) G = (sheaf X).tens G
  ideal_product {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → product (ideal V) (ideal V') = (ideal (V + V')).pow (Unit × Unit)

namespace Sheaf
export Sheaves (product product_of_not_apart product_comm product_assoc move_product sat_product height_product product_mono_left
  map_product sheaf_product ideal_product)
attribute [simp] move_product

scoped infixl:70 " ⊠ " => Sheaves.product

variable [World L] [Sheaves L]

def times (I : L.Sheaf Unit) (F : L.Sheaf ι) : L.Sheaf ι := (I ⊠ F).reindex (Equiv.punitProd ι)

instance : SMul (L.Sheaf Unit) (L.Sheaf ι) := ⟨times⟩
instance : Mul (L.Sheaf Unit) := ⟨times⟩
instance : One (L.Sheaf Unit) := ⟨⊤⟩

end Sheaf
end GaussianFoundations
