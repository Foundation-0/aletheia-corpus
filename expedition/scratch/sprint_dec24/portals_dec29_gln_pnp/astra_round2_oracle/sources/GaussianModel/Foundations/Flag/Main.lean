import GaussianModel.Foundations.Flag.Finite
import GaussianModel.Foundations.Flag.Limit
import GaussianModel.Foundations.Flag.Opposite
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Flag
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι : Type} [Finite ι]

theorem isLat_true {α : Type*} [Lattice α] [BoundedOrder α] : IsLat fun _ : α => True := by constructor <;> simp

theorem IsLat.and {α : Type*} [Lattice α] [BoundedOrder α] {P Q : α → Prop} (h : IsLat P) (h' : IsLat Q) : IsLat fun a => P a ∧ Q a :=
  ⟨⟨h.bot, h'.bot⟩, ⟨h.top, h'.top⟩, fun a b => ⟨h.inf a.1 b.1, h'.inf a.2 b.2⟩, fun a b => ⟨h.sup a.1 b.1, h'.sup a.2 b.2⟩⟩

theorem isLat_class (P : Class L) : IsLat fun X : L.Sub ι => P X := ⟨P.bot, P.top, P.inf, P.sup⟩

namespace Map

def ofSpec (φ : Spec L L') : Map (L.Sub ι) (L'.Sub ι) := ofRk (fun X => φ X) (fun _ _ => φ.mono) φ.map_top φ.rk_eq
def ofEmb (φ : Emb L L') : Map (L.Sub ι) (L'.Sub ι) := ofSpec φ.toSpec

@[simp] theorem ofSpec_apply (φ : Spec L L') (X : L.Sub ι) : ofSpec φ X = φ X := rfl
@[simp] theorem ofEmb_apply (φ : Emb L L') (X : L.Sub ι) : ofEmb φ X = φ X := rfl
theorem isSpec_ofSpec (φ : Spec L L') : (ofSpec (ι := ι) φ).IsSpec := ⟨φ.rk_eq⟩
theorem isEmb_ofEmb (φ : Emb L L') : (ofEmb (ι := ι) φ).IsEmb := ⟨⟨φ.rk_eq⟩, φ.map_inf⟩

end Map
end GaussianFoundations.Flag
