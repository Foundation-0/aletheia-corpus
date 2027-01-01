import Goldberg.ClosedGame

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def region (p : Z) := left p
def claims (p : Z) := left (right p)
def labelsOf (p : Z) := right (right p)

def Between (p q : Z) :=
  region p ⊆ region q ∧
  (∀ x ∈ region p, ∀ y ∈ region p, pair x y ∈ claims p ↔ pair x y ∈ claims q) ∧
  ∀ x ∈ region p, ev (labelsOf p) x = ev (labelsOf q) x

def Decreases (I R K H : Z) :=
  (∀ x ∈ I, ev H x ∈ K) ∧
  ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R → ev H y ∈ ev H x

def Piece (J K p : Z) :=
  region p ⊆ J ∧ claims p ⊆ prod (region p) (region p) ∧
  Decreases (region p) (claims p) K (labelsOf p)

def Assembled (D J K A I R : Z) :=
  I ∈ D ∧ I ⊆ J ∧ R ∈ D ∧ R ⊆ prod I I ∧ (∃ H ∈ D, Decreases I R K H) ∧
  ∀ n : ℕ, ∀ f : Fin n → Z, InModel I f → ∃ p ∈ A,
    InModel (region p) f ∧ region p ⊆ I ∧
    ∀ x ∈ region p, ∀ y ∈ region p, pair x y ∈ R ↔ pair x y ∈ claims p

theorem Between.refl (p : Z) : Between p p :=
  ⟨fun _ e => e,fun _ _ _ _ => Iff.rfl,fun _ _ => rfl⟩

theorem Between.trans (u : Between p q) (v : Between q r) : Between p r :=
  ⟨fun _ e => v.1 (u.1 e),fun _ a _ b => (u.2.1 _ a _ b).trans (v.2.1 _ (u.1 a) _ (u.1 b)),
    fun _ a => (u.2.2 _ a).trans (v.2.2 _ (u.1 a))⟩

theorem region_fn (m : ModelsZF D) : Fn D region := by unfold region left; model
theorem claims_fn (m : ModelsZF D) : Fn D claims := by unfold claims left right; model
theorem labels_fn (m : ModelsZF D) : Fn D labelsOf := by unfold labelsOf right; model

theorem between_pred (m : ModelsZF D) : Pred₂ D Between := by
  have a := region_fn m
  have b := claims_fn m
  have c := labels_fn m
  unfold Pred₂ Between
  generalize region = g at a ⊢
  generalize claims = h at b ⊢
  generalize labelsOf = f at c ⊢
  repeat' first | apply a.use | apply b.use | apply c.use | modelStep

end
end VerificationMaster.Goldberg
