module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightClosure.TotalWeight
public import AbcConjecture.Foundations.WittJets.LevelOperators.BaseRelation

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ}

def twoVar (G : Sm p m) : Sm p m :=
  G.map (renameBasis p m (2 * · + 1) - renameBasis p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • renameBasis p m (2 * ·))

theorem twoVar_bot : twoVar (⊥ : Sm p m) = ⊥ := by simp [twoVar]

theorem twoVar_sup (G G' : Sm p m) : twoVar (G ⊔ G') = twoVar G ⊔ twoVar G' := by
  simp only [twoVar, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def toPlane (y : AA p m) : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m :=
  (Finsupp.lapply 0).smulRight (renameBasis p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (renameBasis p m (2 * ·) y)

theorem toPlane_apply (y v : AA p m) : toPlane y v = v 0 • renameBasis p m (2 * · + 1) y + v 1 • renameBasis p m (2 * ·) y := rfl

theorem map_toPlane (y : AA p m) : (ph 0 0 1 (-1)).map (toPlane y) = twoVar (sp y) := by
  simp only [ph, twoVar, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [toPlane_apply, sub_eq_add_neg]
  · simp [toPlane_apply, Nat.cast_smul_eq_nsmul]

theorem grd_toPlane (y : AA p m) : Grd (toPlane y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [toPlane_apply] using
      map_rename_le_coordSpan (le_coordSpan_univ ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [toPlane_apply] using
      map_rename_le_coordSpan (le_coordSpan_univ ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [toPlane_apply]

variable [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

namespace ExactModuleSystem.IsFineForWeight

theorem twoVar_new {G : Sm p m} (hG : G.FG) : X.IsFineForWeight (fun l => (l % 2 : ℕ)) (twoVar G) := by
  have base : X.IsFineForWeight (Finsupp.single (0 : ℕ) (1 : ℤ)) (ph 0 0 1 (-1)) :=
    totalWeight_of_finsupp_weight ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.moduleWeightFixedProperty_planeModule (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [twoVar_bot] using bot
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, twoVar_sup]
    exact (map_toPlane y ▸ base.map (grd_toPlane y)).sup ih

theorem fw_comp_div_two_twoVar {w : ℕ → ℤ} {G : Sm p m} (h : X.IsFineForWeight w G) : X.IsFineForWeight (fun l => w (l / 2)) (twoVar G) := by
  have g₀ : Grd (renameBasis p m (2 * ·)) w fun l => w (l / 2) := graded_rename fun l => congrArg w (by omega)
  have g₁ : Grd (renameBasis p m (2 * · + 1)) w fun l => w (l / 2) := graded_rename fun l => congrArg w (by omega)
  exact (h.map (g₁.sub g₀)).sup (h.map (g₀.smul _))

theorem step {G : Sm p m} (h : X.IsFineForWeight Nat.cast G) :
    X.IsFineForWeight Nat.cast (G.map (renameBasis p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.fw_comp_div_two_twoVar.add (twoVar_new h.1)).map (w' := Nat.cast)
    (graded_rename (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : renameBasis p m (fun l => l / 2 + l % 2) ∘ₗ renameBasis p m (2 * ·) = LinearMap.id := rename_comp_rename_eq_id fun l => by omega
  have e₁ : renameBasis p m (fun l => l / 2 + l % 2) ∘ₗ renameBasis p m (2 * · + 1) = renameBasis p m (· + 1) := by
    rw [rename_comp_rename₂]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [twoVar, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end ExactModuleSystem.IsFineForWeight
end AbcFoundations.WittJets
