module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
variable {L : Type*} [RkLat L]

def stepWithBot (x : Fil L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem stepWithBot_bot (x : Fil L) : x.stepWithBot ⊥ = ⊤ := rfl
@[simp] theorem stepWithBot_coe (x : Fil L) (a : ℝ) : x.stepWithBot a = x.step a := rfl
theorem antitone_stepWithBot (x : Fil L) : Antitone x.stepWithBot := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def ray (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem ray_bot : ray ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem ray_coe (a : ℝ) : ray a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem ray_max (a b : WithBot ℝ) : ray (max a b) = ray a ∩ ray b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurableSet_ray (a : WithBot ℝ) : MeasurableSet (ray a) := by
  induction a <;> simp

abbrev Corner := WithBot ℝ × WithBot ℝ
def quad (p : Corner) : Set (ℝ × ℝ) := ray p.1 ×ˢ ray p.2
def corner (x y : Fil L) (p : Corner) : L := x.stepWithBot p.1 ⊓ y.stepWithBot p.2

theorem measurableSet_quad (p : Corner) : MeasurableSet (quad p) := (measurableSet_ray _).prod (measurableSet_ray _)
theorem quad_sup (p q : Corner) : quad (p ⊔ q) = quad p ∩ quad q := by
  rw [quad, quad, quad, prod_inter_prod, ← ray_max, ← ray_max]; rfl
theorem jointLaw_quad (x y : Fil L) (p : Corner) : (law2 x y).real (quad p) = val (corner x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [quad, corner, ray_bot, ray_coe, stepWithBot_bot, stepWithBot_coe, inf_top_eq,
    top_inf_eq, jointLaw_Ici_prod_Ici, jointLaw_Ici_prod_univ, jointLaw_univ_prod_Ici]
  rw [univ_prod_univ, jointLaw_univ, mass]

theorem sup_corner_inf (x y : Fil L) (s t : Finset Corner) :
    s.sup (corner x y) ⊓ t.sup (corner x y) = (s ×ˢ t).sup fun q => corner x y (q.1 ⊔ q.2) :=
  twoChains x.antitone_stepWithBot y.antitone_stepWithBot s t

theorem val_sup_corner (x y : Fil L) {J : Type*} (s : Finset J) (p : J → Corner) :
    val (s.sup fun j => corner x y (p j)) = (law2 x y).real (⋃ j ∈ s, quad (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [RkLat.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => corner x y (p i)) ⊓ corner x y (p j) = s.sup fun i => corner x y (p i ⊔ p j) := by
      have := sup_corner_inf x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, quad (p i)) ∩ quad (p j) = ⋃ i ∈ s, quad (p i ⊔ p j) := by
      simp only [quad_sup, iUnion_inter]
    have h₁ := ValLat.modular (s.sup fun i => corner x y (p i)) (corner x y (p j))
    have h₂ := measureReal_union_add_inter (μ := law2 x y) (s := ⋃ i ∈ s, quad (p i)) (measurableSet_quad (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← jointLaw_quad] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def Shape (x y : Fil L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset Corner, U = s.sup (corner x y) ∧ A = ⋃ p ∈ s, quad p

namespace Shape
variable {x y : Fil L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem bot : Shape x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem of_corner (p : Corner) : Shape x y (corner x y p) (quad p) := ⟨{p}, by simp, by simp⟩
theorem top : Shape x y ⊤ univ := by simpa [corner, quad] using of_corner (x := x) (y := y) (⊥, ⊥)
theorem sup (h : Shape x y U A) (h' : Shape x y V B) : Shape x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem inf (h : Shape x y U A) (h' : Shape x y V B) : Shape x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [sup_corner_inf, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [quad_sup, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem val_eq (h : Shape x y U A) : val U = (law2 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact val_sup_corner x y s id
theorem measurableSet (h : Shape x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurableSet_quad p
theorem mem (h : Shape x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : Fil L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.stepWithBot a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end Shape

end Fil
end AbcFoundations
