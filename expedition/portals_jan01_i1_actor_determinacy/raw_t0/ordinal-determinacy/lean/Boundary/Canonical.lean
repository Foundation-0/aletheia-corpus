import Boundary.NaturalFactor
import Comparison.Generators
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Forcing
local notation "C" => CountableIn

theorem canonical (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hx : X ∈ D) :
    FineMeasure D X (quasi D X) ∧ (∀ A, A ∈ quasi D X ↔ Language.QuasiClub D X A) ∧
    (∀ Y ∈ D, ∀ L ∈ C D (Language.Tables D Y), ∀ K ∈ C D Y,
       ∃ H ∈ C D Y, K ⊆ H ∧ Language.ElementaryIn Y L H) :=
  ⟨quasi_ultra m dc ta hx,fun _ => Language.quasi_eq m dc hx,
    fun _ hy _ hl _ hk => Language.countable_elementary m dc hy hl hk⟩

theorem all_heights (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y) :
    let U := quasi D X
    let V := quasi D Y
    let I := C D X
    let J := C D Y
    let p := fun t => t ∩ X
    let hp : Fn D p := by unfold p; model
    Projects D I J U V p ∧
    (∀ a b : Unary D, (Same U a b ↔ Same V (pre a hp) (pre b hp)) ∧
      (Belongs U a b ↔ Belongs V (pre a hp) (pre b hp))) ∧
    (∀ x (h : x ∈ D), Same V (pre (Unary.ground h) hp) (Unary.ground h)) ∧
    (Square D I J U V ↔ ProductTest D I J U V) ∧
    (ProductTest D I J U V ↔ Disintegrates D I J U V p) ∧
    (Disintegrates D I J U V p ↔ InternalFactor I J U V hp) ∧
    ∀ Z ∈ D, Z ⊆ X → ∀ t ∈ J, (t ∩ X) ∩ Z = t ∩ Z := by
  have a := projects m dc ta hx hy le
  have u := quasi_ultra m dc ta hx
  have v := quasi_ultra m dc ta hy
  obtain ⟨b,c⟩ := factor m u.measure v.measure (p := fun t => t ∩ X) (by model) a
  obtain ⟨f,g,h⟩ := factor_criterion m hx hy le u v
  exact ⟨a,b,c,f,g,h,fun _ _ e t _ => trace_restrict e t⟩

theorem tower_boundary (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    {K : Z} (k : OmegaOne D K) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    let X := level D K j
    let Y := level D K i
    let U := quasi D X
    let V := quasi D Y
    let I := C D X
    let J := C D Y
    let p := fun t => t ∩ X
    Projects D I J U V p ∧ ¬ Square D I J U V ∧ ¬ Square D J I V U ∧
      ¬ ProductTest D I J U V ∧ ¬ Disintegrates D I J U V p ∧
      ∀ hp : Fn D p, ¬ InternalFactor I J U V hp := by
  obtain ⟨t,h,r,b⟩ := pair_failure m dc ta k hi o a
  have no := fun s : Square _ _ _ _ _ => h (s.to_internal m)
  have f := level_definable m k.old
  have u := quasi_ultra m dc ta (f.val (m.trans _ hi a))
  have v := quasi_ultra m dc ta (f.val hi)
  exact ⟨t,no,fun s => r (s.to_internal m),fun c => no (square_of_test m u.measure v.measure c),
    b,fun _ k => no k.square⟩

theorem tower_principal (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    {K : Z} (k : OmegaOne D K) (u : IsMeasure D I U) (o : I.IsOrdinal) :
    Principal D I U ↔ ∀ i ∈ D, i.IsOrdinal →
      Square D I (C D (level D K i)) U (quasi D (level D K i)) := by
  rw [principal_iff_tower m dc ta k u o]
  exact forall_congr' fun _ => forall_congr' fun a => forall_congr' fun _ =>
    (square_internal m u (quasi_ultra m dc ta ((level_definable m k.old).val a)).measure).symm


end
end UniversalDet.Boundary

