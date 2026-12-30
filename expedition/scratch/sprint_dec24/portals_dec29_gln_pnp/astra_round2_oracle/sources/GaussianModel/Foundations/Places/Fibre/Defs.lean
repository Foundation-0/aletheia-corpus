import GaussianModel.Foundations.Places.Defs

namespace GaussianFoundations.Places
open Lin.Sub Sheaf Filter

structure Thin (L : Lin) [World L] [Sheaves L] where
  r {ι : Type} [Finite ι] : L.Sheaf ι → ℝ
  Index : Type
  filter : Filter Index
  neBot : filter.NeBot
  lo : Index → L.Sheaf Unit
  hi : Index → L.Sheaf Unit
  lt (n) : lo n < hi n
  sat_le (n) : sat (hi n) ≤ sat (lo n)
  uniform {ι : Type} [Finite ι] (F : L.Sheaf ι) {ε : ℝ} : 0 < ε → ∀ᶠ n in filter, ∀ g (X Y : L.Sheaf Unit),
    lo n ≤ Y → Y ≤ X → X ≤ hi n → Sheaf.Apart X (move g F) → Sheaf.Apart Y (move g F) →
      |len (X • move g F) (Y.pow ι) - r F * len X Y| ≤ ε * len (hi n) (lo n)

end GaussianFoundations.Places
