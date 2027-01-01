import UniversalDet.CompanionReverse

/-!
# Continuous reducibility and arbitrary countable traces

All clubs, graphs, and plays below belong to W. A single countable
a ⊆ X ∪ Y gives the two alphabets X ∩ a and Y ∩ a, also for overlapping
alphabets. The argument uses only determination of the full comparison
game. No uniform choice of local reductions is involved.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y A B : Z}

def ReductionTest (W X Y A B : Z) :=
  (Wadge W X Y A B ↔ ClubMany W (X ∪ Y) (TraceWadge W X Y A B)) ∧
  (Wadge W X Y A B ↔ Often W (X ∪ Y) (TraceWadge W X Y A B))

theorem reduction_test (m : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (games : AllGroundGames D W)
    (hx : X ∈ D) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty)
    (ha : A ∈ D) (hb : B ∈ D) : ReductionTest W X Y A B := by
  have f := wadge_club (A := A) (B := B) m.1 d sub high.towers (sub hx) nx hy ny
  have g := frequently (p := TraceWadge W X Y A B) m cnt high (m.1.un (sub hx) (sub hy))
  have h := wadge_often m.1 d sub high.towers hx nx hy ny
    (compare_game d sub old games hx nx hy ha hb)
  exact ⟨⟨f,fun x => h (g x)⟩,⟨fun x => g (f x),h⟩⟩

theorem external_reduction_test (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (large : UnboundedExtendibles W) (s : Source W D) (neeman : NeemanAtExtendibles)
    (hx : X ∈ D) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty)
    (ha : A ∈ D) (hb : B ∈ D) : ReductionTest W X Y A B := by
  have g := external_games m cnt large s neeman
  obtain ⟨⟨_,_,rfl,b⟩,_⟩ := s
  exact reduction_test m cnt (abundant m.1 large b) b.canonical.zf b.canonical.describes.sub
    (inner_old b.canonical.toInner) g hx nx hy ny ha hb

end
end UniversalDet.Companion
