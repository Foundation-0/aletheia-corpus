/- Reading edition
Shows that the growth hypothesis dominates the sixth Ackermann function and converts
between explicit inequalities and typeclass bounds for iterated functions.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.I.IteratedGrowthBoundInstances

set_option autoImplicit false
namespace PureShimuraBounds2.N
variable {F : ℕ → ℕ} {α : Type} [SizeCost α] {c : α} {j R a : ℕ} {x : ℝ}
theorem ack_six_le_of_growth (g : MonotoneWithAckermannLowerBound F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem sc_of_ground_relation (g : MonotoneWithAckermannLowerBound F) : Sc F := ⟨g.mono, fun b => (hundred_le_lam b).trans (ack_six_le_of_growth g b)⟩
theorem hFrame8 (g : MonotoneWithAckermannLowerBound F) : FinitenessStatement F := ⟨ack_six_le_of_growth g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : SizeLeIterate F 99 R c] : IsPlaneNorm (hxPolar F) R c := ⟨h.le⟩
instance [Sc F] : Sc (hxPolar F) := inferInstanceAs (Sc (iterate4 F (98 + 1)))
theorem ground_le_iterate99 [Sc F] (R : ℕ) : F R ≤ hxPolar F R := le_ack_iterate2 98 _
instance [Sc F] [s : FinitenessStatement F] : FinitenessStatement (hxPolar F) := ⟨fun b => (s.le b).trans (ground_le_iterate99 b)⟩
theorem ground_iterate99 (g : MonotoneWithAckermannLowerBound F) : MonotoneWithAckermannLowerBound (hxPolar F) := have := sc_of_ground_relation g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (ground_le_iterate99 R)⟩
theorem ground_relation_integer_log_height (g : MonotoneWithAckermannLowerBound F) : MonotoneWithAckermannLowerBound (integerLogHeight F) := by
  have s := sc_of_ground_relation g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (le_ack_iterate2 (F := F) 1) h
  exact ⟨fun a b h => (monotone_A _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem nat_le_iterate_of_bound (a : ℕ) [h : IsPlaneNorm (hxPolar F) R a] : a ≤ hxPolar F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def AbsLeIterate (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.of_dist_le2 [h : SizeLeIterate F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem AbsLeIterate.of_dist_le2 [h : SizeLeIterate F j R x] : AbsLeIterate F j R x := h.le
theorem Le.to_is_plane_norm (h : Le F j R a) : IsPlaneNorm (iterate4 F j) R a := is_plane_norm_of_le h
theorem AbsLeIterate.to_is_plane_norm (h : AbsLeIterate F j R x) : IsPlaneNorm (iterate4 F j) R x := ⟨h⟩
theorem lower_bound_add_65536 (R : ℕ) : ScaleAtLeast65536 (R + 65536) := le_add_self

end PureShimuraBounds2.N
