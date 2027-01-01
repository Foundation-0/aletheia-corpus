import V3Main.EveryGround
import V3Invariant.Generic
import V3Reflection.Second
import V3Invariant.Down
import Continuum.Crossing
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

open V3Invariant UniversalDet.Foundations.Berkeley
variable {Ω : Cardinal.{0}}

theorem every_ground (d : Situation W) (w : Weak.Universal (V3Invariant.J W))
    (g : UniversalOD W) (v : Geology.Ground W V) (s : Geology.Ground U V)
    (k : Λ ∈ W) (x : Play (Letter Λ)) (p : playZ x ∈ W) : playZ x ∈ U := by
  have a : IsPayoff (V3Invariant.J W) V3Invariant.Two ∅ :=
    ⟨d.inner.zf.empty,fun _ i => (notMem_empty _ i).elim⟩
  have i := I.zfc d w a
  have l : V3Invariant.I W ∅ ⊆ W := fun _ h => (mem_sep.mp h).1
  have n : (U : Set Z).Countable := (d.up v).cnt.mono fun _ j => s.sub j
  have y : V3Invariant.I W ∅ ⊆ U := fun _ h => Ghod.below s.1 n s v (I.ghod d h)
  exact Across.old v s g l y i (fun _ h => I.ordinal d h (isOrdinal_toZFSet _)) k p

theorem slice_in (d : Situation W) (w : Weak.Universal (V3Invariant.J W))
    (g : UniversalOD W) (k : Λ ∈ W) : V3Reflection.slice W κ ∈ Ghod W := by
  have h (V) (v : Geology.Ground W V) : V3Reflection.slice W κ ∈ HOD V := by
    rw [← V3Reflection.slice_eq v k (fun _ s => every_ground d w g v s k)]
    exact V3Reflection.mantle_hod v.zfc (v.sub k)
  exact mem_sep.mpr ⟨(mem_sep.mp (h W (Validation.self d.m))).1,fun _ v => h _ v⟩

theorem strict (d : Situation W) (w : Weak.Universal (V3Invariant.J W))
    (g : UniversalOD W) (v : Geology.Ground W V) :
    V3Invariant.I V ∅ ⊂ Ghod V ∧
      ∀ δ κ : UniversalDet.Ord, Next W Ω₀ δ → Next W δ κ →
        V3Reflection.slice W κ ∈ Ghod V ∧ V3Reflection.slice W κ ∉ V3Invariant.I V ∅ := by
  have a : IsPayoff (V3Invariant.J W) V3Invariant.Two ∅ :=
    ⟨d.inner.zf.empty,fun _ i => (notMem_empty _ i).elim⟩
  have e := I.eq d w a v (d.empty_interpretation v)
  have f (δ κ : UniversalDet.Ord) (l : Next W Ω₀ δ) (n : Next W δ κ) :
      V3Reflection.slice W κ ∈ Ghod V ∧ V3Reflection.slice W κ ∉ V3Invariant.I V ∅ := by
    rw [← e]
    exact ⟨Ghod.extension v (slice_in d w g n.mem),(V3Reflection.first_two d w l n).2.2.2 _ a⟩
  obtain ⟨δ,l⟩ := next_exists d.m.1 d.m.1.omega_mem
  obtain ⟨κ,n⟩ := next_exists d.m.1 l.mem
  obtain ⟨x,y⟩ := f _ _ l n
  exact ⟨⟨I.ghod (d.up v),fun u => y (u x)⟩,f⟩

theorem strict_on_pair (j : Integration.Joint Ω D K W) (v : Geology.Ground W V) :
    V3Invariant.I V ∅ ⊂ Ghod V := by
  have w := V3Invariant.on_pair j (Validation.self j.zfc)
  exact (strict w.model w.canonical_ta j.determinate v).1

end
end V3Main
