import V3Main.Schemes
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Expanded UniversalDet.OrdinalDefinition V3Transfer
variable {U V L E T : Z}
local notation "w₀" => omegaZ
open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => CanonicalContinuum.Binary.conditions M w₀ E₀
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

open V3Invariant

open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
local notation "J₀" => V3Invariant.J B

open V3Reflection CanonicalContinuum.Labels
local notation "JI" => V3Invariant.J
local notation "II" => V3Invariant.I
local notation "e₀" => V3Invariant.Two

/-- At every extension, with the unresolved small-measurable clause
    expressed as an exact equivalence. -/
def Invariants (M : Z) :=
  V3Invariant.All M ∧ II M ∅ ⊂ Ghod M ∧
  ∃ δ κ : UniversalDet.Ord, Next M Ω₀ δ ∧ Next M δ κ ∧
    (∀ S ∈ JI M, S ⊆ δ.toZFSet →
      ∃ A, IsPayoff (JI M) e₀ A ∧ S ∈ Hod M A ∧ S ∈ II M A ∧
        ∀ ⦃V⦄, Geology.Ground M V → S ∈ JI V) ∧
    OD (JI M) (slice M κ) ∧
    (∀ C, Omega.Club M κ C → (∃ x ∈ C, x ∈ slice M κ) ∧ ∃ x ∈ C, x ∉ slice M κ) ∧
    (∀ A, IsPayoff (JI M) e₀ A → slice M κ ∉ II M A) ∧
    Boundary.AD (JI M) ∧ Boundary.OmegaOne (JI M) δ.toZFSet ∧
    Cutoffs.Measurable (HOD (JI M)) δ ∧
    ((¬ ∃ α, Cutoffs.Measurable (II M ∅) α) ↔
        ∀ α < δ, ¬ Cutoffs.Measurable (HOD (JI M)) α)

theorem invariants (j : Integration.Joint Ω D K W) (v : Geology.Ground W M) : Invariants M := by
  have i := V3Invariant.on_pair j v
  have d := i.model
  obtain ⟨δ,l⟩ := next_exists d.m.1 d.m.1.omega_mem
  obtain ⟨κ,n⟩ := next_exists d.m.1 l.mem
  obtain ⟨q,h,p,r⟩ := first_two d i.canonical_ta l n
  exact ⟨i,strict_on_pair j v,δ,κ,l,n,q,h,p,r,
    first_measurable_candidate d i.canonical_ta (V3Invariant.FiniteSupport.first d.m.1 l)⟩

def Reflection (W : Z) :=
  (∀ ν : UniversalDet.Ord, ν.toZFSet ∈ W → Ω₀ ≤ ν →
    V3Main.Club W ν.toZFSet (AlphabetResults W) ∧
    ∀ z ∈ Search.Code.Small.sequences W ν.toZFSet, Enhanced W ν.toZFSet z ∧
      ∀ α, Next W Ω₀ α → Lists W α.toZFSet (V3Reflection.rows W z)) ∧
  ∃ t ∈ V3Reflection.reals W, (∀ I, Ideal W I → t ∈ I → WinningIdeal W I ∧
      ∃ α β : UniversalDet.Ord, α.toZFSet ∈ W ∧ Ω₀ ≤ α ∧ Arithmetic.EqualSize W α.toZFSet I ∧
      Next W α β ∧ Lists W β.toZFSet (traceFamily W I)) ∧ Eventual W t

theorem reflect_all (m : ModelsZFC W) (u : UniversalOD W) : Reflection W :=
  ⟨fun _ k o => letters m k o (u _ k (Ordinal.omega0_pos.trans_le o)),
    ideal_theorem m (u Ω₀ m.1.omega_mem Ordinal.omega0_pos)⟩

def Applications (D W : Z) :=
  CH W ∧ ¬ Boundary.Wellorderable D (Boundary.Cantor D) ∧
  (∀ s : ℕ → Z, seqZ s ∈ W → (∀ i, (s i).IsOrdinal) →
      ∀ B, Geology.Ground B W → seqZ s ∈ B) ∧
  Reflection W ∧ (∀ κ, Omega.Big W κ → OmegaStrong W κ) ∧ ¬ HODHypothesis W ∧
  Captured D W ∧ Five D W ∧
  (∃ W', Chosen W W' ∧ PairProperties W W' ∧ SameOrders D W W' ∧ Five D W') ∧
  (∃ δ ε H C, Bits.Cohen W δ ε H ∧ Split D W (extension W H) C ∧
    ∀ D' W', Five D' W' → W' ≠ extension W H ∧ W' ≠ C) ∧
  ∀ ⦃M⦄, Geology.Ground W M → Ghod M = Ghod W ∧ Invariants M

theorem applications (j : Integration.Joint Ω D K W) (a : Actual D W G) (g : Unified.ParameterGames D W) :
    Applications D W := by
  obtain ⟨ch,c,f,h,δ,ε,H,C,b,s⟩ := pair_example j a g
  obtain ⟨o,n⟩ := hod_failure j
  exact ⟨ch,no_real_order j.zf j.ad,grounds j,reflect_all j.zfc j.determinate,o,n,c,f,h,
    ⟨δ,ε,H,C,b,s,fun _ _ v => distinct s v⟩,fun _ v => ⟨Ghod.eq j.zfc j.countable v,invariants j v⟩⟩

end
end V3Main
