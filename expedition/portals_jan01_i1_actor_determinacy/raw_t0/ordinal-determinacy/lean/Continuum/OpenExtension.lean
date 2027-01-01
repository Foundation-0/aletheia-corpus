import Continuum.OpenTable
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

def Reads (M V R G : Z) :=
  ∀ η : UniversalDet.Ord, η.toZFSet ∈ V → ∀ X ∈ V, X ⊆ η.toZFSet →
    ∃ A, OD M A ∧ Down η.toZFSet R A ∧ X = readBits η.toZFSet G A

theorem Core.ground (c : Core M N) (b : Base N P R) (g : Generic N P R G)
    (v : ModelsZFC V) (s : N ⊆ V) (j : G ∈ V)
    (h : ∀ η : UniversalDet.Ord, η.toZFSet ∈ V → η.toZFSet ∈ M)
    (p : OD M P) (r : OD M R) (e : Reads M V R G) : Geology.Ground (HOD M) V := by
  obtain ⟨I,d⟩ := c.basis b p r
  have m := c.ambient
  have z := hod_zfc m
  have a := d.base
  have k := d.generic g
  have y := a.zfc k z.2
  refine ⟨z,_,_,_,a,k,?_⟩
  suffices u : V ⊆ extension (HOD M) (traceFilter M P R I G) by
    ext x
    exact ⟨fun i => u i,fun i => d.contained c g v.1 s j i⟩
  apply Recovery.by_ordinals v y
  · exact fun η i => a.ground k (ordinal_hod m (h η i) (isOrdinal_toZFSet _))
  intro η i X u w
  obtain ⟨A,o,t,l⟩ := e η i X u w
  have q := ordinal_hod m (h η i) (isOrdinal_toZFSet _)
  rw [l,d.same_bits g q o t]
  exact read_mem y.1 (a.ground k q) (a.generic_mem k) (a.ground k (d.table q o))

end
end CanonicalContinuum.Parameters
