import Continuum.LowTables
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open CanonicalContinuum.Positions CanonicalContinuum.Algebras
open UniversalDet.Comparison.Hull

structure Window (H M V : Z) (α τ ε : UniversalDet.Ord) : Prop where
  sides : Bridge (rankIn M ε) H V
  old : Width.Full (rankIn M ε) M
  ord : ∀ η : UniversalDet.Ord, η.toZFSet ∈ H ↔ η < ε
  first : Next H Ω₀ α
  width : α ≤ τ
  cut : α < ε
  height : ε.toZFSet ∈ M
  lists : ListsFrom M V τ

theorem window (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (g : Forcing.Generic M P₀ R₀ G)
    (c : Reuse.Good M ε) (u : Ready M γ ε) (a : Next M Ω₀ α)
    (z : α ≤ τ) (l : τ < γ) : Window (Star.hereditary V₁ Γ) M V₁ α τ ε := by
  have b := interval m g c.2 c.1.2.1 u
  have t := (a.above m.1 m.1.omega_mem).le.trans z
  have j := Low.lists u m g t l
  have n := (successor u m cnt g (High.big m.1 c.2) (High.strong m c.2)).1
  have e := (z.trans_lt l).trans u.below
  have d := mirror m.1 c.1 (t.trans_lt (l.trans u.below)) e a
  exact ⟨b,Width.full_rank m.1 c.1.2.1,fun _ => ordinal_iff b.outer (j.sub u.row)
    u.infinite.le n,between b.up b.sub d ((j.successor m.1.omega_mem t).mp a),
    z,e,c.1.1,j⟩

namespace Window
variable (v₀ : Window H M V α τ ε)
include v₀

theorem ordinal (l : η < ε) : Δ ∈ rankIn M ε :=
  rankIn_iff.mpr ⟨low v₀.old.outer v₀.height l,(Ordinal.rank_toZFSet _).trans_lt l⟩

theorem charts (l : η < ε) : Tables (rankIn M ε) V A₀ Δ :=
  small_tables v₀.old v₀.lists (Limit.Packing.sub v₀.width) (v₀.ordinal v₀.cut) (v₀.ordinal l)

end Window

theorem one_reader : ∃ χ : Form (Fin 2), ∀ H M V α τ ε, Window H M V α τ ε →
    ∀ η : UniversalDet.Ord, η.toZFSet ∈ H → ∀ C ∈ H,
      Holds H χ ![η.toZFSet,C] ↔ C = result V α.toZFSet η.toZFSet := by
  obtain ⟨o,n⟩ := names_first
  obtain ⟨χ,u⟩ := read_code o (0 : Fin 2) 1
  refine ⟨χ,?_⟩
  intro H M V α τ ε v η i C k
  have b := v.sides
  have r := n H b.trans (b.up b.inner.omega_mem) α v.first
  exact (u H b.trans (fun _ => False) ![η.toZFSet,C] (by intro j; fin_cases j; exact i; exact k)).trans
    (read_iff b (v.charts ((v.ord η).mp i)) r k)

end
end CanonicalContinuum.Low
