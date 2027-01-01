import Continuum.LowStable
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

open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
open UniversalDet.Foundations
open CanonicalContinuum.Positions
variable {ρ : UniversalDet.Ord}
local notation "I₀" => ρ.toZFSet
local notation "Y₀" => η.toZFSet
def Extra (V I Y C x : Z) := (∀ i ∈ x, i ∈ Y) ∧ x ∉ C ∧ Check V I Y x

theorem extra_code : Expressible (fun M (v : Fin 4 → Z) => Extra M (v 0) (v 1) (v 2) (v 3)) := by
  unfold Extra
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  exact check_code _ _ _

theorem persist (b : Base M P R) (h : IsTop P R t) (i : I ∈ M) (y : Y ∈ M)
    (c : C ∈ M) (u : U ∈ M) (g : Forcing.Generic M P R G)
    (a : val G U ∈ result V₁ I Y) (n : val G U ∉ C) :
    ∃ p ∈ P, ∀ H, Forcing.Generic M P R H → p ∈ H →
      val H U ∈ result (extension M H) I Y ∧ val H U ∉ C := by
  let z := ![check t I,check t Y,check t C,U]
  have m := b.model
  have k := b.point h.1
  have v : InModel M z := by
    intro j; fin_cases j
    · exact check_mem m k i
    · exact check_mem m k y
    · exact check_mem m k c
    exact u
  obtain ⟨φ,e⟩ := extra_code
  have r (H : Z) (q : Forcing.Generic M P R H) :
      Holds (extension M H) φ (val H ∘ z) ↔
      val H U ∈ result (extension M H) I Y ∧ val H U ∉ C := by
    have s := b.ground q
    have o := b.zf q
    have x := (eval_extension M H _).mpr ⟨U,u,rfl⟩
    have eq : val H ∘ z = ![I,Y,C,val H U] := by
      funext j; fin_cases j
      · exact val_check (h.member q) _
      · exact val_check (h.member q) _
      · exact val_check (h.member q) _
      rfl
    rw [eq,result_iff]
    have a : InModel (extension M H) ![I,Y,C,val H U] := by
      intro j; fin_cases j; exact s i; exact s y; exact s c; exact x
    refine (e _ o.trans (fun _ => False) _ a).trans ?_
    exact ⟨fun d => ⟨⟨⟨fun _ l => d.1 _ l,x⟩,(Positions.check_iff o (s i) (s y)).mp d.2.2⟩,d.2.1⟩,
      fun d => ⟨fun _ l => d.1.1.1 l,d.2,(Positions.check_iff o (s i) (s y)).mpr d.1.2⟩⟩
  obtain ⟨p,l,f⟩ := (b.truth g φ z v).mp ((r G g).mpr ⟨a,n⟩)
  exact ⟨p,g.cond _ l,fun H q j => (r H q).mp (b.sound q j φ z v f)⟩

end
end CanonicalContinuum.Low
