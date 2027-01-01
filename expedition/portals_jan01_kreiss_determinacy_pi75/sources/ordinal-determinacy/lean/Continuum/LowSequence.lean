import Continuum.LowSegments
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
variable {o : Omega.Big M ε} {r₀ : PowerBound M ε}
local notation "C₀" => ε.toZFSet

def NextStep (M P E F h y : Z) :=
  ∃ X ∈ E, Advance M X y P E F ∧
    ∀ i ∈ M, ∀ z ∈ E, pair i z ∈ h → ∀ u ∈ z, u ∈ X

def Sequence (M P E F D H : Z) := IsFunc D E H ∧
    ∀ i ∈ D, ∀ j ∈ i, ∀ x ∈ E, ∀ y ∈ E, pair j x ∈ H → pair i y ∈ H → Advance M x y P E F

include w

theorem advance (m : ModelsZFC M) (o : Omega.Big M ε) (r : PowerBound M ε)
    (f : F ∈ M) (d : IsFunc E₀ P₀ F) (k : β < ε) :
    ∃ y ∈ E₀, Advance M β.toZFSet y P₀ E₀ F := by
  obtain ⟨α,l,u⟩ := representatives w o r f k
  obtain ⟨δ,a,h⟩ := bounds w m o f d l
  let i := Order.succ (max β (max α δ))
  have v : max β (max α δ) < i := Order.lt_succ _
  have e : i < ε := (o.limit m.1).succ_lt (max_lt k (max_lt l a))
  obtain ⟨p,t,s⟩ := (max_lt_iff.mp v).imp_right max_lt_iff.mp
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr e,Ordinal.toZFSet_mem_toZFSet_iff.mpr p,?_⟩
  intro j g z n b
  obtain ⟨j',j₀,q,y,x,c⟩ := u _ g _ n b
  refine ⟨j',Limit.Packing.sub t.le j₀,q,y,x,?_,c⟩
  intro k hv
  obtain ⟨b,v,g⟩ := h _ j₀ _ y x _ hv
  exact ⟨b,Limit.Packing.sub s.le v,g⟩

theorem series (m : ModelsZFC M) (o : Omega.Big M ε) (r : PowerBound M ε)
    (f : F ∈ M) (d : IsFunc E₀ P₀ F) :
    ∃ H ∈ M, Sequence M P₀ E₀ F Γ H := by
  let Y := histories M Γ E₀
  let R := filterPairs (prod Y E₀) (NextStep M P₀ E₀ F)
  have e : Expressible (fun M (v : Option (Option (Option (Fin 3))) → Z) =>
      NextStep M (v (some (some (some 0)))) (v (some (some (some 1))))
        (v (some (some (some 2)))) (v (some none)) (v none)) := by
    unfold NextStep
    apply Expressible.bounded
    exact (advance_code _ _ _ _ _).conj (by firstOrder)
  have v : R ∈ M := Long.filter_in m.1 (m.1.product (histories_mem m.1 w.row w.height) w.height) e
    (i := ![P₀,E₀,F]) (by intro i; fin_cases i; exact (base w).order.conditions; exact w.height; exact f)
    (fun _ _ _ => Iff.rfl)
  have h : ∀ i ∈ Γ, ∀ H ∈ M, IsFunc i E₀ H → ∃ y ∈ E₀, pair H y ∈ R := by
    intro i t H u g
    obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
    obtain ⟨β,a,b⟩ := o.reg _ (l.trans w.below) H u g
    obtain ⟨y,k,z⟩ := advance w m o r f d a
    have x : H ∈ Y := in_histories (Limit.Packing.sub l.le) u g
    exact ⟨_,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x,k⟩,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr a,
      z,fun i _ _ _ j _ q => b i (pair_mem_prod.mp (g.1 j)).1 _ j q⟩⟩
  obtain ⟨H,u,g,a⟩ := Coding.history m w.row _ w.height _ v h
  refine ⟨H,u,g,?_⟩
  intro i hi j hj x hx y hy p q
  obtain ⟨_,X,t,b,k⟩ := pair_filterPairs.mp (a i hi y q)
  have l := m.1.trans _ (m.1.trans _ w.row hi) hj
  have z := isOrdinal_toZFSet ε
  exact downward (fun _ h => k j l x hx (take_pair.mpr ⟨p,hj⟩) _ h)
    (z.mem t) (z.mem hx) (z.mem hy) b

end
end CanonicalContinuum.Low
