import Continuum.LowReadK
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
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}

theorem successor_name (φ : Form (Fin 1)) : ∃ ψ, ∀ V : Z, V.IsTransitive → ∀ α β : UniversalDet.Ord,
    Long.Specifies φ V α.toZFSet → Next V α β → Long.Specifies ψ V β.toZFSet := by
  have e : Expressible (fun V (v : Fin 1 → Z) =>
      ∃ x ∈ V, Holds V φ (fun _ => x) ∧ Rows.NextTest V x (v 0)) := by
    apply Expressible.bound
    exact (pure_expr φ (fun _ => none)).conj (Rows.next_code _ _)
  obtain ⟨ψ,t⟩ := e
  refine ⟨ψ,?_⟩
  intro V m α β a n
  refine ⟨n.mem,fun x i => (t V m (fun _ => False) (fun _ => x) (fun _ => i)).trans ?_⟩
  constructor
  · rintro ⟨z,p,g,q⟩
    obtain rfl := (a.2 _ p).mp g
    have u := (Listing.ordinal_iff.mp q.1).toZFSet_rank_eq
    have h : x.rank.toZFSet ∈ V := by rwa [u]
    have l : Next V α x.rank := (Rows.next_iff h).mp (by rwa [u])
    exact u.symm.trans (congrArg Ordinal.toZFSet (Rows.next_unique l n))
  rintro rfl
  exact ⟨_,a.1,(a.2 _ a.1).mpr rfl,(Rows.next_iff n.mem).mpr n⟩


theorem width_formulas (high : Bool) : ∃ φ, ∀ H : Z, H.IsTransitive → omegaZ ∈ H →
    ∀ α β, Next H Ω₀ α → Next H α β →
      Long.Specifies φ H (Long.targetWidth high α β).toZFSet := by
  obtain ⟨o,q⟩ := names_first
  obtain ⟨p,b⟩ := successor_name o
  cases high
  · exact ⟨o,fun _ h i _ _ t _ => q _ h i _ t⟩
  exact ⟨p,fun _ h i _ _ t s => b _ h _ _ (q _ h i _ t) s⟩

theorem Window.second (v : Window H M V α τ ε) (c : Reuse.Reflects M ε)
    (n : Next M α β) (l : β < ε) : Next H α β := by
  have t := v.lists
  have j := v.sides
  have a := v.old.sub (v.ordinal v.cut)
  exact between j.up j.sub (mirror v.old.outer c v.cut l n) ((t.successor a v.width).mp n)

end
end CanonicalContinuum.Low
