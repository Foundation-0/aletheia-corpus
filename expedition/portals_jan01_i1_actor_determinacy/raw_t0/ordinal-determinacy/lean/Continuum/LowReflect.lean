import Continuum.LowNecessary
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
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
local notation "KD" => rankIn K ε
open UniversalDet.Foundations UniversalDet.Comparison.Hull
theorem low_rank (v : ModelsZF V) (g : Γ ∈ V) (n : Next V γ ε)
    (a : x ∈ Star.hereditary V Γ) : x.rank < ε := by
  obtain ⟨_,h,t,k,u⟩ := (Star.member v).mp a
  exact (rank_lt_of_mem k).trans (Star.height v g n h t u)

theorem in_cut (k : ModelsZF K) (r : Reuse.Reflects K ε) (l : α < ε) : A₀ ∈ KD :=
  rankIn_iff.mpr ⟨low k r.1 l,(Ordinal.rank_toZFSet _).trans_lt l⟩

theorem cut_ord (a : A₀ ∈ KD) : α < ε := by
  have l := (rankIn_iff.mp a).2
  rwa [Ordinal.rank_toZFSet] at l

theorem reflect_od (k : ModelsZF K) (r : Reuse.Reflects K ε) (a : A ∈ KD) :
    OD KD A ↔ OD K A := by
  rw [← gen_iff r.2.1,← gen_iff k]
  exact (generated_code (0 : Fin 1)).transfer r.2.2 r.2.1.trans k.trans ![A]
    (by intro i; fin_cases i; exact a)

theorem reflect_psi (k : ModelsZF K) (r : Reuse.Reflects K ε) :
    Psi KD ↔ Psi K := by
  rw [← psi_iff k,← psi_iff r.2.1]
  exact finite_transfer r.2.2 psiFormula (v := Empty.elim) (fun i => i.elim)

theorem reflect_bad (k : ModelsZF K) (r : Reuse.Reflects K ε) (x : X ∈ KD) (a : A ∈ KD) :
    Broken KD X A ↔ Broken K X A :=
  (broken_code (0 : Fin 2) 1).transfer r.2.2 r.2.1.trans k.trans ![X,A]
    (by intro i; fin_cases i; exact x; exact a)

theorem cut_payoff (v : ModelsZF V) (g : Γ ∈ V) (n : Next V γ ε)
    (z : View (Star.hereditary V Γ) V X) (s : K ⊆ V) (k : ModelsZF K) (r : Reuse.Reflects K ε) :
    IsPayoff KD X A ∧ OD KD A ↔ IsPayoff K X A ∧ OD K A := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨⟨(rankIn_iff.mp p.1).1,p.2⟩,(reflect_od k r p.1).mp h⟩
  rintro ⟨p,h⟩
  have a := z.payoffs _ ⟨s p.1,p.2⟩
  have y := rankIn_iff.mpr ⟨p.1,low_rank v g n a⟩
  exact ⟨⟨y,p.2⟩,(reflect_od k r y).mpr h⟩

end
end CanonicalContinuum.Low
