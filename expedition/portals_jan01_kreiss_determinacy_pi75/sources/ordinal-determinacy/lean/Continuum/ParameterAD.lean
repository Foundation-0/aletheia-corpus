import Continuum.ParameterLevels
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

/-- An enumeration may include extraneous values. One real marks exactly
the indices to retain. -/
theorem from_real (m : ModelsZF M) (d : ModelsZF D) (s : D ⊆ M)
    (r : Collapse.reals M ⊆ D) (a : A ∈ M) (l : Lists D omegaZ A) : A ∈ D := by
  obtain ⟨F,f,u,h⟩ := l
  let B := readBits omegaZ A F
  have v : B ∈ D := r (in_space.mpr ⟨by unfold B readBits; exact sep_subset,
    read_mem m m.omega_mem a (s f)⟩)
  have e : Expressible (fun _ (w : Option (Fin 2) → Z) =>
      ∃ i ∈ w (some 0), pair i (w none) ∈ w (some 1)) := by firstOrder
  have k : A = (⋃₀ ⋃₀ F).sep (fun z => ∃ i ∈ B, pair i z ∈ F) := by
    ext z
    rw [mem_sep]
    constructor
    · intro t
      obtain ⟨i,g,w⟩ := h _ t
      exact ⟨Referee.beneath w,i,mem_sep.mpr ⟨g,z,t,w⟩,w⟩
    rintro ⟨_,i,j,w⟩
    obtain ⟨_,x,t,p⟩ := mem_sep.mp j
    exact u p w ▸ t
  rw [k]
  exact e.sep d (d.union _ (d.union _ f)) ![B,F] (by intro i; fin_cases i; exact v; exact f)

theorem strategy (m : ModelsZF M) (d : ModelsZF D) (s : D ⊆ M)
    (r : Collapse.reals M ⊆ D) {σ : Strategy (Letter omegaZ)} (a : strategyZ σ ∈ M) :
    strategyZ σ ∈ D := by
  have z₀ := hod_zfc d
  have k := z₀.1.omega_mem
  obtain ⟨F,f,h,w⟩ := Referee.strategy_list z₀ k le_rfl k (Lists.idle z₀.1 k) σ
  exact from_real m d s r a ⟨_,(HOD.od f).1,h,w⟩

theorem ad_down (m : ModelsZF M) (d : ModelsZF D) (s : D ⊆ M)
    (r : Collapse.reals M ⊆ D) (a : Star.AD M) : Star.AD D := by
  intro A h
  rcases a _ ⟨s h.1,h.2⟩ with ⟨σ,i,w⟩|⟨σ,i,w⟩
  · exact .inl ⟨σ,strategy m d s r i,fun x b => w x (s b)⟩
  exact .inr ⟨σ,strategy m d s r i,fun x b => w x (s b)⟩

end
end CanonicalContinuum.Parameters
