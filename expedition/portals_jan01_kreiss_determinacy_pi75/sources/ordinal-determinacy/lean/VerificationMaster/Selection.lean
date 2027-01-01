import VerificationMaster.LabelList

namespace VerificationMaster.Selection
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small ExteriorHigh Foundations Descriptive
variable {M X K A B U Z' : Z} {χ : Ord} {μ : List (Letter X) → Z} {x : Play (Letter X)}

/-- The dimension and label maps are internal. A proper projection occurs
at some strictly shorter prefix, which need not have length equal to
the dimension in a general weak system. -/
structure WeakSystem (M X K : Z) (χ : Ord) (d : List (Letter X) → ℕ)
    (μ : List (Letter X) → Z) : Prop where
  support : K ∈ M
  dimension : dimensions d ∈ M
  internal : labels μ ∈ M
  distinct : ∀ s t, d s = d t → μ s = μ t → s = t
  bound : ∀ l, d l ≤ l.length
  measure : ∀ l, TA.IsMeasure M (tuples M K (d l)) (μ l)
  complete : ∀ l, TA.CompleteBelow M χ.toZFSet (μ l)
  projects : ∀ l, ∀ i < d l, ∃ k < l.length, d (l.take k) = i ∧
    ∀ B ∈ M, B ⊆ tuples M K i →
      (B ∈ μ (l.take k) ↔ restrictPre M K (d l) B ∈ μ l)

/-- A tower uses one internal sequence of measures with the indicated
domains, and all earlier entries are its projective images. -/
def Tower (M K : Z) (ρ : ℕ → Z) :=
  seqZ ρ ∈ M ∧ (∀ n, TA.IsMeasure M (tuples M K n) (ρ n)) ∧
  ∀ n i : ℕ, i ≤ n → ∀ B ∈ M, B ⊆ tuples M K i →
    (B ∈ ρ i ↔ restrictPre M K n B ∈ ρ n)

def Selects (M K : Z) (d : List (Letter X) → ℕ) (μ : List (Letter X) → Z)
    (x : Play (Letter X)) (ρ : ℕ → Z) :=
  Tower M K ρ ∧ ∃ k : ℕ → ℕ, seqZ (fun i => natZ (k i)) ∈ M ∧
    ∀ n, d (prefixAt x (k n)) = n ∧ μ (prefixAt x (k n)) = ρ n

theorem weak (m : ModelsZF M) (hx : X ∈ M) (s : System M X K χ μ)
    (d : Function.Injective μ) : WeakSystem M X K χ List.length μ := by
  refine ⟨s.support,lengths m hx,s.internal,fun _ _ _ h => d h,fun _ => le_rfl,
    s.measure,s.complete,?_⟩
  intro l i h
  exact ⟨i,h,by simp [List.length_take,h.le],s.projects _ _ h.le⟩

theorem along (m : ModelsZF M) (hx : X ∈ M) (s : System M X K χ μ)
    (a : playZ x ∈ M) : Tower M K (fun i => μ (prefixAt x i)) := by
  refine ⟨sequence m hx s.internal a,fun n => ?_,?_⟩
  · simpa only [Search.prefix_length] using s.measure (prefixAt x n)
  intro n i h B b k
  have z := s.projects (prefixAt x n) i (by simpa only [Search.prefix_length] using h) B b k
  simpa only [Search.prefix_length,Search.prefix_take x h] using z

theorem unique (m : ModelsZF M) (hx : X ∈ M) (s : System M X K χ μ)
    (a : playZ x ∈ M) (ρ : ℕ → Z) :
    Selects M K List.length μ x ρ ↔ ρ = fun n => μ (prefixAt x n) := by
  constructor
  · rintro ⟨_,k,_,h⟩
    funext n
    obtain ⟨d,t⟩ := h n
    rw [Search.prefix_length] at d
    rwa [d,eq_comm] at t
  rintro rfl
  exact ⟨along m hx s a,id,natural m,fun n => ⟨Search.prefix_length _ _,rfl⟩⟩

theorem representation (m : ModelsZF M) (hx : X ∈ M) (s : System M X K χ μ)
    (a : playZ x ∈ M) :
    (∃ ρ, Selects M K List.length μ x ρ ∧ WellFoundedTower M K ρ) ↔
      WellFoundedTower M K (fun n => μ (prefixAt x n)) := by
  simp_rw [unique m hx s a]
  simp

end
end VerificationMaster.Selection
