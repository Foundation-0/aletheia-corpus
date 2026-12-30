module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.SiegelCone

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def siegelCoords (τ : Matrix (Fin g) (Fin g) ℂ) : SiegelIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem siegelMatrix_siegelCoords {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    siegelMatrix (siegelCoords τ) = τ := by
  ext i j
  rw [siegelMatrix_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [siegelCoords, h.le, not_le.2 h, h.ne]
  · simp only [siegelCoords, le_refl, dite_true, ite_true]
    ring
  · simp [siegelCoords, h.le, not_le.2 h, h.ne, hτ.apply i j]

def coneMap (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : BaseIndex g → ℂ) : BaseIndex g → ℂ :=
  fun o => o.elim (x none * factor (baseMatrix x)) fun p => siegelCoords (act (baseMatrix x)) p

theorem baseMatrix_coneMap {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : BaseIndex g → ℂ) :
    baseMatrix (coneMap act factor x) = act (baseMatrix x) := by
  exact siegelMatrix_siegelCoords (hact _ (isSymm_siegelMatrix _))

theorem coneMap_none (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : BaseIndex g → ℂ) :
    coneMap act factor x none = x none * factor (baseMatrix x) := rfl

def partialInversion (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def inversionVector (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def inversionFactor (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end AbcNumberFields.ThetaHeights
