import GaussianModel.MaassForms.AdicConstants.Scale

namespace PCurvatureTheory.Hull
open Filter

class AnyUnit where
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  N : ℕ → ℕ
  pos (n) : 0 < N n
  dvd {k : ℕ} : 0 < k → ∀ᶠ n in atTop, k ∣ N n

namespace AnyUnit
variable [AnyUnit]

theorem tendsto : Tendsto N atTop atTop :=
  tendsto_atTop.2 fun k => (dvd k.succ_pos).mono fun n h => k.le_succ.trans (Nat.le_of_dvd (pos n) h)

@[reducible] def scale : Maass.Scale where
  I := ℕ
  𝒰 := 𝒰
  N := N
  tendsto_N := tendsto.mono_left le_atTop
  base := N
  base_pos := pos
  base_le _ := le_rfl
  le_base := ⟨1, by simp⟩

end AnyUnit
end PCurvatureTheory.Hull
