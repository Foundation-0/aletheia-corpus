import Ising.Shared.DifferentialEquations.Chudnovsky.System
import Ising.Shared.DifferentialEquations.Chudnovsky.Companion
import Ising.Shared.DifferentialEquations.Chudnovsky.GBound

/-!
# Chudnovsky's theorem over `ℚ` (interface statement)

The minimal differential operator of a G-series over `ℚ` satisfies Galochkin's condition:
`chudnovsky_galochkin`. This file holds the statement used by the rest of the
André–Chudnovsky–Katz development; it is derived from the system form `chud_system` applied to
the companion system of the operator (`ChudCompanion.lean`, `ChudGBound.lean`).
-/

open Polynomial

namespace Ising3D

/-- **Chudnovsky's theorem over `ℚ`.** Let `P` be a G-series annihilated by
`L = Σ_{i ≤ n} c i ∂ ^ i` with `c i ∈ ℤ[X]`, `c n ≠ 0`, `n ≥ 1`, and suppose that
`P, P', …, P^{(n-1)}` are linearly independent over `ℚ[X]` (that is, `n` is the minimal order
of a nonzero annihilator). Then `L` satisfies Galochkin's condition. -/
theorem chudnovsky_galochkin (P : PowerSeries ℚ) (hP : AckGSeries P) (c : ℕ → ℤ[X]) (n : ℕ)
    (hn : 0 < n) (hcn : c n ≠ 0)
    (hann : ∑ i ∈ Finset.range (n + 1), (c i).map (Int.castRingHom ℚ) •
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0)
    (hmin : ∀ l : ℕ → ℚ[X], ∑ i ∈ Finset.range n, l i •
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P = 0 → ∀ i < n, l i = 0) :
    AckGalochkin c n := by
  obtain ⟨C, hG⟩ := chud_gvec_of_gseries P hP n
  have hT0 : (c n).map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hcn
  obtain ⟨C', hC'⟩ := chud_system hn ((c n).map (Int.castRingHom ℚ)) (chudIntPoly_map_mem _) hT0
    (chudCompanion (fun k ↦ (c k).map (Int.castRingHom ℚ)) n) _
    (chud_companion_ode P (fun k ↦ (c k).map (Int.castRingHom ℚ)) n hann) C hG
    (chud_companion_indep P n hmin)
  refine ⟨C', fun s ↦ ?_⟩
  obtain ⟨q, hq0, hqC, hq⟩ := hC' s
  refine ⟨q, hq0, hqC, fun m hm i hi j ↦ ?_⟩
  have h1 := hq m hm ⟨0, hn⟩ ⟨i, hi⟩
  rw [← chud_ackRemU_eq_chudH (fun k ↦ (c k).map (Int.castRingHom ℚ)) n hn m i hi,
    ← chud_ackRemU_map] at h1
  obtain ⟨z, hz⟩ := (chudIntPoly_mem_iff _).mp h1 j
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_map, smul_eq_mul, eq_intCast] at hz
  have hm0 : ((m.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  refine ⟨z, ?_⟩
  have h2 : (((q : ℤ) * (ackRemU c n m i).coeff j : ℤ) : ℚ) =
      (((m.factorial : ℕ) : ℤ) * z : ℤ) := by
    push_cast
    rw [← hz]
    field_simp
  exact_mod_cast h2

end Ising3D
