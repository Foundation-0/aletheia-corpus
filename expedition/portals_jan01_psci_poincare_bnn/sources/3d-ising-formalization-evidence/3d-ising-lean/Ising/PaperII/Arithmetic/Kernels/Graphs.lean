import Ising.PaperII.Arithmetic.Supports.Definitions
import Ising.PaperII.Arithmetic.SpinReversal.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2W: the lattice and torus graphs of stages P2J, P2G and P2N agree

Stage P2J (Appendix A) and stage P2G (section 3.3) define the nearest-neighbour graphs of `ℤ^d`
and of the torus `Λ_L = (ℤ/L)³` in slightly different forms: `p2J_lat d`, `p2J_torus L` there,
the step graphs `p2G_stepGraph u`, `p2G_siteGraph`, `p2G_torusGraph L` here. They are equal, for
every `d` and for every `L ≥ 0` (for `L = 1` both torus graphs have no edge, because their edges
join distinct sites). Hence the statements of the two stages are about the same graphs.

* `p2W_lat_eq_step`: `p2J_lat d = p2G_stepGraph (p2N_lu d)`;
* `p2W_lat_three`: `p2J_lat 3 = p2G_siteGraph`;
* `p2W_torus_eq`: `p2J_torus L = p2G_torusGraph L`;
* `p2W_torus_eq_tu`: both are the step graph of the unit vectors `p2N_tu` of stage P2N for the
  side lengths `(L, L, L)`;
* `p2W_graphs`: the four equalities together.
-/

namespace Ising3D

/-- The nearest-neighbour graph of `ℤ^d` of stage P2J (Appendix A) is the step graph of the unit
vectors of `ℤ^d` (stages P2G, P2N). -/
theorem p2W_lat_eq_step (d : ℕ) : p2J_lat d = p2G_stepGraph (p2N_lu d) := by
  ext x y
  exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩

/-- The nearest-neighbour graph of `ℤ³` of stage P2J is the one of stage P2G. -/
theorem p2W_lat_three : p2J_lat 3 = p2G_siteGraph :=
  p2W_lat_eq_step 3

/-- The nearest-neighbour graph of the torus `Λ_L` of stage P2J (Appendix A) is the one of stage
P2G (section 3.3), for every `L`. -/
theorem p2W_torus_eq (L : ℕ) : p2J_torus L = p2G_torusGraph L := by
  ext x y
  rw [p2J_torus, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ?_
  simp only [exAH_cAdj, exists_or]

/-- The torus graph is the step graph of the unit vectors of stage P2N for the side lengths
`(L, L, L)`. -/
theorem p2W_torus_eq_tu (L : ℕ) :
    p2J_torus L = p2G_stepGraph (p2N_tu fun _ : Fin 3 ↦ L) :=
  p2W_torus_eq L

/-- **The graphs of stages P2J, P2G and P2N are the same**: the lattice `ℤ^d`, the lattice `ℤ³`
and the torus `Λ_L` (every `L`). -/
theorem p2W_graphs (d L : ℕ) :
    p2J_lat d = p2G_stepGraph (p2N_lu d) ∧ p2J_lat 3 = p2G_siteGraph ∧
      p2J_torus L = p2G_torusGraph L ∧
      p2J_torus L = p2G_stepGraph (p2N_tu fun _ : Fin 3 ↦ L) :=
  ⟨p2W_lat_eq_step d, p2W_lat_three, p2W_torus_eq L, p2W_torus_eq_tu L⟩

end Ising3D
