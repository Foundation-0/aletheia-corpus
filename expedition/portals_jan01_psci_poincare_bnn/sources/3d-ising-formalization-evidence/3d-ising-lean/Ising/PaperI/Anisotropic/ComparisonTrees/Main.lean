import Ising.PaperI.Anisotropic.ComparisonTrees.Ends
import Ising.PaperI.Anisotropic.ComparisonTrees.Degree
import Ising.PaperI.Anisotropic.ComparisonTrees.Cauchy
import Ising.PaperI.Anisotropic.ComparisonTrees.Definitions
import Ising.PaperI.Anisotropic.ComparisonTrees.Jets
import Ising.PaperI.Anisotropic.ComparisonTrees.Minor
import Ising.PaperI.Anisotropic.ComparisonTrees.TreeMain

/-!
# Residual anisotropic gaps of the verifying audit (leaf of `CombQ2A*`)

The verifying audit (`evidence/audit3_2026_12_01/AUDIT4_verification_2026_12_01.txt`) listed
places of the anisotropic part of `manuscript/ising_obstructions_combined.tex` where the library
did not state what the tex says. They are closed in the files imported here; this file gives
one entry point per item.

* **A1** (Appendix A, l.2676-2781, gap G1): the tex's own assembly of the tree-amplitude
  lemma: the gap product and block grouping on the comparison tree, the characterisation of the
  realised local orders, the prefix factors and the sum over local-order families, and the
  product over trivalent vertices (`CombQ2ATree*.lean`).
* **A2** (CP1/CP2, l.980-1001): the comparison of jet fields for the concrete germs
  `𝒢 = exp 𝓕` and `𝒵 = exp 𝒫` and the assembled contradictions (`CombQ2AJets.lean`).
* **A3** (SLp1, l.1004-1016): independence of the jet monomials over `ℂ(q)`
  (`CombQ2AMinor.lean`).
* **A4** (ANAp5, l.392-396): Cauchy's bound per site (`CombQ2ACauchy.lean`).
* **A5** (ENp2, l.687-704): the Schur-complement comparison as regular multiples of `λ - 1` and
  `λ - q^r`, and for the normal form produced by the existence theorem, with no extra
  hypothesis (`CombQ2AEnds.lean`).
* **A6** (DE2, l.620-632): the degree bound along every path of generator transitions, without
  a resonance hypothesis where the tex has none (`CombQ2ADegree.lean`).
* **A7** (l.143-147): `F(z) = 𝓕(z², z²)` (`CombQ2ADefs.lean`).
-/

set_option autoImplicit false

namespace Ising3D

/-- **A1, G1(a)** (l.2676-2720): gap product and block grouping on the comparison tree. -/
alias combQ2A_main_A1a := combQ2A_tree_main_G1a

/-- **A1, G1(b)** (l.2677-2684): realised local orders and arc gaps. -/
alias combQ2A_main_A1b := combQ2A_tree_main_G1b

/-- **A1, G1(c)** (l.2738-2756): prefix factors and the sum over local-order families. -/
alias combQ2A_main_A1c := combQ2A_tree_main_G1c

/-- **A1, G1(d)** (l.2779-2781): `u₁ u₂ u₃ = ζ` and the product over trivalent vertices. -/
alias combQ2A_main_A1d := combQ2A_tree_main_G1d

/-- **A2** (l.994-999): no algebraic differential equation for `𝒫` by the jet-growth route. -/
alias combQ2A_main_A2_P := combQ2A_jets_P_no_ADE

/-- **A2** (l.994-999): no algebraic differential equation for `𝒢 = exp 𝓕`. -/
alias combQ2A_main_A2_G := combQ2A_jets_G_no_ADE

/-- **A2** (l.994-999): no algebraic differential equation for `𝒵 = exp 𝒫`. -/
alias combQ2A_main_A2_Z := combQ2A_jets_Z_no_ADE

/-- **A3** (l.1004-1016): the jet monomials are linearly independent over `ℂ(q)`. -/
alias combQ2A_main_A3 := combQ2A_minor_jetMonomial_linearIndependent_complex

/-- **A4** (l.392-396): Cauchy's bound for `[z^k] log D_X / |V|`. -/
alias combQ2A_main_A4 := combQ2A_cauchy_per_site

/-- **A5** (l.696-701): the difference of the Schur complements as regular multiples of
`λ - 1` and `λ - q^r`. -/
alias combQ2A_main_A5 := combQ2A_ends_schur_diff_lambda

/-- **A5** (l.687-704) for the normal form produced by the existence theorem. -/
alias combQ2A_main_A5_exists := combQ2A_ends_exists

/-- **A6** (l.628-632): the degree bound along a path of generator transitions. -/
alias combQ2A_main_A6 := combQ2A_path_degree

/-- **A6** (l.630-632): the endpoint clauses, without resonance hypothesis. -/
alias combQ2A_main_A6_endpoint := combQ2A_path_endpoint

/-- **A7** (l.143-147): `F(z) = 𝓕(z², z²)`. -/
alias combQ2A_main_A7 := combQ2A_iso_F_eq

end Ising3D
