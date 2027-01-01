import Ising.PaperI.Anisotropic.Transfer.Elem
import Ising.PaperI.Anisotropic.Transfer.Euler
import Ising.PaperI.Anisotropic.Transfer.Graph
import Ising.Shared.Lattice.PeriodicBoxes.GraphCauchyBound
import Ising.PaperI.Anisotropic.Transfer.Transfer
import Ising.PaperI.Anisotropic.Transfer.Artanh
import Ising.PaperI.Anisotropic.Transfer.Degree
import Ising.PaperI.Anisotropic.Transfer.Schur
import Ising.PaperI.Anisotropic.Transfer.EndsReg
import Ising.PaperI.Anisotropic.Transfer.Ends
import Ising.PaperI.Anisotropic.Transfer.Resolvent
import Ising.PaperI.Anisotropic.Transfer.Reparam
import Ising.PaperI.Anisotropic.Transfer.Width
import Ising.PaperI.Anisotropic.Transfer.Jets
import Ising.PaperI.Anisotropic.Transfer.Minor
import Ising.PaperI.Anisotropic.Transfer.TreeOrder
import Ising.PaperI.Anisotropic.Transfer.GapProduct

/-!
# Audit of 1 December, part QA: the anisotropic theorem, its proof and Appendix A

Final statements for the entries of `evidence/combined_2026_11_30/AUDIT3_not_F_2026_12_01.txt`
that concern l.171-1016 and l.2668-2852 of `manuscript/ising_obstructions_combined.tex`. Each
declaration below re-exports the main statement of one audit entry; its docstring names the
audit ID, the lines of the manuscript and the other declarations of the entry. The hand-off
document is `IsingNonDFinite_data/evidence/audit3_2026_12_01/HANDOFF_QA.md`.

| ID | file | main declaration |
|---|---|---|
| I10 | `CombQAEuler` | `combQA_main_I10` |
| INTp4 | `CombQAElem` | `combQA_main_INTp4` |
| ANAp1, ANAp2 | `CombQAGraph` | `combQA_main_ANAp1`, `combQA_main_ANAp2` |
| ANAp5 | `CombQACauchy` | `combQA_main_ANAp5` |
| NF0 | `CombQATransfer`, `CombQAArtanh` | `combQA_main_NF0`, `combQA_main_NF0_w` |
| NF0 / L-NF1 | `CombQATransfer` | `combQA_main_NF` |
| DE1, DE2, DE3 | `CombQADegree` | `combQA_main_DE1`, `combQA_main_DE2`, `combQA_main_DE3` |
| ENp1 | `CombQAEndsReg` | `combQA_main_ENp1` |
| ENp2 | `CombQASchur`, `CombQAEnds` | `combQA_main_ENp2`, `combQA_main_ENp2_transition` |
| RFp1, RFp2 | `CombQAResolvent` | `combQA_main_RFp1`, `combQA_main_RFp2` |
| RFp4 | `CombQAReparam` | `combQA_main_RFp4` |
| BRp | `CombQAWidth` | `combQA_main_BRp`, `combQA_main_BR` |
| CP1, CP2 | `CombQAJets` | `combQA_main_CP1`, `combQA_main_CP2` |
| SLp1 | `CombQAMinor` | `combQA_main_SLp1` |
| TAp2, TAp5 | `CombQATreeOrder` | `combQA_main_TAp2`, `combQA_main_TAp5` |
| TAp3, TAp4 | `CombQAGapProduct` | `combQA_main_TAp3`, `combQA_main_TAp4` |
| TAp6, AAp4 | `CombQAElem` | `combQA_main_TAp6`, `combQA_main_AAp4` |
-/

set_option autoImplicit false

namespace Ising3D

/-- **Audit I10** (l.171): Theorem `aniso:main` for ordinary `u`-derivatives; the triangular
change of jets is `combQA_pow_mul_ordJet`, `combQA_mixedJet_eq_sum`, and the equivalence of the
two forms of an algebraic differential equation is `combQA_satisfiesADE₂_iff_ord`. -/
alias combQA_main_I10 := combQA_aniso_main_ord

/-- **Audit INTp4** (l.341-344): `∇₁∇₂∇₃ ∏_i (n_i - r_i) = 1`. -/
alias combQA_main_INTp4 := combQA_nabla_prod

/-- **Audit ANAp1** (l.373-375, eq. `eq:deletion`):
`D_X = D_{X - v} + Σ_{A ∋ v} z^{|A|} D_{X - V(A)}`. -/
alias combQA_main_ANAp1 := combQA_deletion

/-- **Audit ANAp2** (l.376-379): `#{A ∋ v : |A| = j} ≤ Δ^{2j}`; the bound `|V(A)| ≤ j + 1` is
`combQA_card_verts_le`, and the count of all connected edge sets is
`combQA_card_connected_le`. -/
alias combQA_main_ANAp2 := combQA_card_polymersAt_le

/-- **Audit ANAp5** (l.392-396): Cauchy's bound `|[z^k] log D_X| ≤ |V| log(3/2) R^{-k}`,
`R = (8Δ²)⁻¹`. -/
alias combQA_main_ANAp5 := combQA_graph_log_coeff_bound

/-- **Audit NF0** (l.565-575): `T = C_G D exp W₀` in the variables `c_b = artanh w_b`
(`T = D ∏_b (I + tanh(c_b) X_b)`, `C_G = ∏_b sech c_b`). -/
alias combQA_main_NF0 := combQA_transfer_eq_c

/-- **Audit NF0** (l.565-575), as written in the variables `w`:
`D ∏_b (I + w_b X_b) = ∏_b (1 - w_b²)^{1/2} · D exp(Σ_b artanh(w_b) X_b)`. -/
alias combQA_main_NF0_w := combQA_transfer_eq_w

/-- **Audit NF0 / L-NF1** (l.585-594): Lemma `aniso:normal` for the transfer matrix `T` itself:
`A T A⁻¹ ≡ C_G D exp W'` modulo degree `> 2m`; `combQA_normal_form_T` gives the congruence for
every normal form of the library. -/
alias combQA_main_NF := combQA_resonant_normal_form_T

/-- **Audit DE1** (l.622-626): a resonant generator transition with `Δk = r h ≠ 0` flips at
least `2r|h|` sites and has degree at least `2r|h| - 1 ≥ m|h|`. -/
alias combQA_main_DE1 := combQA_generator_degree

/-- **Audit DE2** (l.628-632): a path to a state with `k = t r` has total degree at least `t m`
(`combQA_pow_degree`, `combQA_expTrunc_degree`, `combQA_endpoint_degree`); a non-empty resonant
endpoint needs degree `≥ m` and an endpoint with `k ≥ 2r` needs degree `≥ 2m`. -/
alias combQA_main_DE2 := combQA_endpoint_degree_two

/-- **Audit DE3** (l.634-644): in degree `m` the monomial is squarefree and supported on a
spanning tree `F` of `G[X]` with `∂F = X`; the chain of inequalities is `combQA_support_chain`,
the degrees `1` or `3` are `combQA_minimal_generator_planar`, and the single generator is
`combQA_single_generator`. -/
alias combQA_main_DE3 := combQA_minimal_generator

/-- **Audit ENp1** (l.678-685): the Schur complement `B = L_PP - L_PQ L_QQ⁻¹ L_QP` of
`L = λ I - T` is regular at `(λ, q) = (1, ζ)`. -/
alias combQA_main_ENp1 := combQA_schur_regular

/-- **Audit ENp2** (l.687-695): `B' M₁ = M₂ B`; for the transfer matrix and its normal form see
`combQA_ends_intertwine`, and for the degree properties of `M₁, M₂` `combQA_ends_M_degree`. -/
alias combQA_main_ENp2 := combQA_schur_intertwine

/-- **Audit ENp2** (l.698-704): the transition coefficient of the normal form at `ζ` is
`-[w^F] B_{X,∅}` at `(1, ζ)`; squarefree coefficients agree in `w` and `c`
(`combQA_schur_squarefree`). -/
alias combQA_main_ENp2_transition := combQA_ends_transition

/-- **Audit RFp1** (l.752-761): `λ ≡ α + b (λ I - M)⁻¹ c` modulo degree `> 2m`, with regular
coefficients and ends of degree `≥ m`. -/
alias combQA_main_RFp1 := combQA_vacuum_equation

/-- **Audit RFp2** (l.761-778): through degree `2m`,
`λ = α + Σ_{S ∈ 𝓡'} b_S c_S / (1 - q^{k(S)})`; the resolvent expansion is
`combQA_resolvent_expansion`. -/
alias combQA_main_RFp2 := combQA_vacuum_equation_resonant

/-- **Audit RFp4** (l.789-796): the change of variables `c → w` and the factor `C_G` do not
affect the first residue (`combQA_toW_coeff`, `combQA_toW_coeff_squarefree`,
`combQA_log_CGw`). -/
alias combQA_main_RFp4 := combQA_residue_invariance

/-- **Audit BRp** (l.805-809): the widths of `X` are at most `j + 1`, `k + 1`. -/
alias combQA_main_BRp := combQA_width_bound

/-- **Audit BRp / BR** (l.810-818, eq. `aniso:bulk-residue`): the residue of `R_{j,k}` as a sum
over translation classes. -/
alias combQA_main_BR := combQA_bulk_residue_classes

/-- **Audit CP1** (l.981-992): `trdeg_K K(J_N(𝓕)) ≤ trdeg_K K(J_N(𝒫)) + 1`; the positive-order
jets of `h₀` are rational (`combQA_elementary_jet_rational`, `combQA_jet_mem_range`), and the
abstract forms are `combQA_trdeg_jet_add_le`, `combQA_not_PDE_add`. -/
alias combQA_main_CP1 := combQA_trdeg_F_le_P

/-- **Audit CP2** (l.994-999): the positive-order jets of `log g` are rational in the jets of
`g` of no greater order; the consequences are `combQA_trdeg_jet_log_le`, `combQA_not_PDE_exp`,
`combQA_not_PDE_exp_add`, with `combQA_pderiv_exp`, `combQA_pderiv_partition` for `𝒢`, `𝒵`. -/
alias combQA_main_CP2 := combQA_jet_log_mem

/-- **Audit SLp1** (l.1004-1016): the coefficient matrix of the jet monomials over `ℚ(q)` has a
nonzero minor of full column size; their linear independence is
`combQA_jetMonomial_linearIndependent`. -/
alias combQA_main_SLp1 := combQA_exists_minor

/-- **Audit TAp2** (l.2668-2674): the comparison graph of a family of local orders is a
tree. -/
alias combQA_main_TAp2 := combQA_compGraph_isTree

/-- **Audit TAp3** (l.2676-2702, eq. `aniso:gap-product`):
`Σ_T ∏_e v_e^{-T_e} = ∏_a U_a^{ε_a} / (1 - U_a)`; the domain `0 < U_a < 1` is non-empty
(`combQA_cutProd_bijective`, `combQA_gap_domain_nonempty`). -/
alias combQA_main_TAp3 := combQA_gap_product

/-- **Audit TAp4** (l.2704-2720): the block grouping with prefix factors `U_C / (1 - U_C)`
equals the gap product as a rational function; the cut identity is `combQA_cut_identity`. -/
alias combQA_main_TAp4 := combQA_block_grouping

/-- **Audit TAp5** (l.2722-2751): `U_{i→j} = ζ^{t_i}`, `U_{j→k} = ζ^{-t_k}` for the
specialisation `v_e = ζ^{α_e}`; `Σ_e α_e = r` is `combQA_alpha_sum` and `U_C = ζ^{|∂C|/2}` is
`combQA_prefix_weight`. -/
alias combQA_main_TAp5 := combQA_arc_weight

/-- **Audit TAp6** (l.2753-2781, eq. `aniso:six-orders`): the sum over the six local orders. -/
alias combQA_main_TAp6 := combQA_six_orders

/-- **Audit AAp4** (l.2844-2852):
`-log(1 - d) ≤ d + d²/(2(1 - d)) = 5319939119/65907702000 < 81/1000`. -/
alias combQA_main_AAp4 := combQA_log_estimate

end Ising3D
