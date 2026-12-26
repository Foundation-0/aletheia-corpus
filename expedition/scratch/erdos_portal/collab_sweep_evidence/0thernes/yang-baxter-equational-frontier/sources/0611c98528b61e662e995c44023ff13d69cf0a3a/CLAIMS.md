<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# CLAIMS.md — Numbered Claims Ledger & Falsification Criteria

Every claim in `paper/main.tex` and this repository is cataloged below under four strictly disjoint epistemic tiers: `kernel-checked`, `certificate-checked`, `numerical_approximation`, and `open`. No unproved claim is labeled as proved; `0 / 1,900` open problems from external grand mega-atlases are claimed retired.

## Numbered Claims Ledger (C1–C13)

| ID | Tier | Claim | Lean / Artifact Anchor | Verification Command |
|---|---|---|---|---|
| **C1** | `kernel-checked` | For every finite SYBA of order $d$, dual-unitarity of $P_r$ $\iff$ `DualUnitary` and 2-unitarity of $P_r$ ($\mathrm{AME}(4,d)$ perfect tensor) $\iff$ `TwoUnitary`. | `lean/YBLattice/UnitarityEntangling.lean` (T01–T02), `Challenge.lean` | `cd lean && lake build --wfail` |
| **C2** | `kernel-checked` | Quartic partial-transpose trace $I_{\mathrm{EP}}(A) = \mathrm{Tr}((P_r^{\Gamma\dagger} P_r^\Gamma)^2) \ge d^2$ with equality iff `MaxEntangleRect` ($\iff$ `RightCancelL ∧ LeftCancelR`), and $I_{\mathrm{EP}} = d^4$ for Lyubashenko solutions. | `lean/YBLattice/UnitarityEntangling.lean` (T03a–b) | `python scripts/verify_lean_six_kernels.py` |
| **C3** | `kernel-checked` | Over any type (finite or infinite), `LeftIdemLeftLatin` collapses to `LatinQuandle` and `SqFreeTwoUnitary` forces $|X| \le 1$ (0 axioms). | `lean/YBLattice/UnitarityEntangling.lean` (T04–T05) | `cd lean && lake env lean VerifyAxioms.lean` |
| **C4** | `kernel-checked` | Universal irretractability of 2-unitary SYBAs, `SelfDualOps` associativity, `SteinerL` cubic braid, `LD_Cancel ↔ CrossActInvL`, and mirror duality (0 axioms). | `lean/YBLattice/UnitarityEntangling.lean` (T06–T10), `Covers.lean` | `cd lean && lake env lean VerifyAxioms.lean` |
| **C5** | `kernel-checked` | No scalar $2\times 2$ linear 2-unitary SYBA exists over any nontrivial commutative ring $R$ (0 axioms). | `lean/YBLattice/UnimodularSL4.lean` (T11) | `cd lean && lake env lean VerifyAxioms.lean` |
| **C6** | `kernel-checked` | **Characteristic-2 Rigidity:** Over any commutative ring $R$, every involutive block-linear 2-unitary SYBA in $\mathrm{GL}_4(R)$ forces $1+1=0$ in $R$ (axiom: `propext`). | `lean/YBLattice/UnimodularSL4.lean` (T12) | `python scripts/verify_lean_six_kernels.py` |
| **C7** | `kernel-checked` | $M_{\mathrm{ord6}}, M_{\mathrm{fib}} \in \mathrm{SL}_4(\mathbb{Z})$ define 2-unitary SYBAs over every `CRing R`, and $M_{\mathrm{ord6}}^{2k} = I_4 + 2kJ$ with $J^2=0$. | `lean/YBLattice/UnimodularSL4.lean` (T13–T14, T17) | `python tests/test_all.py` |
| **C8** | `kernel-checked` | For every $m \ge 2$, $M_{\mathrm{ord6}} \bmod m$ yields an $\mathrm{AME}(4, m^2)$ gate of exact braid order $\mathrm{lcm}(2, m)$, involutive iff $m = 2$; over $\mathbb{Z}$ it has infinite braid order; direct products preserve `TwoUnitary`. | `lean/YBLattice/UnimodularSL4.lean` (T15–T16, T18) | `python examples/verify_mord6_example.py` |
| **C9** | `kernel-checked` | Rank-2 birack 2-cocycle torus $\Phi(\theta_1,\theta_2) = \theta_1\phi_5 + \theta_2\phi_2$ on $M_{\mathrm{ord6}} \bmod 2$ over every `CRing R`, non-trivial iff $(\theta_1,\theta_2)\ne(0,0)$, with flat QGT $g_{11}=g_{22}=\frac{3}{16}, g_{12}=-\frac{1}{16}, \det g = \frac{1}{32}, \Omega_{12}=0$. | `lean/YBLattice/CocycleQGT.lean` (T19–T20) | `python scripts/verify_lean_six_kernels.py` |
| **C10** | `kernel-checked` | Vendramin order-8 square-free irretractable witness ($I_{\mathrm{EP}} = 400$), Laver tables $A_0\text{--}A_4$, order-9 sextic/quartic 2-unitary gates ($I_{\mathrm{EP}} = 81$), and 20,258 individually named theorems across the $144\times 144$ SYBA atlas (1,845 universal implications + 18,413 finite separations, 0 overlap). | `lean/YBLattice/VendraminLaver.lean`, `Shards/Shard00..35.lean`, `AtlasSummary.lean` | `python scripts/verify_lean_six_kernels.py` |
| **C11** | `certificate-checked` | Exhaustive CaDiCaL 2.1.2 UNSAT for 2-unitary SYBAs at $d \in \{2,3,5,6\}$; exact C++20 $\mathrm{GL}_4(\mathbb{F}_q)$ census $N(q)=q(q-1)^4(q+1)$ for $q\in\{2,3,5,7\}$; C11/ASM/Zig Laver periods $A_0\text{--}A_{11}$; pre-registered 30-seed paired benchmark ($0/30$ vs $30/30$, $139$ hits, Cliff's $\delta = +1.000$, Holm $p = 1.86\times 10^{-9}$). | `native/`, `zig_oracle/`, `results/benchmark_stats.json` | `python tests/test_all.py` |
| **C12** | `numerical_approximation` | Eshkol v1.3.6 live dual-number AD confirms QGT metric and fidelity gradient to $2.78\times 10^{-17}$; Moonlab v1.2.1 WASM 14-CNOT 6-qubit circuit confirms QYBE error $0.000\times 10^0$ and maximal entanglement $S_L=3/4, S_{\mathrm{vN}}=2.000$ bits vs SWAP control. | `eshkol/yb_cocycle_qgt_ad.esk`, `results/moonlab_yb_receipt.json` | `node scripts/replay_moonlab_yb.mjs` |
| **C13** | `open` | 334 open atlas pairs (34 primitive gaps) and general algebraic proof of $N(q)=q(q-1)^4(q+1)$ for arbitrary prime powers $q$. | `data/atlas_manifest.json` | `python examples/query_atlas_example.py` |

## What Would Prove Us Wrong (Explicit Falsification Criteria — B42)

Every claim above is directly falsifiable. Any of the following concrete findings would refute the corresponding claim and require an immediate erratum in `ERRATA.md`:

1. **Refuting C1–C10 (`kernel-checked`):**
   - Finding any non-standard axiom (`sorryAx`, `native_decide`, custom `axiom`, `unsafe`, or `implemented_by`) in `VerifyAxioms.lean` or `results/axioms_report.txt`.
   - Finding any signature mismatch between `lean/Challenge.lean` and `lean/Solution.lean` or a soundness failure in any of the six independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`).
   - Demonstrating a statement-fidelity bug where a Lean definition in `Basic.lean` or `Laws.lean` fails to capture the stated mathematical definition in `paper/main.tex` (see `lean/STATEMENT_FIDELITY.md`).
2. **Refuting C6 / C8 (Characteristic-2 Rigidity & All-Square Order Law):**
   - Exhibiting four invertible $2\times 2$ matrices $A,B,C,E \in \mathrm{GL}_2(F)$ over a field $F$ of characteristic $\neq 2$ forming an involutive SYBA (would directly falsify C6).
   - Exhibiting an integer $m \ge 2$ where $M_{\mathrm{ord6}} \bmod m$ fails QYBE, fails bi-Latin unitarity, or has braid order $\neq \mathrm{lcm}(2, m)$ (would directly falsify C8).
3. **Refuting C11 (`certificate-checked`):**
   - Exhibiting any 2-unitary SYBA of order $d \in \{2,3,5,6\}$ (would falsify our CaDiCaL UNSAT certificates).
   - Exhibiting a discrepancy in the $\mathrm{GL}_4(\mathbb{F}_q)$ census at $q \in \{2,3,5,7\}$ or finding a deterministic seed where the pre-registered `yb-forge` benchmark diverges from `results/benchmark_seeds.csv`.
4. **Refuting C12 (`numerical_approximation`):**
   - Re-running `scripts/replay_moonlab_yb.mjs` or `eshkol/yb_cocycle_qgt_ad.esk` and observing a 6-qubit QYBE error $> 10^{-12}$ or QGT residual $> 10^{-12}$.
