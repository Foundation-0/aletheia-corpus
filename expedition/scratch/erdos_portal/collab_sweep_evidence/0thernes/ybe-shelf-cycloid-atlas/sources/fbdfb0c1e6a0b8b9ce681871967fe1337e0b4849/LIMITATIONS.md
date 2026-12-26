# Limitations & Real-vs-Metaphor Boundaries (`LIMITATIONS.md`)

## Mathematical & Verification Boundaries
1. **Certified-Bounded Open Frontier (`276 / 37,632 = 0.73%`):**
   - `39` pairs in Shelves ($\mathcal{S}$), `235` in Cycloids ($\mathcal{C}$, including `110` from `E078` and `109` from `E109`), and `2` in Medial ($\mathcal{M}$: `E047 → E104`, `E078 → E011`) remain genuinely unresolved beyond E-graph Pass 2 and CaDiCaL SAT exhaustion (`n ≤ 7`). They are explicitly recorded as open and never interpolated or fabricated.
2. **Tao ETP Problem 8.1 Scope (`0 / 2,000` grand problems retired):**
   - Our zero-axiom proof closes `Equation677 → Equation255` unconditionally inside *all Left Self-Distributive shelves* (`IsShelf G`), whereas the general finite magma conjecture (`Finite.Equation677_implies_Equation255` without `IsShelf`) remains open.
3. **CaDiCaL SAT UNSAT Exhaustion vs. Lean Proof:**
   - Gateva-Ivanova's minimal threshold `n = 8` is **kernel-verified in Lean 4** (zero axioms), while the non-existence of square-free irretractable cycle sets for `n = 2..7` is **SAT-certified** by CaDiCaL (`14.95 s` total), except `n = 2` which is also algebraically proved in Lean 4 (`cycleSet_fin2_retractable`). Converting `n = 3..7` UNSAT DRAT certificates into Lean kernel proofs is left for future work.
4. **Toolchain Binary Conflict (`lean4lean.exe`):**
   - The prebuilt `lean4lean.exe` bundled in the local `leanprover/lean4:v4.35.0` Windows toolchain reports an incompatible `.olean` binary header even when reading the toolchain's own `Std.olean`. Accordingly, `lean4lean` is NOT counted among passing kernels; verification rests on six other independent passing kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`).
5. **Numerical Approximation Scope:**
   - Moonlab statevector entanglement entropies, QGTL Fubini–Study tensors, and Eshkol dual-number derivatives are IEEE-754 float64 numerical computations (`numerical_approximation`), NOT formal Lean 4 real-analysis proofs. The underlying cocycle spaces $Z^2_{\mathrm{YB}}$ and $3$-strand phase-braid invariance are exact.
6. **Peer Review Status:**
   - This work is an independent preprint and has **not been peer reviewed**.

## Real vs. Metaphor
- "Phase transitions" / "phase flips" in the Three-Universe Atlas refers strictly to the discrete combinatorial count (`1,871` ordered pairs) of equational implications `P ⇒ Q` whose Boolean truth value changes when conditioned on different base axioms (`Law024`, `Law026`, `Law028`), not thermodynamic critical exponents.
- "Quantum-geometric cohomology" refers concretely to the exact linear space $H^2_{\mathrm{YB}}(X, r)$ parameterizing diagonal unitary phase-braid deformations $R_{xy}(\theta) = e^{i \theta \cdot \varphi(x,y)} P_r$ and the induced Provost–Vallee Fubini–Study metric $g_{\mu\nu}$ on the resulting finite-dimensional $4$-qubit state manifold.
