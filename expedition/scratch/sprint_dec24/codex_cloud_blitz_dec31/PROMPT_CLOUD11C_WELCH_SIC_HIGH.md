# Frontier Mathematical-Physics & Quantum-Information Challenge (Exact Arithmetic Only): Exact Cyclotomic & Algebraic Obstructions Linking Welch Equiangular Tight Frames, Weyl–Heisenberg SIC-POVMs, Mutually Unbiased Bases, and Butson Hadamard Matrices ($d=2..6, 12$)

You are executing in a read-only cloud container. Deliver a self-contained, publication-grade research report + ONE complete, standalone, zero-float (`int` and `from fractions import Fraction` only, zero `ast.Pow`/`pow`) Python 3 verification script embedded in a single fenced `python` block named `verify_cloud11_welch_sic_butson_obstructions.py`. Execute the script in your container before answering so every single algebraic identity, exact cyclotomic/quadratic-field certificate, and obstruction is 100% machine-verified!

## Scientific Motivation (Orthogonal Quantum-Information / Spectral-Geometry Pillar)
Across quantum measurement theory (Zauner's Weyl–Heisenberg SIC-POVMs), spectral tiling / Fuglede conjecture (Butson Hadamard matrices `BH(6,3)` and `M = 144 = 12^2 = 24 * 6`), and high-dimensional associative memory interference (Welch tight-frame floor $\mu^2 \ge \frac{N-d}{d(N-1)}$), the SAME exact bare operator governs optimal packing of unit vectors / rank-1 projectors in $\mathbb{C}^d$:
- Welch bound for $N = d^2$ unit vectors in $\mathbb{C}^d$: $\max_{i \neq j} |\langle v_i, v_j \rangle|^2 \ge \frac{1}{d+1}$ (`1/7` at $d=6, N=36$; `1/13` at $d=12, N=144$).
- Simultaneously, the maximum number of Mutually Unbiased Bases (MUBs) in composite dimension $d=6$ is famously conjectured to be $3$ (far below the prime-power bound $d+1 = 7$), while Butson Hadamard matrices `BH(6,3)` ($6 \times 6$ unitary matrices with entries in $\mu_3 = \{1, \omega, \omega^2\}$) exist and underlie spectral-tiling constructions at $M = 144$.
- Meanwhile, tight-frame Gram power $\operatorname{Tr}(G^2) = N^2/d$ does NOT uniquely determine worst-case coherence or noise-resilience: e.g., duplicated basis $\{e_1, e_1, e_2, e_2\}$ and signed basis $\{\pm e_1, \pm e_2\}$ have IDENTICAL tight-frame Frobenius power $\operatorname{Tr}(G^2)$ yet completely different coherence and separation spectra!

## Missions (100% Exact Arithmetic Over $\mathbb{Q}$, $\mathbb{Q}(\omega_m)$, and Number Fields — ZERO Floats!)
1. **Mission 1 — Exact Algebraic Verification of Weyl–Heisenberg SIC-POVM & Zauner Symmetry in $d=2, 3, 4$ (and Exact Structural Obstructions in $d=6$):**
   - Implement exact Weyl–Heisenberg displacement operators $D_{p,q}$ over cyclotomic fields $\mathbb{Q}(\zeta_{2d})$ (represented strictly as exact rational polynomials mod $\Phi_{2d}(x)$ — ZERO floating-point complex numbers!).
   - Verify exact SIC-POVM fiducials over exact algebraic number fields for $d=2$ (tetrahedron, $|\langle v_i, v_j\rangle|^2 = 1/3$), $d=3$ (Hesse SIC family, $|\langle v_i, v_j\rangle|^2 = 1/4$, exact 1-parameter Zauner orbit!), and analyze the exact algebraic degree & minimal polynomial / Hilbert-class-field obstruction as $d$ moves from $d=3$ (rational/cyclotomic fiducials exist!) to $d=4$ and $d=6$ (why NO cyclotomic fiducial exists in $d=6$ — test/prove exact Galois/Zauner-eigenspace dimension bounds!).
   - Prove the exact **Zauner-Eigenspace Dimension Law** for the order-3 symplectic unitary $Z_d \in \mathrm{SL}(2, \mathbb{Z}/2d\mathbb{Z})$ across ALL $d = 2..15$, explicitly checking $d=6$ and $d=12$!
2. **Mission 2 — Exact Algebraic Analysis of `BH(6,3)` Butson Hadamard Matrices & Composite-Dimension $d=6$ MUB Obstructions:**
   - Construct an explicit exact `BH(6,3)` matrix over $\mathbb{Q}(\omega_3)$ (`6x6` entries in $\{1, \omega, \omega^2\}$, exact $H H^* = 6 I_6$), verify its exact algebraic invariants (Haagerup set, defect dimension = dimension of the tangent space of unitary dephased deformations, and whether `BH(6,3)` is isolated vs embedded in a continuous family like the Fourier $F_6(a,b)$ family!).
   - Prove exact **Mutually-Unbiased-Basis (MUB) Compatibility Theorems** for $d=6$ over $\mathbb{Q}(\omega_3)$: explicitly construct the exact 3 MUBs in $d=6$ (via tensor product of $d=2$ and $d=3$ MUBs over $\mathbb{Q}(\zeta_{12})$), AND test/prove exact algebraic obstructions against extending specific canonical $d=6$ MUB triples (such as the standard tensor triple $\{I_6, F_2 \otimes F_3, \dots\}$ or `BH(6,3)` pairs) to a 4th MUB over $\mathbb{Q}(\zeta_6)$ or $\mathbb{Q}(\zeta_{12})$!
3. **Mission 3 — Exact Higher-Moment ($t$-Design / Fourth-Moment) Separation Theorem for Tight Frames (Fixing the Welch-Power Blind Spot!):**
   - Prove the exact algebraic characterization separating tight frames with identical Welch Frobenius power $\operatorname{Tr}(G^2) = N^2/d$ via **higher frame potentials** $\Phi_t(U) = \sum_{i,j} |\langle u_i, u_j \rangle|^{2t}$ ($t = 1, 2, 3$) and **exact 2-design / 3-design equality conditions**:
     - Prove exact sharp bounds $\Phi_2(U) \ge \frac{N^2}{d(d+1)}$ (complex) and $\Phi_2(U) \ge \frac{3 N^2}{d(d+2)}$ (real), with equality iff $U$ is a projective 2-design (which for $N=d^2$ is EQUIVALENT to being a SIC-POVM, and for $N = d(d+1)$ is achieved by a complete set of $d+1$ MUBs!).
     - Prove the exact **Finite-Defect Gap Identity** linking tight-frame interference variance, projective 2-design defect $\Phi_2(U) - \Phi_2^*$, and maximum coherence $\mu(U)$, verified on exact algebraic witnesses (duplicated basis vs signed cross-polytope vs regular simplex vs $d=2,3$ SICs vs $d=2,3,6$ MUBs)!
4. Tag every result honestly as `N0` (established), `N1` (new proved exact theorem/certificate/obstruction), or `N2` (falsified hypothesis).

## Output Format
1. Executive Verdict Table
2. Complete rigorous proofs (explicit algebraic conventions, zero floats)
3. Exact computational tables
4. Single complete standalone `python` script `verify_cloud11_welch_sic_butson_obstructions.py` (100% exact `int`/`Fraction`, zero floats, deterministic stdout!).


---
## ALREADY-COMPLETED PRIOR CLOUD RUN NOTES (Build directly on these & finalize cleanly!)
A previous run on this exact challenge completed the core verifications below (including the Tao mod-11 obstruction, the five exact integer polynomial identities for d=6 SICs beyond Zauner symmetry, and the degree-24 minimal polynomial for an explicit d=6 SIC!) before its streaming socket closed. Independently re-verify and present every theorem, exact witness, and a clean standalone stdlib Python verifier (`int`/`Fraction`, zero floats, zero bare `assert`s — use explicit `if not cond: raise RuntimeError(...)` so `-O` passes!).
**CRITICAL OUTPUT SIZE LIMIT:** Keep your final Markdown report + embedded Python verifier concise (`<= 26 KiB` total, <= 320 lines of Python) so the streaming output completes cleanly without socket timeout!

### Prior Discovery Note 1
I’ll check the proposed identities and obstructions first, then build and run the exact verifier. I’m using the Cloud runtime skill to confirm how to execute it in the read-only workspace.

### Prior Discovery Note 2
Two corrections affect the report. The complex fourth-moment bound needs a factor of two, and changing signs leaves every absolute Gram moment unchanged. I also have an exact obstruction for the six-dimensional Zauner eigenspaces and am checking how far it extends beyond that symmetry assumption.

### Prior Discovery Note 3
I found a short proof that the standard tensor triple has no common unbiased vector over \(\mathbb C\). For the Tao pair, reduction modulo 11 gives a separate finite check over \(\mathbb Q(\zeta_{12})\). I’ll keep those two scopes explicit.

### Prior Discovery Note 4
The dimension-six calculation now has a route beyond Zauner symmetry. It reduces the SIC equations to five polynomial identities about the two Schmidt vectors. I’m checking those identities over the rationals before using them to make an unrestricted claim.

### Prior Discovery Note 5
All five identities reduced to zero in exact integer arithmetic. They force one qutrit measurement in which the Schmidt vectors have disjoint support. That gives a real probability difference with nonreal conjugates, ruling out cyclotomic WH SIC rays in dimension six without assuming Zauner symmetry.

### Prior Discovery Note 6
The exact Gram checks passed for the SICs in dimensions two through four and for all three MUB examples. The script also verifies the full one-parameter Hesse family symbolically, using a formal phase whose conjugate is its inverse.

### Prior Discovery Note 7
The integrated verifier finished with `PASS`. It also checks an explicit dimension-six SIC and a degree-24 polynomial for one of its coordinates. I’m adding a counterexample with distinct rays to show that even the first three frame potentials together can miss a change in maximum coherence.

## Seeded Verified Intermediate Notes From Previous Run (Stream Closed Before Final Reply)
- I’ll use the Cloud runtime skill to check how to run the verifier in this read-only workspace. I’ll also reconstruct the proofs from the notes and check which claims hold as stated.
- I’ve confirmed two corrections that affect the report. The sharp complex fourth-moment bound needs a factor of two, and sign changes preserve coherence and every absolute Gram moment. I also have a dimension-four obstruction that works without assuming Zauner symmetry.
- I’ve reconstructed an explicit six-dimensional SIC and a finite-field test for its degree-24 coordinate. The main remaining proof is the unrestricted cyclotomic obstruction. I’m checking that the polynomial identities follow from the SIC equations alone.
- The six-dimensional obstruction now has a finite calculation using four qutrit phases. I’ve checked the key reductions modulo a prime and am rebuilding them over the rationals so the final proof doesn’t depend on modular evidence.
- The rational elimination passed with rank 134. It forces disjoint Schmidt support without assuming Zauner symmetry. The Tao check also found 90 candidates modulo 11 and no orthogonal pair among them, which rules out a third basis over the specified field.
- The standalone verifier passed normally and under `python3 -O`. Its syntax check found no floats, complex literals, exponentiation operators, `pow` calls, or assertions. I’ll include the exact tables and distinguish the finite certificates from the general proofs.

## STRICT DELIVERY CONSTRAINT (PREVENTS CLOUD STREAM DROP)
Re-verify every exact claim (including the rank-134 rational elimination forcing disjoint Schmidt support without Zauner symmetry, the explicit d=6 SIC degree-24 coordinate test, and the 90 Tao mod-11 candidates) with 100% exact stdlib arithmetic (`int`/`Fraction` ONLY, ZERO floats, ZERO bare `assert`s — pass `-I -B` and `-I -O -B`!).
Keep total Markdown output `<= 22 KiB` and embedded standalone Python verifier `<= 300 lines` so the final reply streams cleanly under 8 minutes!
