# Reading the two challenges

[Paper II](PaperII.lean) · [Paper I](PaperI.lean) · [Look up a definition](DEFINITIONS.md) · [Find each proof](../THEOREMS.md)

Open either file in an editor. Part I defines the objects and Part II gives ten statements. Each numbered comment inside a theorem starts a new step in the same statement. The ten `sorry` placeholders in each file belong to the comparator specifications. Their proofs live in the separate [proof library](../Ising/README.md).

## Paper II

The draft writes $\mathrm{Pal}_n(y)$ in (4.35). The challenge calls this row $B_n(y)$ and defines it as [`Bpoly n`](PaperII.lean#L148). [`calB`](PaperII.lean#L154) is the generating series of these rows. The $q$ in the trace formula is $2n+1$. The $q$ in the Mayer factor is $e^{4K}=1/y$.

Start with [C13](PaperII.lean#L560), which expresses the pressure in terms of the coefficient rows. Follow the rows back to C8 and C9 to see their construction, or forward to C16 for the inverse problem.

| Question | Definitions | Conclusions |
| --- | --- | --- |
| How do spins give the integer row? | [Spin sum](PaperII.lean#L65) · [Finite polynomial](PaperII.lean#L109) · [Row](PaperII.lean#L148) · [Trace](PaperII.lean#L156) | [C8](PaperII.lean#L495) and [C9](PaperII.lean#L503) |
| What can one recover from pressure? | [Pressure](PaperII.lean#L81) · [Truncation](PaperII.lean#L271) · [Exact germ](PaperII.lean#L292) | [C13](PaperII.lean#L560) and [C16](PaperII.lean#L593) |
| Which claims are formal, and which require a transcendental parameter? | [Differential equations](PaperII.lean#L296) · [Rooted sums](PaperII.lean#L354) | [C69](PaperII.lean#L679) |
| How does the limit from positive fields determine the critical threshold? | [Magnetization](PaperII.lean#L85) · [Critical coupling](PaperII.lean#L413) · [Largest root](PaperII.lean#L421) | [C18](PaperII.lean#L704) and [C65](PaperII.lean#L720) |
| Where does the power law enter? | [Thermal path](PaperII.lean#L438) · [Second difference](PaperII.lean#L444) · [Three terms](PaperII.lean#L465) | [C67](PaperII.lean#L741), [C110](PaperII.lean#L760) and [C106](PaperII.lean#L780) |

In **C16**, equality near zero and equality throughout the disk have different hypotheses. Steps 5 and 6 use different coefficient rings. In **C106**, the first two conclusions are unconditional. The power law (8.10) governs step 3 and all of C110. Both exponent formulas take the row limit first.

## Paper I

| Question | Definitions | Conclusions |
| --- | --- | --- |
| How do the rational slices enter the specialization theorem? | [High-temperature pressure](PaperI.lean#L81) · [Regularity at a point](PaperI.lean#L142) | [2.1](PaperI.lean#L725), [2.2](PaperI.lean#L740) and [A.1](PaperI.lean#L755) |
| How does a formal expansion give a physical pressure? | [Finite sum](PaperI.lean#L447) · [Four ODE exclusions](PaperI.lean#L644) | [3.1 formal](PaperI.lean#L783), [3.1 analytic](PaperI.lean#L810) and [3.2](PaperI.lean#L850) |
| What changes when the coefficient field changes? | [Weighted dimension](PaperI.lean#L307) · [Laurent expansion](PaperI.lean#L690) | [4.1](PaperI.lean#L885), [4.4](PaperI.lean#L905), [4.5](PaperI.lean#L940) and [4.6](PaperI.lean#L952) |

The variables change between the high- and low-temperature sections. At high temperature `q` and `u` are squared hyperbolic tangents. At low temperature they stand for the paper’s $Q=e^{-4K_x}$ and $V=e^{-4K_\perp}$. Theorem 4.4 studies joint algebraic independence of specified pairs and triples. Theorem 4.6 treats the six germs individually over a larger field.

## Check a statement

These two Lean files are the source of the [generated comparator inputs](../Verification/README.md). The explanatory comments are part of the specifications. The [theorem index](../THEOREMS.md) links each declaration directly to the corresponding proof.

From the project root, run `python3 -I tools/check.py` to check generation, imports and theorem headers. After building `Verification.Proofs`, run `python3 -I tools/check.py --axioms` to query the proof terms. Keep the specification and proof modules in separate Lean environments because their declaration names coincide.

## Scope of the numerical results

The [numerical modules](../Ising/PaperII/Numerics/) contain separate finite computations. The [table verification](../Ising/PaperII/Numerics/Estimates/TableRows.lean#L26) establishes the identities with `Bpoly` through row 10. The estimates use the [embedded table](../Ising/PaperII/Results/Definitions/Model.lean#L1632) through row 32. Rows 11–32 are input data for those estimates. The ten selected Paper II statements do not rely on these data or the fitted values. The exponent formulas concern iterated limits under (8.10).
