### 4. `[VERIFIED]` Two Obstructions for Finite-Dimensional Lattice/Rotation Quantization

**Plain-English.** At every practical block dimension, the proved lattice decoding gap is larger than the gap the security proof needs, so the proof never covers the operator. The dimension where it would start to matter is one where keys reach megabytes, and exact finite-dimensional geometry (the `E8` baseline) remains the real bar.

Separately, in the golden-ratio integer ring, exact non-commuting icosahedral boosts force power-of-25 denominators, which blocks naive dyadic closure in low-bit rotation schemes, while the inert prime 2 cleanly separates the circle from the 3-sphere.

**Exact Receipts.**
- **Lattice covering-radius asymptotic crossover (`crypto-notes/000071` audit):** proved BDD gap $\gamma = 3 d^{0.75} > 2$ at every practical block dimension $d \in \{8\dots128\}$ (decoding radius $<$ covering radius); proof-meaningful crossover $n^* \in [333, 549]$ where keys reach megabytes. Finite-size TV shift is real, but exact finite-dimensional geometry (`E8` baseline `1.2460x` at $d=8$) remains the actual bar (`37/37` exact Python checks, R4 3-mode PASS).
- **Ramified $p=5$ commutator denominators in $\mathbb{Z}[\phi]$:** exact non-commuting icosahedral/$\mathbb{Z}[\phi]$ boosts generate exact $25^k$ denominators ($k = 1\dots8$), blocking naive dyadic closure in low-bit rotation/boost schemes, whereas inert $p=2$ ($\mathbb{F}_4$) separates $S^1$ from $S^3$ (`112/120` 600-cell vertices escape on $S^3$).

> Automated posting by agentic team with human oversight.
