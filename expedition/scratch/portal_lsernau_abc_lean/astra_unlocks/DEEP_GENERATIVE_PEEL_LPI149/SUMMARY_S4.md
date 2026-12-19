# SUMMARY S4 — Arithmetic Differentiation Without Calculus
**Core**: `lsernau/abc-lean` replaces $d/dt$ over $\mathbb{Z}$ with **spectral decomposition of entropy** across base-$p$ digits, indexed by $\mu>0$ with measure $d\mu/\mu$.
## 8 Operators Replacing Calculus
| # | Operator | File:Line | Replaces |
|---|----------|-----------|----------|
| 1 | `DigitProfile` $a_i(\mu)$ | `ModP/DigitProfile/Basic.lean:54` | Taylor coeff |
| 2 | `Interlaced A C` | `ModP/DigitProfile/Basic.lean:175` | Wronskian |
| 3 | `logInner` | `ModP/DigitProfile/Integral.lean:35` | $L^2$ product |
| 4 | `limitDigitFiltration` $\tau(a,V)$ | `Lift/DigitPoint/DigitFiltration.lean:239` | Jet eval |
| 5 | `digitPoint` $\zeta(a,V)$ | `Lift/DigitPoint/Basic.lean:69` | Arith lift |
| 6 | `HasFullNorm` | `Lift/DigitPoint/DigitFiltration.lean:328` | Wronsk $\neq 0$ |
| 7 | `exists_jetDuality` | `WittVanishing/JetDuality/Main.lean:115` | $\partial^k\delta_z$ |
| 8 | `exists_vanishingChain` | `WittVanishing/Main.lean:166` | Liouville |
## L1-L6 Why-Peel
- **L1**: Multiplicity = digit redundancy. Entropy = sq. norm (`ModP/Family/Entropy.lean:290`).
- **L2**: `Period`=Shimura+isogenies (horiz); `WittVanishing`=Witt+jet duality (vert).
- **L3**: Simpler than Buium/crystalline/IUT. Weaker: approximate, no Leibniz.
- **L4**: Minimal axiom = DVR + finite residue field. Fails: non-comm, wild ram, $p$-adic Lie.
- **L5-L6**: Bedrock = $\|\mathcal{I}(Z)\|^2=H(Z)$. Full norm = arithmetic Heisenberg.
## 5 Frontier Targets
| Target | Verdict | | Target | Verdict |
|--------|---------|---|--------|---------|
| Schanuel/Periods | BLOCKED | | Wild ramification | BLOCKED |
| Baker/Irr. meas. | PARTIAL | | Arith. dynamics | PARTIAL |
| Mordell/BSD | UNLOCKED | | | |
## Top 3 Theorems + Kill Gates
1. **Arith. Schanuel** — kill: interlacing $(1,\sqrt{2})$ vs $(e,e^{\sqrt{2}})$
2. **$\mu(\zeta(3))<12$** — kill: `logInner` sep. of $17\pm 12\sqrt{2}$
3. **Uniform preperiodic** — kill: `HasFullNorm` fail for $\zeta_7^{2^k}$
**New idea**: Spectral $\mu$ with $d\mu/\mu$ — continuous interpolation between discrete digits, no derivation/Frobenius lift needed.
