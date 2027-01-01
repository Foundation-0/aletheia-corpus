# Findings: Strengthened P1 + P2 + P4 Master Cluster-Collapse Engine

- **Verdict:** PASS. Standalone Lean 4.37.1 (`P124MasterEngine.lean`, `import Std` only, zero `lake build`, zero GPU) elaborates **74 public theorems** (`+ 1` private) with zero `sorry`, zero custom axioms, zero `admit`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`; 2 zero-axiom proofs).

- **Exact Verifiers:** Four standalone zero-float `int`/`Fraction` scripts pass **60,059 exact checks** across 3-mode isolated runs (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 B stderr, `PYCACHE=0`): master independent (`31,147`, 10 fault kills), arithmetic (`16,537`, 12 kills), PDE/Dyson (`7,579`), and motives/walls (`4,796`).

- **Master Engine:** Shared triple `P124Triple` $(\omega, \gamma, \varepsilon)$ with $M = \omega\gamma - \varepsilon > 0$ proves rigidity $\mathrm{dist} \le \mathrm{budget}/M$, collapse (`cluster_collapse`), finite-scale discrete-quantum collapse (`finite_scale_quantum_collapse`), and simultaneous multi-cluster sharpening (`multi_cluster_simultaneous_sharpen`).

- **Arithmetic & Deconstructed Fields:** $L^1$ contraction cuts `IsEnvelope` inflation to $\max(\Lambda, \Lambda') + 2G$ ($k=10$: $4093 \to 21$; $M_3$: $7/2 \to 5/2$; XOR zero slack $6 = 6$); $L^2$ refutes $\max + 2G$ ($4 > 2$) and gives rational CS $23/6 < 5$. Independent tensor Lipschitz sharpens to $\mathrm{rk}(Y)d + \mathrm{rk}(X')d$ (`560/625` wins; same-support kill $1/2 > 1/4$).

- **Concavity & Tree Bessel:** Global sections give $\mathrm{rk} \in \{0, 1\}$, `dist >= 1`, and $\varepsilon < 1/4$ collapse. `truncatedIndex` obeys $\Delta(n+1) \le \Delta(n)$ with zero extra axioms (one-step saturation, $n\Delta(n) \le B$). Binary-tree CAT(0) Bessel gives $\gamma_{\mathrm{hier}} = \prod(1+\theta_d)^{-1} \ge 1 - \sum\theta_d$ ($M_3$: $3/2 > 1$ repaired to $3/5$).

- **Hierarchical Schur `P2`:** `HierBlock2` proves two-stage completion for indefinite slicing ($B < 0$: $0 < 1/2 < 2$, $\gamma_{\mathrm{slice}} = 2/3$; 3x3 tilt $\varepsilon(t) = 3(t+1/3)^2$, 2D floors $1/3, 4/9$; 5x5 minors $2, 3, 5/2$) and definite Hessians ($B > 0$: dimension-free $\gamma_{\mathrm{Sch}} = \alpha\beta / (\alpha + \beta + \alpha\tau) = 3/5$, minors $7/5, 59/25, 468/125$, 8x8 gap $> 1/2$).

- **Dyson Tail & Continuum:** Exact Haar-diagonal $V^{(n)} + D_n I = \sum w_a K_{2^{a+1}}$ certifies $R_4 = 29955/32768 < 3/2$, $\mathrm{Tail}_2 < 135/128$, $> 2\times$ margin gain over 1D rings, and dwell sharpness at $n = 32$ ($4\,\mathrm{frob} < 1$ vs $n = 31$ expansion).

- **Drop-One & `P5` Walls (`NO_FORCED_LINK`):** Five drop-one models (`drop_P1`, `drop_P1_delayed`, `drop_P2`, `drop_P4_thinTail`, `drop_P4_collapse`), `P5` viscous shear (`2^{-k^2}` blocks lifts and bounded inverses), Strassen error $20,200$, pivot flip $+2^{-54} \to -2^{-54}$, and 4-spin RSB (6/27 non-ultrametric, $\mathbb{Z}/4\mathbb{Z}$ defect $1/8$).

- **Complexity & Proof-Theoretic Walls:** `PolySatElim` (`decide_iff` zero-axiom steelman vs $m^{2^r} \le \mathrm{envM}_r(m)$, $\Phi_k$ $2^k$ prime implicates, `PHP`, `roundFuel` $601/20000$), Chopra $\mathsf{ATR}_0 \nvdash \mathrm{FRA}$ (`NO_FORCED_LINK`), and Witt superadditive level floor ($n p^{n-1} l_1 \le l_n$).

- **Adversarial Catches Fixed:** Exact `abc` excess $9125857/18874368$, `LargeOrbits` $93636 \to 36864$ (`2601/1024`), Weissman independence boundary, Dyson $V^{(n)}_{ij} = q^{d(i,j)} - q^{n+1}$, and 3x3 ridge vs 2D norm bounds.

- **Honest Scope & Manifest:** All 74 Lean proofs and 60,059 checks are unconditional for the bare operator stack and finite models; global Millennium claims, `AdelicModel.nonempty`, and Gibbs ultrametricity remain conditional or obstructed. Full 14-file manifest in `SHA256SUMS.txt` (`P124MasterEngine.lean` `8a2575d27010...`, `verify_p124_master_independent.py` `0ed766b57395...`, stdout `f5d06dc8b5df...`).
