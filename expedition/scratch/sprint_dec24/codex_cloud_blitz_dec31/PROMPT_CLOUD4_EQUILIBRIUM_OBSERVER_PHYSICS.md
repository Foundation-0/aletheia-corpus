# Frontier Mathematical-Physics Challenge (Exact Arithmetic ONLY): Discrete Equilibrium-to-Entropy Emergence & Observer-Channel Noise Inversion

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer/rational arithmetic (`int`, `fractions.Fraction`) — ZERO floating-point arithmetic anywhere.

## Physical & Mathematical Motivation
Two linked principles need an exact, falsifiable mathematical foundation:
1. **Entropy as a Finite-Resolution Artifact of Reversible Equilibrium:** At full microstate ("Laplace demon") resolution, a closed reversible dynamical system $(X, T)$ ($T: X \to X$ bijective / symplectic / measure-preserving) is 100% deterministic with zero micro-entropy production. Apparent stochasticity and positive entropy production arise solely from a **finite-resolution coarse-graining projection** $\pi: X \to Y$ ($|Y| \ll |X|$).
2. **Spacetime-Point Observer & Medium-Noise Inversion:** An observer located at a single point in spacetime receives only a projected, medium-distorted signal $y_t = O M^t s_0$ (or noisy/quantized observations through a linear/nonlinear transfer medium $M$) and must invert the medium interactions to recover the clean latent signal $s_0$.

## Your Frontier Mission (Prove Exact Algebraic Theorems + Sharp Thresholds!)
Work purely with **exact rational/integer linear algebra, finite reversible dynamical systems, and symbolic observability/deconvolution theory** (ZERO float approximations, ZERO hand-waving!):

1. **Exact Coarse-Graining Entropy-Production & Delay-Embedding Determinism Recovery Theorem:**
   - Consider a finite reversible dynamical system $(X, T)$ ($T \in S_N$, or a discrete symplectic cat/shear map $T \in \mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ on $(\mathbb{Z}/q\mathbb{Z})^2$) observed through a coarse-graining map $\pi: X \to Y$ ($|Y| = m < N$).
   - Define the exact rational 1-step coarse transition matrix $P_{ij} = \frac{|\{x \in \pi^{-1}(i) : \pi(Tx) = j\}|}{|\pi^{-1}(i)|} \in \mathbb{Q}$ (exact `Fraction`!) and the exact quadratic/collision entropy production defect $\Delta_{\text{coll}}(\pi) = 1 - \frac{1}{|X|} \sum_{i,j} |\pi^{-1}(i)| P_{ij}^2$ (and exact algebraic branching excess $B_k(\pi)$ over length-$k$ observation histories).
   - **PROVE:**
     (a) Exact necessary and sufficient algebraic condition for $\pi$ to be **zero-entropy (lumpably deterministic)** ($\Delta_{\text{coll}} = 0 \iff \pi$ is a factor map / $T$-invariant partition!).
     (b) Exact **Equilibrium Symmetry Identity**: under uniform invariant micro-measure on $(X, T)$, $P$ is ALWAYS doubly stochastic when fibers $|\pi^{-1}(i)|$ are equal (and satisfies exact detailed-balance / stationary equilibrium $\mu P = \mu$ for $\mu_i = |\pi^{-1}(i)|/|X|$ for ANY partition $\pi$!), proving how **macroscopic equilibrium + positive apparent entropy production coexist identically with zero microscopic entropy**!
     (c) **Exact Minimal Resolution / Takens-Finite Reconstruction Depth $k^*(\pi, T)$:** Prove exact upper and lower bounds on the finite history length $k^*$ required for the delay map $\Phi_k(x) = (\pi(x), \pi(Tx), \dots, \pi(T^{k-1}x))$ to become injective (restoring 100% Laplace-demon determinism!), AND prove the exact **Symmetry-Obstruction Theorem** characterizing when NO finite $k$ can EVER recover determinism (namely iff $\exists$ a non-trivial automorphism $\sigma \in \operatorname{Cent}(T)$ preserving every fiber of $\pi$!) — exhibit explicit minimal witnesses on $\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ tori and reversible shift maps!

2. **Exact Observer-Medium Deconvolution & Spectral Rank-Defect Theorem:**
   - Model a multi-stage propagation medium as an exact matrix/operator chain $M = M_L \cdots M_1$ over $\mathbb{Q}$ (or $\mathbb{Z}/p^k\mathbb{Z}$ / finite-ring quantized channel!) with single-point observer $O \in \mathbb{Q}^{r \times d}$ taking $k$ sequential measurements $Y_k = \mathcal{O}_k(O, M) s_0$ where $\mathcal{O}_k = [O; OM; \dots; OM^{k-1}]$.
   - Prove the exact **Cayley-Hamilton Observability Cutoff** + **Gauge-Kernel Decomposition**: decompose signal space $\mathbb{Q}^d = V_{\text{rec}} \oplus \ker(\mathcal{O}_d)$, derive the exact minimum-norm rational Moore-Penrose pseudoinverse deconvolution filter $R = (\mathcal{O}_k^\top W \mathcal{O}_k)^{-1} \mathcal{O}_k^\top W$ (100% exact `Fraction`!) cancelling medium distortion $M$ with zero error on $V_{\text{rec}}$, AND prove the exact **Noise-Amplification Condition-Number Law** (exact rational Frobenius/trace bound $\operatorname{Tr}((\mathcal{O}_k^\top \mathcal{O}_k)^{-1})$) showing when medium mixing *helps* (orthogonally spreads hidden modes into the observer aperture!) vs *hurts* (ill-conditioned decay near spectral degeneracy)!
   - Connect (1) and (2) by proving an **Exact Quantitative Trade-Off Identity** between coarse-graining resolution $m$, temporal observation window $k$, medium spectral gap, and exact reconstruction error!

## Strict Output Requirements
- Execute all computations, censuses, and witness checks in Python inside your cloud container (100% exact `int`/`Fraction` arithmetic, ZERO floats).
- Return in your final response:
  1. **Executive Verdict Table** of all proved theorems, exact witnesses, and falsified naive hypotheses (honest `N0/N1/N2` accounting).
  2. **Complete, rigorous self-contained proofs** and explicit exact rational/integer examples.
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud4_equilibrium_observer.py`) in a single fenced python code block runnable locally in `< 60s` with 100% exact arithmetic!
