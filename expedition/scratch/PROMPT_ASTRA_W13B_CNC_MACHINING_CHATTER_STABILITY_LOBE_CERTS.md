# Exact Certificate & AVX-512F Verification Engine: `aska-physical/cnc-machining-chatter-stability-lobe-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for practical precision CNC machining and manufacturing dynamics:
- GitHub repo: **`aska-physical/cnc-machining-chatter-stability-lobe-certs`** (create publicly under `aska-physical` with `gh repo create aska-physical/cnc-machining-chatter-stability-lobe-certs --public --description "Exact rational certificates and AVX-512F verification kernels for regenerative CNC machining chatter stability lobes, spindle sweet-spots, and delay-differential Nyquist bounds"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/cnc-machining-chatter-stability-lobe-certs`

## Core Practical Manufacturing Dynamics Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Single-DOF Oriented Transfer Function $G(i\omega)$ & Regenerative Chatter Stability Limit:**
   - Exact rational real and imaginary parts of structural receptance $G(i\omega) = \frac{1}{k [(1 - r^2) + i(2\zeta r)]}$ at rational frequency ratios $r = \omega / \omega_n \in \mathbb{Q}_{>0}$ and rational damping ratios $\zeta \in \mathbb{Q}_{(0,1)}$:
     $\operatorname{Re}[G(i\omega)] = \frac{1 - r^2}{k [(1 - r^2)^2 + (2\zeta r)^2]}$, $\operatorname{Im}[G(i\omega)] = \frac{-2\zeta r}{k [(1 - r^2)^2 + (2\zeta r)^2]}$.
   - Exact **Regenerative Stability Floor Theorem**: prove via exact cleared-denominator algebra that $\operatorname{Re}[G(i\omega)] < 0 \iff r > 1$ (chatter ONLY occurs strictly ABOVE the natural frequency $\omega_c > \omega_n$!), and compute the exact global minimum of $\operatorname{Re}[G]$ at $r_*^2 = 1 + 2\zeta$ yielding the exact unconditional stability floor $b_{\lim,\min} = \frac{2 k \zeta (1 + \zeta)}{K_s}$ below which regenerative chatter is IMPOSSIBLE at ANY spindle speed!
   - Exact **Sub-Resonant Positive-Real Impossibility Obstruction**: for $0 < r \le 1$, $\operatorname{Re}[G(i\omega)] \ge 0$, so the critical depth formula $-1/(2 K_s \operatorname{Re}[G])$ yields negative or infinite depth (certifying no regenerative Hopf bifurcation at $\omega_c \le \omega_n$!).
2. **Exact Phase-Shift Lobe Topology, Spindle Sweet-Spot Pockets & Zero-Damping Collapse Obstruction:**
   - Exact phase-lag algebraic tangent $\tan\psi = \operatorname{Im}[G]/\operatorname{Re}[G] = \frac{-2\zeta r}{1 - r^2}$, exact integer lobe index $k \in \{0, 1, 2, \dots\}$ spindle-speed pocket boundaries, proving how high-speed machining sweet spots ($b_{\lim} \gg b_{\lim,\min}$) open whenever tooth-passing period aligns in phase with chatter vibration!
   - Exact **Zero-Damping / Undamped Stability Collapse Obstruction** ($\zeta = 0 \implies b_{\lim,\min} = 0$, proving zero structural damping eliminates any unconditional safe cutting depth!) AND exact **Multi-Tooth Scaling Law** ($N_t$ flutes scale effective directional gain, shrinking $b_{\lim}$ inversely with active teeth in cut!).
3. **Exact `binary32` Resonance-Denominator Drift Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact `binary32` misclassification of stable vs unstable cutting depth near the lightly damped ($\zeta \le 1/100$) lobe boundary vs exact cleared-denominator rational inequality $2 K_s b (-\operatorname{Re}[G]) < 1$.
   - Implement exact scaled-integer receptance evaluation, unconditional floor check, and stability-lobe boundary certification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of spindle-speed / depth-of-cut / tool-damping grid points, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `aska-physical/cnc-machining-chatter-stability-lobe-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13B_CNC_MACHINING_CHATTER_STABILITY_LOBE_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
