# QWEN4-KST-1: Exact Algebraic & Pure-Init Lean Attack on Binary Vector-Space / Matroidal KST (`solved-conjectures#3204`)

## Target Problem (Frederickson-Yepremyan arXiv:2610.02177 Q8.4; Wayne Ge arXiv:2607.15226 Thm 1.7)
Reference already fetched on disk:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/nano_peer_scout/UPSTREAM_4_TARGETS_EXACT.md` (Target 1, lines 8-40).
Also inspect `1337isnot1337/solved-conjectures` issue `#3204` (`gh issue view 3204 -R 1337isnot1337/solved-conjectures --comments`) to get the EXACT definition of $\mathrm{Vec}_2[K_{3,t}]$ and $\mathrm{ex}_2(n, \mathrm{Vec}_2[K_{3,t}])$ (and verify whether $a_i, b_j$ are distinct vs $\mathbb{F}_2$-linearly independent, and check all prior art including Peng-Tesoro-Timmons arXiv:1311.2985!).

## Core Research Objectives (Laws 2, 3, 4, 5 — Zero Hype, Exact-Algebraic First)
1. **Verify & Nail the Exact Algebraic Proof for Binary $\mathrm{Vec}_2[K_{3,5}]$ (`A_m = {(x, y, x^3 + x y^2 + y^3) : x, y \in \mathbb{F}_{2^m}} \subseteq \mathbb{F}_2^{3m}`):**
   - Check carefully over $\mathbb{F}_{2^m}$ (`gcd(m,6)=1` or all odd $m$ — determine the EXACT arithmetic condition on $m$!) whether ANY two distinct non-zero shifts $(\alpha_1,\beta_1,\gamma_1), (\alpha_2,\beta_2,\gamma_2)$ can force $>4$ solutions to the derivative conic system
     $$D_{(\alpha_i,\beta_i)} f(x,y) = f(x+\alpha_i, y+\beta_i) + f(x,y) = \gamma_i \quad (i=1,2).$$
   - Compute the exact Sylvester resultant / Bézout degree / common-component condition in char 2 algebraically (using SymPy / exact $\mathbb{F}_2[x,y]$ arithmetic — ZERO floats!). Check ALL degenerate cases (e.g., $\alpha_1\beta_2 + \alpha_2\beta_1 = 0$, parallel shifts, $\alpha_i=0$, etc.)!
   - **Adversarial Falsification Check (Law 3):** Exhaustively test small fields $m = 2, 3, 4, 5, 6, 7$ in exact Python (`python3 -I -B`) to verify the EXACT maximum $t$ for which $\mathrm{Vec}_2[K_{3,t}]$ embeds linearly into $A_m$ (watch carefully for subtle degenerate linear copies or $\mathbb{F}_2$-independence conditions!).
2. **Push Strictly Beyond $K_{3,5}$ — Can We Break $\mathrm{Vec}_2[K_{3,4}]$ or $\mathrm{Vec}_2[K_{3,3}]$ over $\mathbb{F}_2$?!**
   - Test BOTH:
     (a) **Vieta / Cayley-Bacharach Linear-Dependence Syzygy on the 4 Conic Intersections:** When the two derivative conics $C_1(x,y)=0, C_2(x,y)=0$ intersect in 4 points $P_1, P_2, P_3, P_4 \in A_m$, check whether $P_1 + P_2 + P_3 + P_4$ satisfies a forced $\mathbb{F}_2$-linear relation (or whether the 4 points together with $a_1, a_2, a_3$ must be $\mathbb{F}_2$-linearly dependent in $\mathbb{F}_2^{3m}$)! If a Vieta relation ALWAYS kills $\mathbb{F}_2$-linear independence of $(a_1,a_2,a_3,b_1,b_2,b_3,b_4)$, you get an unconditional **`Vec_2[K_{3,4}]`-free** bound of density $\Omega(2^{2n/3})$!
     (b) **Alternative Bivariate Cubic / Quartic / Norm-Form / Projective Hypersurface Constructions** $A_m = \{(x, y, f(x,y))\}$ or $\{(x, y, g(x,y))\}$ over $\mathbb{F}_{2^m}$ (including norm-like / Gold / Kasami / Dobbertin / Hermitian / trace-norm forms in char 2) to test whether ANY algebraic surface over $\mathbb{F}_{2^m}$ beats $K_{3,5}$ down to **`Vec_2[K_{3,4}]`** or **`Vec_2[K_{3,3}]`** (and check small-$s$ generalization $s=4$: $\mathrm{Vec}_2[K_{4,t}]$ below $4!+1=25$!).
3. **Zero-Float 3x R4 Verification + Pure-`Init` Lean 4.37.1 Formalization:**
   - Write a standalone zero-float exact Python verifier `verify_matroidal_kst_f2.py` passing 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
   - Write a clean pure-`Init` Lean 4.37.1 module (`import Init` ONLY, zero Mathlib/Std, zero `sorry`/`admit`/`axiom`/`native_decide`, keep files `<= 500` lines!) formally certifying the core char-2 algebraic resultant / polynomial non-degeneracy / Vieta syzygy theorem (plus small-field finite witness checks), and verify with `flock -w 1800 "$HOME/.cache/aletheia-pools/lean.lock" bash -c "lake build && $HOME/.local/bin/leanchecker --fresh <RootModule>"`!
   - Remember K-06: DO NOT use GPU (`CUDA_VISIBLE_DEVICES=""`), check `heavy_model_loader.lock` is idle before Lean builds.

## Deliverable
Write a rigorous, honest, zero-hype technical report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2/QWEN4_KST_F2_REPORT.md`
Include exact definitions from `#3204`, exact algebraic proof (and any counterexamples/obstructions found!), exhaustive small-$m$ exact tables, 3x R4 SHA-256 parity receipt, Lean `lake build` + `leanchecker --fresh` receipt, and strict Law-4 novelty tags (`N0`/`N1`) vs Peng-Tesoro-Timmons (2013), Frederickson-Yepremyan (2026), and Ge (2026).
