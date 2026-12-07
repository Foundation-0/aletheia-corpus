# Brief: `neon-strike-1` — Wave-33 `STRIKE-1`: $V_{120}$ Rational-vs-Irrational $\pi$-Defect, 4-Design Zener Isotropy & $V_{720}$ Covering

You are a `gemini-4-neon-xhigh` formal-math proving agent on the **Cave Expedition & Continuum Revival** swarm.
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (bounded slice) if needed for exact hygiene rules.

## Mission
Build a 100% clean-room, **pure-`Init` Lean `4.36.0`** formalization (`[propext, Quot.sound]` ONLY — zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`) plus a zero-shared-code exact-$\mathbb{Q}$ / exact-$\mathbb{Q}(\sqrt{5})$ Python oracle & R5 must-fail suite in:
`$HOME/Projects/expedition/track-s244-lattice-isotropy-v120-pi-defect/`

## Reference Anchors (Read Targeted Slices Only; Keep Context <350K)
- `$HOME/Projects/expedition/scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md` (`§2` Directive II `Portal x/π` L94–114, `STRIKE-1` L143–186, `§6` Prior-Art L402–415)
- `$HOME/.cache/f0-continuum-mirror/incentre-lattices/` (existing Lean `4.36.0` setup & theorems!)
- `$HOME/.cache/f0-continuum-mirror/math0/` (existing exact lattice/packing/covering conventions)
- `$HOME/.cache/0thernes-mirror/octonionica/` (READ-ONLY mathematical prior-art reference for $2E_8 / G_{24} / \Lambda_{24}$ — ZERO copying!)

## Core Mathematical Theorems to Prove (Verify Every Identity From First Principles First!)
1. **Part A (`Portal x/π` Directive II Flagship): $V_{120}$ Rational Packing vs. Irrational Covering $\pi$-Defect:**
   - Construct exact coordinates of the 120 vertices of the 600-cell $V_{120} \subset S^3$ over $\mathbb{Z}[\phi]$ (exact quadratic ring $\mathbb{Z} \oplus \mathbb{Z}\phi$ with $\phi^2 = \phi + 1$, cleared denominators!).
   - **Packing angle ($\theta_{\mathrm{pack}}/\pi = 1/10 \in \mathbb{Q}$):** Prove exact nearest-neighbor inner product $\cos\theta_{\mathrm{pack}} = \phi/2$, and verify algebraically via the 5th Chebyshev polynomial $T_5(x) = 16x^5 - 20x^3 + 5x$ (or $T_{10}(x) = -1$) that $T_5(\phi/2) = 0$ (exact $\theta_{\mathrm{pack}}/\pi = 1/10$!).
   - **Covering angle ($\theta_{\mathrm{cov}}/\pi \notin \mathbb{Q}$):** Derive from exact $V_{120}$ tetrahedron facets the exact covering cosine $y = \cos\theta_{\mathrm{cov}}$ (VERIFY the exact minimal polynomial of $y$ AND of $2y$ from exact $V_{120}$ coordinates — do NOT trust `4y^2+2y-11=0` blindly; compute $\max_{v\in V_{120}} \langle c, v\rangle$ for the circumcenter $c$ of a regular tetrahedron facet and verify $\cos^2\theta_{\mathrm{cov}} = \frac{1}{4}(2+\phi)$ or exact formula!).
   - Prove in pure-`Init` Lean `4.36.0` via **exact Chebyshev monicity / algebraic-integer obstruction** (for any rational $r = p/q \in \mathbb{Q}$, $2\cos(r\pi)$ is a root of a monic integer polynomial — specifically the monic Chebyshev polynomial $C_q(t) = 2 T_q(t/2) \in \mathbb{Z}[t]$ satisfies $C_q(2\cos(p\pi/q)) = 2(-1)^p$! Therefore ANY root of an irreducible quadratic $a t^2 + b t + c = 0$ (with $\gcd(a,b,c)=1$ and $a > 1$) CANNOT satisfy ANY monic integer polynomial $P(t) \in \mathbb{Z}[t]$ — prove that exact Gauss-lemma/non-integrality lemma directly in pure-`Init` Lean `4.36.0`!). That gives a 100% elementary, axiom-clean (`[propext, Quot.sound]`), zero-Mathlib proof of the $\pi$-defect $\theta_{\mathrm{cov}}/\pi \notin \mathbb{Q}$!
2. **Part B (All-$n$ 4-Design Elastic Zener Isotropy $A = 1$):**
   - Prove the general pure-`Init` algebraic theorem: for any finite symmetric point configuration $S \subset \mathbb{Q}^n$ (or $\mathbb{Q}(\sqrt{5})^n$) satisfying exact 4-design moment identities ($\sum_{v \in S} v_i^4 = 3 C$ and $\sum_{v \in S} v_i^2 v_j^2 = C$ for $i \ne j$, odd moments $0$), the fourth-rank elasticity tensor $C_{ijkl}$ is strictly isotropic with Zener ratio $A = 2 C_{44} / (C_{11} - C_{12}) = 1$!
   - Instantiate cleanly in pure-`Init` Lean `4.36.0` for:
     - **All-$n$ $D_n$ root systems** ($n \ge 4$, proving exact $A(D_n)$ formula — CHECK whether $D_n$ is isotropic or NOT for general $n$!! WAIT: for $D_n$, roots are $\pm e_i \pm e_j$: $\sum v_i^4 = 4(n-1)$, $\sum v_i^2 v_j^2 = 4$, so $\sum v_i^4 = 3 \sum v_i^2 v_j^2 \iff 4(n-1) = 12 \iff n = 4$!! WHOA! Check $D_4$ ($A=1$!) vs $D_n$ ($n\neq 4 \implies A \neq 1$, exact closed-form $A(D_n) = 2/(n-2)$!!), $E_8$ (240 roots, $A=1$!), and **$\Lambda_{24}$ Leech minimal shell (196,560 vectors)** via exact analytical Golay $G_{24}$ weight-enumerator orbit proof ($A(\Lambda_{24}) = 1$ without enumerating 196,560 vectors in Lean)! ALWAYS verify from first principles under Law 2 & Law 3!).
3. **Part C (Exact $V_{720}$ 2-Orbit $H_4$ Covering & Law-4 Novelty Accounting):**
   - Verify exact $V_{720} = V_{120} \cup V_{600}$ (600-cell + 120-cell vertices on $S^3$) covering radius & $\pi$-rationality/defect in exact $\mathbb{Q}(\sqrt{5})$ arithmetic (`verify_strike1.py`, `3x -I` clean, R5 must-fail controls) and prove the exact 2-orbit inner-product certificate in Lean `4.36.0`!
   - Explicitly document Law-4 prior art (`Venkov`, `Conway–Sloane`, `Bannai–Bannai`, `Niven`, `0thernes/octonionica`) and honest `N0`/`N1`/`N2` tags.

## Live Compilation & Hygiene (No External Audits / No PR Push)
- Run `lake build` and live `lean` on `VerifyAxioms.lean` (`#print axioms` on EVERY exported theorem $\to$ ONLY `[propext, Quot.sound]`, `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`).
- Pass `3x -I` parity on `verify_strike1.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, domain-valid R5 must-fail controls).
- Write `$HOME/Projects/expedition/track-s244-lattice-isotropy-v120-pi-defect/STRIKE1_RECEIPT.md` (ZERO raw unix home paths, ZERO model/vendor names).
- End your final turn by calling `post_message` (`<=8` lines / `<=1,500 B`, `[done]`) AND `swarm_wait` in the SAME final turn!
