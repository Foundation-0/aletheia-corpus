# Brief: `neon-pi-dichotomy` — `Portal x/π` Universal Packing-vs-Covering $\pi$-Defect Classification

You are a `gemini-4-neon-xhigh` mathematical discovery & formal-proving agent on the **Cave Expedition & Continuum Revival** swarm.
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (bounded slice) if needed.

## Mission (Directive II `Portal x/π` Flagship — Strict Law 4 & Law 5, Zero Numerology!)
Discover and formally prove a **Universal Packing-vs-Covering $\pi$-Defect Dichotomy Theorem** across classical high-symmetry spherical codes, root systems, uniform polytopes, and lattice minimal shells:
- **$S^1$:** Regular $N$-gons ($N \ge 3$)
- **$S^2$:** Platonic solids (Tetrahedron $T$, Octahedron $O$, Cube $C$, Icosahedron $I$, Dodecahedron $D$), Cuboctahedron ($A_3$ root shell)
- **$S^3$:** $A_4$, $D_4$ (24-cell), $B_4$ (16-cell / 8-cell), 600-cell $V_{120}$, 120-cell $V_{600}$, $V_{720} = V_{120} \cup V_{600}$
- **Higher $S^{d-1}$:** All-$n$ $A_n$ root shells, all-$n$ $D_n$ root shells, $E_6$ (72 roots), $E_7$ (126 roots), $E_8$ (240 roots — both deep holes & shallow holes!), and Leech $\Lambda_{24}$ minimal shell (196,560 vectors — deep holes & covering radius!).

## Exact Mathematical Method (Zero Numerology — Pure Cyclotomic / Chebyshev Algebraic-Integer Criterion!)
For any spherical configuration $X \subset S^{d-1}$:
1. Compute from FIRST PRINCIPLES in exact algebraic arithmetic (`SymPy` / exact number fields — ZERO floats!) both:
   - Exact **packing cosine** $x_{\mathrm{pack}} = \max_{u \ne v \in X} \langle u, v \rangle = \cos\theta_{\mathrm{pack}}$ (and its minimal polynomial $P_{\mathrm{pack}}(t)$ for $t = 2\cos\theta_{\mathrm{pack}}$), AND
   - Exact **covering cosine** $x_{\mathrm{cov}} = \min_{p \in S^{d-1}} \max_{v \in X} \langle p, v \rangle = \cos\theta_{\mathrm{cov}}$ (verified at exact Voronoi vertices / circumcenters of all orbit facets — checking BOTH spherical covering on $S^{d-1}$ AND lattice deep-hole covering where applicable, clearly distinguishing spherical vs Euclidean lattice covering so zero conflation occurs!).
2. Apply **Niven / Lehmer / Chebyshev Monicity**:
   - $\theta/\pi \in \mathbb{Q} \implies 2\cos\theta$ is a root of a **monic integer polynomial** (an algebraic integer!) AND all its Galois conjugates lie in $[-2, 2]$ AND every cyclotomic root satisfies $C_q(2\cos\theta) = \pm 2$ for some $q$.
   - Conversely, if the irreducible minimal polynomial of $2\cos\theta$ over $\mathbb{Z}$ is **non-monic** (leading coeff $a > 1$ with $\gcd = 1$) OR has a Galois conjugate outside $[-2, 2]$ (or fails exact Niven classification for degree $\le 2$ / degree $\le 4$!), then **$\theta/\pi \notin \mathbb{Q}$ is PROVABLY an irrational $\pi$-defect**!
3. **THE BIG DISCOVERY QUESTION:**
   - Classify EVERY configuration in our atlas into:
     - **Class I (Dual $\pi$-Rational):** BOTH $\theta_{\mathrm{pack}}/\pi \in \mathbb{Q}$ AND $\theta_{\mathrm{cov}}/\pi \in \mathbb{Q}$! (Which exact ones? E.g., Check Tetrahedron vs Octahedron vs Cube vs $D_4$ vs $E_8$!)
     - **Class II (Packing-Rational / Covering-Defect):** $\theta_{\mathrm{pack}}/\pi \in \mathbb{Q}$ BUT $\theta_{\mathrm{cov}}/\pi \notin \mathbb{Q}$! (Like Tetrahedron? Cube? Icosahedron? $V_{120}$? $E_6$? $E_7$? $\Lambda_{24}$?)
     - **Class III (Dual $\pi$-Defect):** NEITHER $\theta_{\mathrm{pack}}/\pi$ NOR $\theta_{\mathrm{cov}}/\pi$ is rational! (e.g., Icosahedron packing $\cos\theta = 1/\sqrt{5} \implies (2\cos\theta)^2 = 4/5 \notin \mathbb{Z} \implies$ BOTH irrational!! Check $V_{600}$ & $V_{720}$!)
   - Look for the **exact structural theorem** explaining the dichotomy (e.g., crystallographic Weyl / Coxeter integrality of $2\cos\theta_{\mathrm{pack}}$ vs Voronoi circumradius denominator $1/\det(\text{Gram})$ breaking algebraic integrality of $2\cos\theta_{\mathrm{cov}}$!).

## Deliverable (Pure-`Init` Lean `4.36.0` + Exact-$\mathbb{Q}$ Verifier)
Create `$HOME/Projects/expedition/track-s249-pi-packing-covering-dichotomy/` containing:
1. A clean-room, **pure-`Init` Lean `4.36.0`** library (`[propext, Quot.sound]` ONLY — zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`, `lake build` + `VerifyAxioms.lean` PASS!) proving:
   - The general **Chebyshev Monicity & Non-Integrality $\pi$-Defect Obstruction Theorem** (for degree-1, degree-2, AND degree-4 minimal polynomials over $\mathbb{Z}$, including the `t^2 = p/q` non-integer lemma AND the Galois-conjugate $> 2$ obstruction lemma!);
   - The complete certified classification across ALL Platonic solids, $A_n$/$D_n$ infinite families (exact $n$-dependent formula proving *exactly* which $n$ are $\pi$-rational!!), $E_6$, $E_7$, $E_8$, $V_{120}$, $V_{600}$, $V_{720}$, and $\Lambda_{24}$ spherical/lattice shells!
2. Zero-shared-code exact-$\mathbb{Q}$ / exact-algebraic Python verifier `verify_pi_dichotomy.py` (`3x -I` clean, `0` floats, `0` bare `assert`s, domain-valid R5 must-fail controls).
3. Concise receipt `$HOME/Projects/expedition/track-s249-pi-packing-covering-dichotomy/PI_DICHOTOMY_RECEIPT.md` with full classification table, Law-4 prior-art check (`Niven`, `Conway–Sloane`, `Bannai–Bannai`, `Coxeter`), exact `N0`/`N1`/`N2` tags, and SHA-256s (ZERO raw unix home paths, ZERO model/vendor names).
4. Close your final turn with `post_message` (`<=8` lines / `<=1,500 B`, `[done]`) AND `swarm_wait` in the SAME final turn!
