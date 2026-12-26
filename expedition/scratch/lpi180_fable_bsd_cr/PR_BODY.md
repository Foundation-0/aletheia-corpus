## What can prime sums see of the Birch–Swinnerton-Dyer leading coefficient?

Adds `studies/strong-bsd-covolume-bridge/`.

**This does not prove the leading-coefficient formula for any curve of rank at least two.** It settles a narrower question: whether a proof of the rank statement that reads the order of vanishing from a triangular prime sum can be extended to the leading coefficient $c_r$ by keeping the unnormalised Gram determinant of the points.

### Results

- **Theorem A.** The triangular prime sum has the exact expansion $\frac r2T^2+\alpha_1T+\ell_1+\sum_\rho e^{(\rho-1)T}/(\rho-1)^2+\sum_m e^{-mT}/m^2$ with $\alpha_1=\log(2\pi/\sqrt N)+\gamma$ and $\ell_1=\sum\gamma^{-2}-\pi^2/6$. The leading coefficient occurs at no order.
- **Theorem B.** $\operatorname{Reg}\cdot|\text{Ш}|$ is not constant on isogeny classes, so it is not a function of the $L$-function. A 2-isogeny in odd rank always changes it. A rank-two pair of conductor 2454 has ratio exactly 4.
- **Theorem C.** Under the Riemann hypothesis for $L(E,s)$, the same prime data with weight divided by $\log n$ encloses $\log c_r$ within $Z_2/T^2+2e^{-T}/T^2$.
- **Theorem D.** Given rank equals order, the Riemann hypothesis and finiteness of $\text{Ш}$, the formula is equivalent to the rationality of $c_r/(\Omega\operatorname{Reg})$ together with its valuations, and it suffices to treat one curve per isogeny class.
- **Theorem E.** Invariance of the full quotient under isogeny, derived in Lean from Cassels' Selmer-ratio formula, Cassels–Tate duality, the local formula and the index relations.

### Verification

- Lean 4.36.0, `Init` only: 54 theorems in 3 modules. `lake build --wfail` passes. `leanchecker -v` and `leanchecker --fresh` return 0 on each module. Axioms: 36 `[propext, Classical.choice, Quot.sound]`, 8 `[propext, Quot.sound]`, 10 none. No `sorry`, `admit`, `native_decide` or added axiom.
- `verify_strong_bsd_cr.py`: 162 checks, all pass, standard library only, no floating point and no `assert`. Three interpreter modes give byte-identical output, SHA-256 `22b3e304944e295b44eec4c8d86c2eb503a109a3e8993a904454484cefb00e25`.
- `./check.sh` reproduces all of the above.

### Scope and overlap

- Values of $\Omega$, $\operatorname{Reg}$, $c_r$ and the analytic order of $\text{Ш}$ are numerical (256-bit fixed point, repeated at 320 bits). Mordell–Weil indices of the isogenies, torsion subgroups and Tamagawa numbers are exact.
- The Lean modules formalise the algebra only. They do not formalise elliptic curves, $L$-functions, heights or $\text{Ш}$.
- Theorem C is a smoothed form of Goldfeld's partial-product observation. No novelty is claimed for it.
- #279 draws on the same December 2026 preprints for its motivation. No theorem or file is shared with it.
