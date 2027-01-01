# Findings: Stepanov–Wronskian Height-Defect Bounds & Elliptic-Motive Converse Engine

1. **Lean 4.37.1 Kernel Verification:** [RothVojtaConverseMotivesEngine.lean](RothVojtaConverseMotivesEngine.lean) (`3,493` lines, `import Std` only, `268` theorems, `54` `#print axioms` checks, `0` warnings, `0` custom axioms, `0` `native_decide`) passes `lean -o` and `leanchecker --fresh` with `RC=0`.

2. **Wronskian Independence & Order-Drop (`QPolyWronskian`, L188–L1740):** Proved `wronskian2_eq_zero_iff_linDep` ($W(f,g)=0 \iff \mathbb{Q}$-dependence, L1504), `wronskian2_natDeg_le` ($\deg W \le \deg f + \deg g - 1$, L1386), `wronskian2_ordAt_ge` ($\operatorname{ord}_a W \ge \operatorname{ord}_a f + \operatorname{ord}_a g - 1$, L1599), and $3 \times 3$ theorems (L1653, L1693, L1740).

3. **Effective Stepanov–Osgood–Vojta Bounds (`EffectiveRothVojta`, L1883–L2196):** Proved $W(A q^d, B p^d) = p^{d-1} q^{d-1}(d A B\, W(q,p) - W(B,A) p q)$ (L1905), $m + \operatorname{ord}_a A \le \deg p + \deg q + \deg A + \deg B \le 2 H(p,q) + \deg A + \deg B$ (L1992), 3-section Subspace bound (L2122), Roth anchor-height non-effectivity (L2180), and curve coercivity iff $2g - 2 > 0$ (L2196).

4. **Bare Operator Bridge & Padé Certificates (`DilationDefectBridge`, L2245–L2377):** Proved `dilation_defect_coercivity_bridge` (L2313) mapping residual slack $\delta_\infty = (\deg p + \deg q + \deg A + \deg B - 1) - \deg E_d \ge 0$ into `P124Triple` / `coerciveTrap`, with 4 Padé certificates (L2331–L2377) including $\delta_\infty = 1$ tightening $4 \to 3$ on $(1-t)y^3 = 1+t$.

5. **CM $\mathbb{Z}[i]$ Twists on $E_5$ (`GaussianCMHeckeE5`, L2439–L2747):** Proved unique primary split mod $(2+2i)$ (L2525), certified $a_p(E_5) = 2 \chi_5(p) a_{\mathrm{prim}}$ ($p \equiv 1 \bmod 4$) and $a_p = 0$ ($p \equiv 3 \bmod 4$) across 12 good primes (L2631), falsified $-2 a_{\mathrm{prim}}$ at $p \in \{29, 41\}$ (L2650), and proved $w(E_5 \otimes \chi_D) \in \{\pm 1\}$ (L2699).

6. **Cyclotomic Weil Converse (`WeilConverseContinuation`, L2885–L3415):** Proved zero-axiom $\mathbb{Z}[\zeta_{12}]$ orthogonality $\sum_\chi \chi(a)\bar{\chi}(b) = \varphi(q)\delta_{a \equiv b}$ ($q \in \{3,4,5,7,8,12\}$, L3006), coprime coefficient recovery (L3170), real-twist aliasing mod $5$ (L3223), odd-rank barrier (L3309), and off-line quartet zero $s_0 = \frac{3}{4} + i$ ($\Delta_u = -1 < 0$, L3393, L3415).

7. **Dual Zero-Shared-Code Verifiers:** [verify_roth_vojta_converse.py](verify_roth_vojta_converse.py) and [independent_oracle_roth_vojta.py](independent_oracle_roth_vojta.py) (`0` floats, `0` `assert`, 44 primes $p \le 200$, 307 cells, 11/11 kills) emit byte-identical `578`-byte stdout (`be24917106f34b101cc2c31abd320d1f4837e57573dfd83938e3a965445a2834`) across `-I -B`, `-I -O -B`, and `-I -B -W error`.

8. **Scope Boundary:** Proves exact function-field, CM finite-field, cyclotomic converse, and algebraic quartet theorems over `Std`; unconditional number-field effective Roth/Subspace/Mordell/Vojta, integer `abc`, analytic $L(E,s)$ continuation, GRH, and BSD are not claimed.
