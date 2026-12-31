# Independent Adversarial Mathematical & Code Audit (Read-Only)

You are performing a strict, independent adversarial audit of a pure-mathematics study on the exceptional Jordan algebra $J_3(\mathbb{O})$ claiming:
1. An exact $\mathbb{Q}(\sqrt{3})$ construction of 13 mutually unbiased Jordan frames via a $\mathbb{Z}_3^3$-grading ($\mathrm{PG}(2,3)$) generated from a maximal-Glennie triple, with $54\,\Phi_8(g,h,k) = \det(g,h,k) \bmod 3$ on all 286 triples; a smooth 12-dimensional moduli space of unbiased 4th frames near $[1:\pm 1:\pm 1]$; a 4-frame maximal-extension rigidity theorem (exact 4 frames make all four triples maximal; 5 mutually unbiased frames with all 10 triples maximal are impossible).
2. Exact structural identities unifying Glennie's degree-8 and degree-9 $s$-identities on $J_3(\mathbb{O})$: $G_8(A,B,C) = 2\nabla_C Q_8$ and $G_9(A,B,C) = A\circ G_8(B,C,A) + B\circ G_8(C,A,B) - C\circ G_8(A,B,C) = 2(A\circ\nabla_A + B\circ\nabla_B - C\circ\nabla_C)Q_8$; linear pairings $\langle G_9, I\rangle = 6Q_8$ ($\sup = 8/9$), $\langle G_9, A\rangle = 4\operatorname{tr}(A)Q_8$, $\langle G_9, B\rangle = 4\operatorname{tr}(B)Q_8$, $\langle G_9, C\rangle = 0$; $\sup \|G_8\|^2 = 32/81$; and a distinct non-MUB orbit lower bound $v = (50053 + 95489\sqrt{2329})/6718464$ for $\|G_9\|^2$.
3. Exact Weyl-group invariant dimension $\dim \operatorname{Inv}_{F_4}(\mathbf{273}^{\otimes 3}) = 2$ and two coordinate-free two-term formulas for $Q_8$:
   - $Q_8 = 2\operatorname{Alt}\langle(a\circ b)\circ(b'\circ c), c'\circ a'\rangle + \frac{3}{4}\operatorname{Alt}\langle a,b\rangle\langle b',c\rangle\langle c',a'\rangle$,
   - $Q_8 = \frac{1}{8}\operatorname{Alt} N(a\times b, b'\times c, c'\times a') + \frac{1}{2}\operatorname{Alt}\langle a,b\rangle\langle b',c\rangle\langle c',a'\rangle$.

Your working directory is a strictly read-only snapshot containing `REPORT.md`, `verify_j3o_g9_mubs.py`, `mutate_j3o_g9_mubs.py`, `run_r4_parity.py`, `explore_j3o_g9_mubs.py`, `verify_report.json`, `mutation_report.json`, `R4_PARITY.json`, and `EXPLORE_SUMMARY.json`. Do NOT create files in the workspace (run independent checks via stdin or clean `/tmp`).

Your job is to TRY TO BREAK EVERY CLAIM. Audit thoroughly:

1. **Independent Zero-Shared-Code Mathematical Verification:**
   - Implement your OWN independent exact-arithmetic octonion algebra and $J_3(\mathbb{O})$ Jordan product (zero shared code with `verify_j3o_g9_mubs.py`) and independently test on multiple generic integer/rational triples $(A,B,C)$ (including traceless AND non-traceless triples, OFF the diagonal/complex slice!):
     (a) Both coordinate-free two-term formulas for $Q_8$ against direct evaluation of Glennie's $G_8$ (check exact scale factor, sign, and whether the traceless vs non-traceless shift changes anything!),
     (b) $G_8(A,B,C) = 2\nabla_C Q_8$ and $G_9(A,B,C) = A\circ G_8(B,C,A) + B\circ G_8(C,A,B) - C\circ G_8(A,B,C)$ directly from McCrimmon's definition of $G_9$ (`H_9(x,y,z) - H_9(y,x,z)`), AND check all four pairings $\langle G_9, I\rangle$, $\langle G_9, A\rangle$, $\langle G_9, B\rangle$, $\langle G_9, C\rangle$,
     (c) Whether $G_9$ genuinely vanishes on the free associative algebra / $H_3(\mathbb{H})$ (catch any normalization/sign bug in McCrimmon's formula!),
     (d) The 13-frame $\mathbb{Z}_3^3$-grading construction, all overlaps $= 1/3$, and $54\Phi_8(g,h,k) = \det(g,h,k)\bmod 3$ (check sign/ordering conventions carefully!),
     (e) The $\|G_9\|^2$ algebraic lower bound $v = (50053 + 95489\sqrt{2329})/6718464$ and its quadratic polynomial $272097792 v^2 - 4054293 v - 128000000 = 0$ — verify that the claimed witness actually lies on the spin-1 manifold (`tr=0`, `tr X^2=2`, `tr X^3=0`, valid octonionic Hermitian $B$ with positive semidefinite Gram matrix!) and actually achieves $\|G_9\|^2 = v$!
2. **Written Proof Audit:**
   - Scrutinize the 4-frame maximal-extension rigidity theorem (Steps 1–4) and the 5-frame impossibility corollary: is Step 1–4 completely airtight, or does it have any hidden assumption about ordering/signs or cyclic $F_4$ automorphisms?
   - Scrutinize the application of Banach's theorem to prove $\sup \|G_8\|^2 = 32/81$: is $Q_8(A,B,C)$ actually a *symmetric* multilinear form in the sense required by Banach's theorem (it is degree 3 in EACH variable and alternating across the 3 variables — does Banach's theorem apply as stated, or is there a gap?!)?
   - Scrutinize the written $F_4$-uniqueness argument for $Q_8$ and the $W(F_4)$ invariant dimension counts (`77`, `8`, `2`).
   - Check the claimed smooth 12-dim moduli space proof (is rank 12 at $[1:\pm 1:\pm 1]$ computed on the real tangent space of the 24-dim frame manifold, and are the 12 equations actually independent real equations?).
3. **Verification & Mutation Code Audit:**
   - Run `python3 -I -B verify_j3o_g9_mubs.py` and `python3 -I -B mutate_j3o_g9_mubs.py` (or inspect carefully + test adversarial mutations via stdin) checking for tautologies, check-count inflation, silent skips, or weak mutants.
4. **Output Format (Mandatory):**
   Conclude with:
   - `VERDICT: PASS` | `PASS_WITH_FIXES` | `FAIL`
   - `BLOCKERS:` (`NONE` only if zero soundness/proof/verifier blockers exist)
   - `WARNINGS:`
   - `INDEPENDENT_CHECKS:`
   - `SUMMARY:`
