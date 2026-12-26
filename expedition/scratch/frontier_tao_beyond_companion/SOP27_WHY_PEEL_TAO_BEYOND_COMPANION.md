# SOP-27 Why-Peel · Tao beyond-companion shielding, cross-family audit

**Scope** · Recursive why-peel (`L0 -> L5`) and five neighbour lenses (`U-1..U-5`) for the beyond-companion study of Tao's §§13–15 (arXiv:2612.21477v1). It settles the Definition 14.3 index question raised in the earlier audit and adds the exact bracket at \(d=9\).

| Artifact | SHA-256 |
|---|---|
| [verify_tao_autopeel_crossfamily.py](verify_tao_autopeel_crossfamily.py) | `11b761544860bfdbf761740112955157aaa8d58978f9cc57546a1ec061dad178` |
| [TAO_AUTOPEEL_CROSSFAMILY_CERT.json](TAO_AUTOPEEL_CROSSFAMILY_CERT.json) | `3c2d6753c05c327a0c0afd13512af1ccca148967fe2ec11e15d87243fbaac0fe` |
| [verify_tao_beyond_companion.py](verify_tao_beyond_companion.py), corrected flag | `20c6007bfb5f9c7e027f348f929fe1fd499c0cc26d116137a16dffa7472226b6` |
| [TAO_BEYOND_COMPANION_CERT.json](TAO_BEYOND_COMPANION_CERT.json), unchanged | `75c4f8ffb2677df6467decd20e6f12a0d4edcfef6814fc9598bc76b891c61855` |

Both verifiers were bit-identical across `python3 -I -B`, `-I -O -B` and `-I -B -W error`. The cross-family verifier runs in about 2 s on the standard library alone, with zero bare asserts, and imports nothing from the earlier script. `aletheia audit-check --scripts ... --safety-scan` returned `PASS` with zero leaks.

## 1. Verdict on Definition 14.3

**Tao's text.** \(V^-\) annihilates \(\operatorname{span}(T^je,\ldots,T^{d-1}e)\) and \(V^+\) annihilates \(\operatorname{span}(T^{j+1}e,\ldots,T^{d-1}e)^\perp\) for some \(0\le j<d\). In the example that follows, coordinate projections onto \(x_1..x_i\) and \(x_j..x_d\) form a strong pair exactly when \(i<j-1\).

**Chain form.** Index the chain of \((H^D,S,e')\) from zero by \(dj+i\) on \(X^iY^jg\). Let \(L\) be the last index with a nonzero first slot and \(R_+\) the earliest index used by any last-slot vector. The first inclusion holds exactly for tails starting at \(j\ge L+1\). The second needs \(R_+\ge j+1\). So the definition holds iff
\[
R_+-L\ \ge\ 2 .
\]
The report's §3 said \(\ge3\), with the smaller tail at \(L+3\). That was **off by one**. Its own §1 already said "a gap of two", so the error was local to one sentence. The original verifier's `strong` flag used the same \(\ge3\).

**Why \(D_{\min}=11\) survives.** With exact anchors the first slot of \(Y^jg\) is \((-t)^jg_1\), so \(L=d(d-1)\). The last-slot generator has coefficients \(c_{j-1}=tc_j\) with \(c_{D-1}\) a unit, so \(R_+=d(D-d)+d-1\). Hence
\[
R_+-L=d(D-2d+2)-1\equiv-1\pmod d .
\]
For \(d\ge4\) the gap jumps from \(-1\) to \(d-1\) at \(D=2d-1\). No value lies in \(\{2\}\), so both readings give \(D\ge2d-1\), and that is \(11\) at \(d=6\). The approximate-anchor minimum of 4 is also unchanged, since the report's bound \(R_+-L\le d(D-4)+3\) is negative at \(D=3\). The two readings separate only at \(d=3\), with minima 5 and 6, where the report makes no claim.

**Machine checks.**

* The definition is tested literally, by rank tests of the subspace inclusions on the Krylov chain. It is not routed through \(L,R_+\). A second path solves for the chain coordinates of the last slot, and the two agree on every case.
* Right shift, \(d_0=2..9\), all \((i,j)\): strong iff \(i<j-1\). The gap-three reading wrongly rejects 28 pairs, exactly those with \(j=i+2\).
* \(d=6\), exact anchors: \((L,R_+)\) is \((30,17),(30,23),(30,35),(30,35),(30,41),(30,47)\) at \(D=8,9,11,11,12,13\). Definition 14.3 holds iff \(D\ge11\), and whole rows hold iff \(D\ge13\). Every boolean agrees under both thresholds.
* Approximate anchors at \(D=3,4,5\): \((15,2),(10,13),(10,19)\). The strong pair holds iff \(D\ge4\).
* The 12-slot half-link null reproduces the pivot \(-34903/555660\).

After the corrected flag, the original certificate hash is unchanged (`75c4f8ff…`). This confirms that no recorded boolean moved.

## 2. The \(d=9\) bracket at \(\varepsilon=1/2\), closed disk

\[
\boxed{554\le D^*(9)\le558}
\]

**Lower end, a theorem.** Put \(s_j=2u_j\). Then \(|s_j|\le1\) and \(\sum s_j^m=-2\cdot4^{m/2}[m\text{ even}]\) for \(1\le m\le8\). For real \(c\), the function \(h(s)=\sum_{a,b}c_ac_bH_{a-b}(s)\) is harmonic, where \(H_m=s^m\) for \(m\ge0\) and \(\bar s^{-m}\) otherwise. On the circle it equals \(|\sum c_as^a|^2\ge0\), so \(\sum_jh(s_j)\ge0\), giving \(n\ge2x^\top Cx/x^\top x\) with \(C=(4^{|i-j|})_{i\ne j}\) of size \(5\). An integer power-iteration vector gives the Rayleigh quotient \(551.797866\ldots\) and the Collatz–Wielandt cap \(551.797867\ldots\). So \(n\ge552\) for complex, nonsymmetric configurations. This continuous value is exactly the Fejér–Riesz mass \(W^*(4,1/2)\) from the KMS quadrinomial \(z^6/4-z^5-z+1/4\), with a floating cross-check of \(551.7978663537\).

**Upper end, an exact witness.** In \(w=z^2\) with \(y=s/4\), take 74 conjugate pairs on \(|s|=1\) at \(\cos\theta=623/1000\) and 63 at \(\cos\theta=-943/1250\). Add four nodes fixed by Newton's identities, the roots of \(s^4+\tfrac{1437}{1250}s^3+\tfrac{5080759}{6250000}s^2+\tfrac{15481849}{78125000}s+\tfrac{2569836174959}{7812500000000}\). An exact Schur–Cohn reduction puts all four strictly inside the disk. The product polynomial satisfies \((1-w)G\equiv1\bmod w^5\) by a second, independent path. That makes 278 nodes in \(w\), so \(n=556\) and \(D=558\).

**What stays open.** \(D\in\{554,\ldots,557\}\). Numerical pair-structured searches in the earlier run found no witness at \(n=552\) or \(554\). That is search evidence only. The analogue of the six-group integer cover that excludes 143 at \(d=7\) has not been attempted. The witness touches \(|u|=1/2\), so the open-disk value just below \(1/2\) is not bracketed above by 558. A margin probe at \(r=4.005\) gave a maximal root of \(1.11>1\).

## 3. Cross-check of Targets 1–3, recomputed independently

| Target | What was recomputed | Result |
|---|---|---|
| 1 | Trace column \(2(q/2)^{2M}\), all 20 grid points | matches |
| 1 | Balanced packets, brute force over all 255 grid values of \(s/B\) at \(\mu^*\) and \(\mu^*-1\); \(g^\mu\equiv(1-w^2)^{-1}\); Schur complement \(=B^2(1-\mathcal C)\); dyadic link reserve | all 20 match |
| 1 | Fixed-link and scaled overlap by an independent tile recurrence, at \((M,q)=(2,4),(2,6),(3,4)\) | 92/50, 439/227, 930/193 |
| 1 | Fixed links at \(q=10\) lie within 0.3% above \(2/(3M)\) for \(M=2..6\); shear determinant \((4-\alpha^2)^2-4h^2\); \(kn\,b_k\to1\) | holds |
| 2 | Core 8, strong pair 11, whole rows 13 under exact anchors; 4 and 5 under approximate anchors; ring traces of \(F^k\), \(Y^D=0\), rank \(6D\), exact Gram pivots | holds |
| 3 | \(d=3\): 10 closed, 12 just below \(1/2\) (vertex bound \(8\varepsilon^2<2\) for nine points) | holds |
| 3 | \(d=5\): Toeplitz \(35.596\Rightarrow n\ge36\), witness \((1+w/9+5w^2/81)^9\) strictly inside | 38 |
| 3 | \(d=7\): Toeplitz \(140.111\Rightarrow n\ge141\); 144-point witness at \(r=4027/1000\) rebuilt by two paths | 146, see below |

The \(d=7\) exclusion of \(n=141,142,143\) rests on the earlier integer Bernstein cover, which I re-ran (bit-identical, `75c4f8ff…`) but did not re-derive. Zero padding makes feasibility upward closed, so excluding 143 suffices.

## 4. `L0 -> L5`

| Level | Question | Peeled answer |
|---|---|---|
| L0 | What was claimed? | \(2/4^M\); \(c>2/(3M)\); at \(d=6\) the values 8/11/13/38; \(D^*(3,5,7)=(12,38,146)\) below \(1/2\) and \((10,38,146)\) at it. One flagged doubt about the strong-pair index. |
| L1 | Why did an off-by-one leave the number intact? | The gap is quantised. Under exact anchors \(R_+-L\equiv-1\pmod d\), so thresholds 2 and 3 fall in the same empty window. |
| L2 | Why is it quantised? | Both anchors act as the pure shift \(t\). First-slot visibility and last-slot onset are \(t\)-adic valuations that advance one degree per chain row of length \(d\). The block-Jordan structure aligns both indices to multiples of \(d\), up to the \(-1\) offset. |
| L3 | Why does \(d=9\) need 552 when the top moment alone gives 512? | The trace bound is the Rayleigh quotient at \(x=e_0+e_M\). The Perron vector adds geometric tails \(4^{-k}\) at both ends. Using all moments jointly, by Carathéodory–Toeplitz duality, buys the factor \(\approx16/15\). |
| L4 | Why can't 552 be met as easily as 36 at \(d=5\)? | The extremal measure sits on two conjugate pairs of the circle with non-integer masses (\(\approx275.9\) nodes in \(w\)). Rounding to integers breaks four moment equations, and repairing them costs interior nodes, here four in \(w\), i.e. up to four more slots. The integrality gap \(n^*-W^*\) runs \(0,\,0.40,\,3.89,\,[0.20,4.20]\). |
| L5 | Bedrock | Analytic: the harmonic minimum principle and Fejér–Riesz positivity (\(h=\lvert f\rvert^2\) on the circle). Spectral: the Perron root of a positive Toeplitz matrix, two-sided by Rayleigh and Collatz–Wielandt. Combinatorial: integer counts and padding monotonicity. Linear-algebraic: Definition 14.3 is a two-step separation of a Krylov flag. Below this the open cases \(554..557\) form a finite real-algebraic decision problem (report §5), which is computation, not another why. **Halt.** |

## 5. Neighbour lenses `U-1..U-5`

| Lens | Probe | Finding |
|---|---|---|
| U-1 · thresholds | Sweep the gap threshold 2 versus 3 for \(d=3..12\); probe both ends of the \(d=9\) bracket | The readings agree for \(d\ge4\) and separate only at \(d=3\) (5 against 6). The \(d=9\) ends are \(551.7979\) continuous, 552 integer, 556 attained. |
| U-2 · dual transforms | Harmonic Toeplitz dual (lower) against Collatz–Wielandt (upper) | A two-sided exact bracket of \(W^*\) for \(M=1..10\), agreeing with the KMS quadrinomial at \(M=4\) |
| U-3 · modes | Perron vector of \(C\) | End-concentrated with geometric decay \(4^{-k}\). Self-consistency gives \(\mu=\sum16^{-i}=16/15\), so \(W^*(M,1/2)\sim\tfrac{32}{15}4^M\). Certified: \(W^*/4^M\) decreases strictly from \(M=2\) and stays above \(32/15\) through \(M=10\) (\(2.1333\ldots\) at \(M=10\)). The limit itself is a derivation sketch, not certified. |
| U-4 · failures | Is the jump \(10,38,146,[554..558]\) geometric? | No. \(n^*=8,36,144\) has ratios \(4.5, 4\), then \([3.83,3.86]\). The naive \(4\times144=576\) and the closed form \(9\cdot4^{M-1}\) both exceed the 556 witness, so both are refuted. Growth is \(4^M\) only asymptotically, with constant \(32/15\) for the continuous part rather than the trace constant 2. |
| U-5 · opposite tests | Open against closed disk at \(d=9\); approximate against exact anchors | The 558 witness is closed-disk only, and the open side is unbracketed above. The approximate-anchor strong-pair minimum 4 is insensitive to the threshold. |

This also reconciles two limits. At fixed \(M\), \(\varepsilon^{2M}W^*\to2\) as \(\varepsilon\to0\) (PR #135). At fixed \(r=4\) and \(M\to\infty\), the constant is \(2\cdot r^2/(r^2-1)=32/15\). The two agree because \(r^2/(r^2-1)\to1\).

## 6. Process reflection

* The earlier run flagged the index doubt but timed out before resolving it. Two things decided it quickly: Tao's own worked example (\(i<j-1\)), which pins the convention without interpretation, and testing the definition **literally** as subspace inclusions rather than through the \(L,R_+\) shorthand that carried the error.
* A wrong threshold that changes no number is still a defect. It would have bitten at \(d=3\), and a formaliser copying the sentence would have proved the wrong lemma. The fix went into the report, the verifier flag and the audit log. Since the certificate hash is unchanged, the fix demonstrably moved no data.
* The earlier notes phrased the lower end as "no 552-slot witness turned up". That is a search result, not a bound. The bound is the Toeplitz theorem, and it gives 552 *middle* slots, i.e. \(D\ge554\). Keeping search evidence and proof in separate sentences avoided overstating the bracket.
* Time-boxing: I did not attempt the integer cover for \(554..557\). The \(d=7\) precedent suggests a six- or eight-group Bernstein cover would be needed, which is a separate job.
