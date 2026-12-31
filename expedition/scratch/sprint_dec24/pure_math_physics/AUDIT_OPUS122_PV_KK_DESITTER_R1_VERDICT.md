VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 3 | P2: 15

# Referee report

## Basis of this review
- I read all nine files in full. This session has no shell, so I did not execute anything.
- **Not reproduced:** the SHA-256 digests, the live PASS, the `-O` parity and the receipt timings. I assessed these only by reading code and checking internal consistency.
- **Derived by hand:** the formulas below, unless a line says otherwise.
- **Citations:** I checked these from memory, with no network lookup.

**Summary.** I found no wrong formula or theorem. The three P1s all concern the harness and what it is said to establish, not the physics.

## Differences between the commission brief and the bundle
- **Barrier height.** $\frac{5\sqrt5-11}{32}\frac{b^2}{c}$ belongs to the *quartic* potential, not the cubic one named in the brief. The bundle is right (`README.md:7`, `MANUSCRIPT.md:130-142`). The cubic midpoint barrier is $b^3/(432c^2)$.
- **"Mod-13 graph connectivity."** No such check exists. There is a 13-vertex cone, and a separate Welch value of $1/13$.
- **"Descendant sleeper control."** This does not exist either (see P1-1).

## Axis 1: Mathematics and physics

| Claim | Result |
|---|---|
| Redshift split | Correct. PV coefficients $-\tfrac23,-\tfrac98,-\tfrac{32}{15},-\tfrac{625}{144}$ minus GR $-\tfrac12,-\tfrac58,-\tfrac78,-\tfrac{21}{16}$ give $-\tfrac16,-\tfrac12,-\tfrac{151}{120},-\tfrac{109}{36}$. |
| Isotropic light speed | Correct. GR is $1-2u+\tfrac94u^2-2u^3+\tfrac{25}{16}u^4$, giving $-\tfrac14,\tfrac23,-\tfrac{43}{48}$. |
| Photon sphere | Correct: $r=2M$, $R=2\sqrt e M$, $b_c=2eM$. |
| Deflection series | Correct. All eight PV coefficients match the certificate, as do GR orders 1–3. GR order 4 matches the known $3465\pi/64$. I did not rederive GR orders 5–8. Terms at $b_c$ behave as $1/k$, the expected logarithmic divergence. |
| Stress-energy | Correct: $R^\mu{}_\nu=\mathrm{diag}(0,-2,0,0)f$, $G^\mu{}_\nu=\mathrm{diag}(1,-1,1,1)f$, with phantom scalar $\phi=u/\sqrt{4\pi}$. |
| de Sitter windows | Both "exactly when" statements hold for $a,b,c>0$, by strict monotonicity of $a(x)$. |
| Quartic midpoint | Correct: $a^2=b^3/(4c)$, $t_{\max}=(\sqrt5-1)/4$, heights $5t/8-1/8$ and $1/16$, and $256D^2+176D-1=0$. |
| Casimir sign | Correct for the stated truncations, and properly limited at `MANUSCRIPT.md:148`. |
| Shape kinetic term | Correct. I rederived $K_J=1/(2F)$ from the internal metric $L^2\begin{pmatrix}1&\chi\\\chi&1\end{pmatrix}$. |
| Factorizations mod 181 | Correct. 21 is a nonresidue, since $(3/181)=1$ and $(7/181)=-1$. |
| Graph | Correct: 42 edges, trace 84, connectivity 6 and 28, unique optimum $(5,3)$ at cost 186. |
| Thermodynamics | Correct, including the $3/2$ counterexample. |

**SIC check.** I evaluated the primary fiducial numerically by hand and got $n\approx1117851$.
- $|\langle v,Z^3v\rangle|/n\approx0.37797$ and $|\langle v,X^3v\rangle|/n\approx0.37796$, against $1/\sqrt7=0.377964$.
- $|\langle v,Zv\rangle|^2$ and $|\langle v,Z^2v\rangle|^2$ both come to $1.78513\times10^{11}$, equal to $n^2/7$.
- By conjugation this covers 6 of the 35 nonidentity displacements. The other 29 rest on the engines.

## Axis 2: Exactness and independence
- **Exactness holds.** I found only `int` and `Fraction` arithmetic, with no power operator, true division or float literal. Both JSON callbacks reject non-integers, and byte-canonical comparison also catches duplicate keys.
- **Independence is genuine in three sections:**
  - Geometry: series composition vs. Lagrange inversion, and warped-metric vs. conformal Ricci.
  - Frames: displacement covariance vs. a full 1260-pair table in another basis.
  - Graph: golden-ratio coordinates vs. offset pentagons.
- **It is weak in moduli and thermodynamics** (P1-3).

## Axis 3: Harness
- **Crash accounting is sound.** Kills require exit 10 or 11, empty stderr and one named line. Crashes exit 1, and the wrong-scorer control must fail.
- **Path guards are sound.** All four entrypoints walk unresolved components with `os.lstat`.
- **Manifest controls exist** for binary CRLF and digest mismatch.
- **Receipt counts agree with the source:** 89 AST, 68 guard, 19/38 certificate, 22/44 semantic and 28 crash.
- **Receipt timings are consistent.** Serial stages sum to 24,091,042,468 ns against 24,093,305,172 ns elapsed.

## P0 findings
None.

## P1 findings

### P1-1. Timeout reaping is never exercised, and nested sessions can leave orphans
**Where:** `verify_bundle.py:406-433`; `mutate_pv_kk_audit.py:157-191`; `README.md:35`

- No control triggers a timeout, exit 13, `killpg` or a sleeping descendant. The receipt has no such count.
- The suite and each engine start separate sessions, so the bundle's `killpg` reaches the suite but not its engine. Cleanup depends entirely on the suite's SIGTERM handler.
- That handler misses a child if SIGTERM arrives after the spawn at line 179 but before the assignment at line 183.
- If the suite must be SIGKILLed after one second, its engine survives.
- If the leader exits on SIGTERM, a descendant that ignores SIGTERM and has closed its pipes also survives.
- `verify_bundle.py` has no SIGTERM handler, so killing it detaches everything below it.

**Fix:**
1. Add a control that spawns a child with a SIGTERM-ignoring sleeping descendant under a short deadline.
2. Require exit 13 and confirm the descendant is gone, then record the count in the receipt.
3. Always send a final SIGKILL to the group.
4. Block SIGTERM across spawn and assignment, or keep engines in the suite's group.

### P1-2. Nearly half of the primary's mutants do not test a derivation
**Where:** `mutate_pv_kk_audit.py:24-36, 40-56, 57-64`

- Eight of the 22 primary mutants alter a finished result just before its assertion: redshift, speed, PV second and third order, the Ricci sign, and three thresholds.
- Two more (lines 57-64) alter `advertised`, which is the *expected* value, so the mathematics is untouched.
- These ten show that assertions are live, not that the derivations are sensitive to error.
- No mutant targets series inversion, the Wallis factors, GR deflection, the cubic barrier, the quartic height threshold, the parameter windows, Einstein-frame scaling or the integer optimum.

**Fix:** mutate upstream quantities. Examples for the primary:
- the factor $(j-1)/j$ in `wallis`
- `exponential(-2)` in the PV deflection
- the `5` in `quadratic_multiply`
- the `3` in `cubic_a`
- `height` for $m=4$

Pair these with `generalized_binomial(3*k, j)`, `alpha`/`beta` and `quartic_zero_y` in the oracle.

### P1-3. Several "independently recomputed" certificate fields are typed constants in both engines
**Where:** `verify_pv_kk_audit.py:223-224, 469-474, 493`; `independent_oracle.py:134-152, 179-186, 421`; claim at `MANUSCRIPT.md:5`

- **`casimir_leading_sign`:** each engine sets $-1$ and then checks that it is negative. The oracle never tests $V''<0$.
- **`released_heat_coefficients`:** typed as `[1, -1]` in the primary and compared with the same literal. The oracle types the sign.
- **Oracle moduli:** the stationary bounds and the cubic discriminant coefficients are typed in.
- **Oracle line 140-141:** it evaluates the discriminants at $q=0$, which says nothing about the window endpoints.
- **`kinetic_numerator`:** the oracle builds it from a typed `3`.

The values are correct, but agreement between the engines is not evidence for these fields.

**Fix:** compute discriminants from polynomial coefficients. Derive the Casimir sign from the coefficient of the highest power and test $V''$. Solve the entropy balance symbolically for the heat coefficients. Otherwise, label these fields as inputs in `MANUSCRIPT.md` §5.

## P2 findings

1. **`README.md:7`**: the cubic criterion omits $a,b,c>0$. It fails for $b<0$. Add the condition.
2. **`README.md:11-15`**: Python is never named. `int.bit_count` needs Python 3.10 or later. `/dev/shm` is Linux-specific, although the text says POSIX.
3. **`README.md:5`, `MANUSCRIPT.md:5`**: "its own arithmetic" overstates the separation. Both engines trust the same interpreter, `Fraction` and `json`. Say so.
4. **`MANUSCRIPT.md:19-34`**: state the domain. The outer PV branch needs $U\le1/e$, and the static GR comparison needs $U<1/2$.
5. **`MANUSCRIPT.md:65`**: the radius $1/(2e)$ comes from $(2k)^k/k!$, not "because $I_k$ decays as $k^{-1/2}$". That decay only sets the $1/k$ endpoint behaviour.
6. **`MANUSCRIPT.md:150`**: $\chi$, $F$ and $K_J$ appear without derivation. State the internal metric given in the table above.
7. **`MANUSCRIPT.md:191`**: informational completeness is not argued. Add that the projector Gram matrix (1 on the diagonal, $1/7$ off it) is nonsingular, so the 36 projectors span the operator space.
8. **Citations:**
   - Line 179: "Zauner, 1999" links to the 2011 English translation. Label it that way.
   - Line 181: credit Scott and Grassl (2010) for the "6a" label, and confirm that arXiv:1209.1813 tabulates this vector.
   - Line 15: credit Dicke for the PV antecedent and Papapetrou and Yilmaz for the exponential metric.
   - Line 193: arXiv:2611.06917 postdates my knowledge, so I could not confirm it. Check the authors, identifier and claim before release.
9. **`MANUSCRIPT.md:164, 203`**: the choices of 181 and the cut threshold 26 are unmotivated. Give a reason or call them illustrative.
10. **`independent_oracle.py:349-354`**: the positivity bound is typed from the other basis and reads only `base[0][0]`. Derive it from the stored vector.
11. **`verify_pv_kk_audit.py:483-492`, `independent_oracle.py:436-443`**: the Carnot identity is checked only at sample points (16 and 3). Compare coefficients, or say the check is pointwise.
12. **`verify_bundle.py:322, 327, 350-358`**: the "redeclared" and "decorated" controls also raise a non-constant argument, so they are rejected without isolating the intended rule. Use a constant argument and assert the expected message, as `manifest_controls` does.
13. **`verify_bundle.py:28`, `mutate_pv_kk_audit.py:185`**: the engine and whole-suite deadlines are both 120 s, so the inner timeout cannot fire first in bundle mode. Shorten the inner one.
14. **Control coverage:**
    - `mutate_pv_kk_audit.py:19` omits `ZeroDivisionError` and `AttributeError`, which are plausible real crashes. They still fail closed.
    - Crashes are injected only at probe entry.
    - No control covers an extra bundle member, a FIFO, or a missing or reordered manifest line.
15. **Receipt and scope:**
    - The receipt records no interpreter version or platform, and `verify_receipt` can test only the plausibility of timings.
    - `MANUSCRIPT.md` §5 should list the claims supported by prose alone: the throat, the scalar source, the convergence radius and barrier uniqueness.

## Recommendation
Accept after the three P1 fixes and a reseal. The mathematics can stand as written, subject to the P2 clarifications. The author should attach a fresh `--check` transcript, because I could not run the replay.
