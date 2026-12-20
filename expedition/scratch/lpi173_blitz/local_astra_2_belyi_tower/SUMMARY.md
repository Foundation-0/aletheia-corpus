**Verified and committed locally. Nothing pushed.**

### Main discovery

Degree **18** is the sharp threshold at which prime-power spectral measurements fail to determine a ramification partition. The unique ambiguous pair through that degree is

\[
A=(2,3,3,10),\qquad B=(1,5,6,6).
\]

Both connected three-puncture examples agree at every prime power, yet order six gives opposite certificate decisions:

\[
Q_A=\frac{54}{53}>1>\frac{54}{55}=Q_B.
\]

Under power postcomposition by any positive integer \(t\), the exact obstruction persists:

\[
\boxed{Q_A>1>Q_B\iff \frac{m}{\gcd(m,t)}=6.}
\]

The signed surpluses remain \(+1/3\) and \(-1/3\).

I also proved the higher-genus, multi-puncture divisibility bound with its complete equality criterion and tower conservation laws.

### Verification

| Check | Result |
|---|---:|
| Lean 4.36.0 modules | 8/8 PASS |
| Audited theorems | 64/64 PASS |
| Verbose and fresh kernel replay | 16/16 PASS |
| Exact oracle comparisons per run | 286,831 |
| Negative controls | 16/16 PASS |
| Three interpreter modes | Byte-identical |
| Committed `.olean` files | 0 |

**Scope:** The degree-18 classification is a candidate original contribution. Publication priority remains unestablished. The formal results concern finite operators and ramification certificates, with numerical Riemann–Hurwitz assumed for general covers. No unconditional Diophantine finiteness or continuum-limit claim is made.

### Local staging

- [Study and proofs]( /tmp/pr_math0_astra_belyi_tower/studies/belyi-syzygy-towers/README.md)
- **Branch** `feat/belyi-syzygy-towers-and-multipuncture-rigidity`
- **Commit** `aad280ecad98cc0f768f3f6d3307e93d27b8aa21`
- **Author** Ahraz Arifuddin
- **Working tree** Clean

All three requested handoff files are complete, including the 15-line `FINDINGS.md`. The rational `abc` constant was untouched.