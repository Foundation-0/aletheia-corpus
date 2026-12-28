# Five checked Ramsey inequalities

One printed endpoint changes in [DS1 revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=16). The target of five printed improvements was missed. None of the twelve excluded cells appears in the results.

| Target | Printed interval | Lower | Gain | Location |
| --- | --- | ---: | ---: | --- |
| $R(J_6,K_6)$ | 58 to 104 | 59 | 1 | §3.1, Table IIIa, p. 16 |

The value follows from [Exoo's construction](https://arxiv.org/abs/2310.17099), Table Ia on p. 6 and §3.1(b). Every $J_6$ contains a five-clique. This corrects the comparison with Table IIIa. Priority is unclaimed.

The four other tuples have no individual interval in the survey. Section 6.7(h), p. 71 gives the formula column. [Sources and comparison arguments](deliverable/sources.json)

| Target | Formula | Elementary comparison | Certified lower |
| --- | ---: | ---: | ---: |
| $R(C_4,C_4,J_6)$ | 21 | 25 | 26 |
| $R(K_3,K_3,J_5)$ | 21 | 30 | 31 |
| $R(C_4,C_4,K_5)$ | 21 | 25 | 25 |
| $R(C_4,C_4,K_6)$ | 26 | 31 | 31 |

[Lean 4.37.1](deliverable/lean/Bounds.lean) imports only Init. All five axiom reports are empty. The clean build with warnings as errors and fresh replay of Bounds exited 0 in 7.95 and 48.67 seconds. Peak reported memory was 632,896 KiB.

C++17 and two Python oracles in three modes gave seven identical outputs. All 392 tamper checks passed, covering 26 symmetric changes and 30 format errors per run. [Verification log](deliverable/verification.txt)

The strict prose and duplicate gate passed both Markdown files with zero failures and zero warnings. All 19 checksums passed in place and after extraction. The two directory trees match byte for byte.

[Manifest](deliverable/SHA256SUMS) SHA-256
`a90661bd9997855817b1136d3088a0e87be093335ff274781e87484c7f052a0a`

[Archive](ramsey-ds1-wave2.tar.gz) SHA-256
`156aff49b53ad4cf186dc28711e3db3ac38c52ff95eba811e4d74be407d71016`
