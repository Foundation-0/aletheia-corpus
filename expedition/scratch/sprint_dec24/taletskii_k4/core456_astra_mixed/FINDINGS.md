# Connected Taletskii for k = 4

**All orders, all connected graphs of average degree at most four — still open here.** This work gives no complete zero-gap proof of that statement.

## Proven scope

For finite simple graphs of degrees in \(\{4,5,6\}\) with no \(K_6\) component and no \(V_5\)–\(V_6\) edge, put \(S=n_5+2n_6\).
For \(S>0\), \(\log(D_4/i)/S < 17319194/10^8 < (\log 2)/4\), hence \(D_4^4<2^S i^4\). For \(S=0\), \(D_4=i\).
This covers every connected mixed \(\{4,5\}\) graph at every order, including all high \(K_5\) blocks touching \(V_4\).
For \(n_e=6,7,8\) and also 9, the largest applicable integrated block bound is \(138553549363/800000000000\).
The largest of 42 integrated degree-five bounds is \(18188142033604575241549055188355525011/105017256459448019039152800000000000000\) at `Uq11`.
The universal degree-six bound per surplus unit is \(55001/320000\). With no 5–6 edges it also covers the cost through low neighbors, at most \(10183/10^6\) per 4–6 edge.

## Scope boundary

Arbitrary 5–6 edges remain outside the proof. On two \(K_6\)'s attached to different tips of \(K_5-e\), each degree-five integral is at least \((\log 3)/6>(\log 2)/4\).
That graph passes the total surplus inequality. A separate 14-vertex graph with \(D_4=1732,\ i=86,\ S=24\) refutes the exponent \(|V|/4\) on general three-degree cores. Both have average degree above four.

## Reproduction

The pad failure was a surplus miscount. One added edge contributes 2. Both pad and switch tests now use measured degrees. The 133,260-byte certificate is unchanged.
The standalone CPU verifier checks 714,560 degree-five and 2,146,928 degree-six Bernstein coefficients using integers and fractions. All 443 port cases, 108 pads, 289 switches and 23 fault rejections passed.
All three R4 runs produced identical stdout with SHA-256 `cc62d2a64e30c66346bb58f0fbb281bad60eaab62be911fbd5641b0ec57482b8`.
Verifier SHA-256 is `55d14c360c1880d113fa6539af5d774f471d71e013bcf375eea9f1a89165b72c`.
`PROOF.md` gives the mathematical reduction, exact checks and commands. No Lean formalization is claimed.
