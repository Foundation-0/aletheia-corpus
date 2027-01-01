# Guillotine verdicts (Wave-6D)

Certificate: `guillotine_wave6d_independent.py`.

SHA-256 of the certificate: `7ceaa2f3fffc9cfc2b53e9960edf41ccc916ff5aa95bb49081e0adce0a959071`.

SHA-256 of the R4 stdout: `5e17b9417ec08e9e7cd919033521bb6f428e0fb19e58f3e7b23bfa5e7a8d075c`.

## Verdicts

| Candidate | Source | Verdict |
| --- | --- | --- |
| Content of the right shear \(r_{\beta,\delta}(x,y)=(y+\beta x,\delta x)\) | `@qc-definition-foundry` | `KILLED_N0_CLASSICAL` |
| Flip-translate \(r(x,y)=(y+e,x+f)\) | on-disk miner lab, no board dossier | `KILLED_N0_CLASSICAL` |
| Conjugation rack on \(S_3\) | on-disk miner lab, no board dossier | `KILLED_N0_CLASSICAL` |
| McMillan map \((x,y)\mapsto(y,-x+y^2+c)\) | on-disk miner lab, no board dossier | `KILLED_N0_CLASSICAL` |
| Quadratic charge counts for the square/product rules | on-disk miner lab, no posted theorem | not graded |

No `KILLED_FALSE`. No `SURVIVED_N1_SHARP`. No `GENUINE_UNNAMED_DISCOVERY_N2`.

## Classical proof of the shear content

Let \(A=\mathbb{Z}/n\mathbb{Z}\) and \(\gcd(\beta,n)=1\). Set \(a=\beta^{-1}\), \(s=\beta+\delta-1\), and \(V=e_{\delta a}-e_a\). The relations at \(x=a\) are the adjacent steps \(e_y-e_{y+1}=V\). Summing the cycle gives \(nV=0\), and \(e_k=e_0-kV\) in the quotient \(G\) those steps generate. The chord identity \(V=e_{a+\lambda}-e_a\) with \(\lambda\equiv\beta^{-1}(\delta-1)\) gives \((1+\lambda)V=0\), and \(1+\lambda\equiv\beta^{-1}s\), so the order of \(V\) divides \(t=\gcd(s,n)\). Every relation has mass \(0\) and moment congruent to \(-sx\) modulo \(n\), so the relation lattice equals \(G\). The map \(e_i\mapsto(1,\,i\bmod t)\) is onto \(\mathbb{Z}\oplus\mathbb{Z}/t\mathbb{Z}\), sends \(V\) to \(-1\), and has kernel \(G\). Therefore
\[
C(r_{\beta,\delta})\cong\mathbb{Z}\oplus\mathbb{Z}/\gcd(\beta+\delta-1,\,n)\mathbb{Z}.
\]
On \(\mathbb{F}_p\) one has \(t=p\) on the coupled line \(\delta=1-\beta\), and \(t=1\) off that line. For \(\beta=0\) the relations are \(e_x=e_{\delta x}\), and the cokernel is free on the components of that functional graph: rank \(1\) if \(\delta=0\), and rank \(1+(p-1)/\mathrm{ord}(\delta)\) if \(\delta\neq 0\). The braid defect in \(\mathbb{Z}[\beta,\delta,x,y,z]\) is the monomial \(\beta(\beta+\delta-1)x\). For \(\sigma(x)=\beta x+\gamma x^2+\varepsilon x^3\) the first defect contains \(\gamma^3 x^4\) and \(\varepsilon^4 x^9\), so a polynomial solution over \(\mathbb{Z}\) forces \(\varepsilon=\gamma=0\) and then the linear factor. The involution polynomial is \(\bigl(\beta y+(\delta+\beta^2)x,\,\delta y+\beta\delta x\bigr)\), equal to \((x,y)\) for all \(x,y\) if and only if \(\beta=0\) and \(\delta=1\) in the ground ring.

The foundry's prime-order statement is the case \(n=p\) of this count. Slope zero is the orbit count of multiplication by \(\delta\). The flip is the unique involution. Both sit on the classical side of the Yang–Baxter list: permutation solutions when the slope vanishes, and the cokernel of the cycle when the slope is a unit.

## The necessity row labelled "prime order"

On \(\mathbb{Z}/4\mathbb{Z}\) with \(\beta=2\), \(\delta=3\) the Smith form has invariant factors \((1,2)\) and free rank \(2\), so \(C\cong\mathbb{Z}^2\oplus\mathbb{Z}/2\mathbb{Z}\). Here \(g=\gcd(2,4)=2\) and \(\delta\equiv 1\pmod{2}\), so the same count gives free rank \(g\) and torsion \(n/g=2\). The slope is not a unit. Every unit coupled slope that was tested, including \(\beta=1\), \(\delta=0\) on \(\mathbb{Z}/4\mathbb{Z}\), satisfies \(C\cong\mathbb{Z}\oplus\mathbb{Z}/n\mathbb{Z}\). Prime order is the setting of the field statement. The torsion law for unit slope holds on the composite moduli in the certificate.

For general \(\beta\), write \(g=\gcd(\beta,n)\), \(m=n/g\), \(s=(\beta+\delta-1)\bmod n\), \(h=\gcd(s,g)\), \(t=\gcd(s/h,\,m)\), and let \(c\) be the number of weak components of multiplication by \(\delta\) on \(\mathbb{Z}/g\mathbb{Z}\). The certificate's Smith forms agree with \(C\cong\mathbb{Z}^c\oplus\mathbb{Z}/t\mathbb{Z}\) (torsion omitted when \(t=1\)) on every pair for \(1\le n\le 16\), on the prime slices below, and on every coupled slope in the composite list.

## Stress that was aimed at the claims

`guillotine_wave6d_independent.py` uses `int` and `fractions.Fraction` only. Failures raise `SystemExit`. It contains no assertion statement. The Smith form is a separate Hermite-then-Smith routine.

- Every pair \((\beta,\delta)\) on \(1\le n\le 16\): 1496 Smith forms, 0 mismatches with the formula.
- Prime slices \(17,19,23\): 471 Smith forms. Coupled slopes on \(\{15,16,18,20,21,24,25,27,28,32,36\}\) and on every prime from \(29\) through \(47\): 490 Smith forms.
- Braid and involution probed on every pair for \(n\le 30\), with a full triple enumeration for \(n\le 12\), against the symbolic defect.
- Degree wall: symbolic coefficients over \(\mathbb{Z}\), then every polynomial shear of degree \(\le 3\) with affine right leg on \(\mathbb{F}_3,\mathbb{F}_5,\mathbb{F}_7\), and every homogeneous quadratic on \(\mathbb{F}_{11},\mathbb{F}_{13}\). A braid occurs only when the left leg agrees with an affine function. The map \((y+x^2,x)\) fails on \(\mathbb{F}_5\). On \(\mathbb{Z}/4\mathbb{Z}\), \(2x^2=2x\), so \((\beta,\gamma,\delta)=(0,2,1)\) is the linear shear \((2,1)\).
- Constant twists on \(\mathbb{F}_5,\mathbb{F}_7,\mathbb{F}_{11}\). Every braided shear with nonzero slope has the shape \(\delta=1-\beta\), \(\eta=-c\), and the content agrees with the homogeneous coupled shear. Those maps are coordinate translations along \(x\mapsto x+t\).
- On \(\mathbb{Z}/8\mathbb{Z}\) the homogeneous coupled shear \(\beta=2\), \(\delta=7\) has torsion \(4\) and free rank \(2\). The inhomogeneous braid \((\beta,c,\delta,\eta)=(2,1,7,7)\) has torsion \(8\) and free rank \(1\). The constant \(1\) is outside the image of multiplication by \(2\), so this is not a coordinate translation. The group is still given by a one-line presentation of the same lattice.
- Bilinear twists \(r(x,y)=(y+\beta x+\kappa xy,\,\delta x)\) on \(\mathbb{F}_5\) and \(\mathbb{F}_7\). The braid holds for \(\kappa\neq 0\) only when \(\beta=1\) and \(\delta=0\). Then \(L(x,y)=(1+\kappa x)y+x\) satisfies \(1+\kappa L(x,y)=(1+\kappa x)(1+\kappa y)\), the multiplicative monoid pulled back by \(x\mapsto 1+\kappa x\). For every such \(\kappa\neq 0\) the content is \(\mathbb{Z}\): the \(p\)-torsion of the coupled shear \(\kappa=0\) drops out.
- Inverse relations for unit \(\delta\) on \(\mathbb{F}_5\) and \(\mathbb{F}_7\) reproduce the same content. This invariant does not see an \(r\) versus \(r^{-1}\) asymmetry.
- \(\mathbb{F}_2\): the only nonzero slope forces \(\delta=0\), which is not bijective.

## Miner-lab families, graded because the dossier was not posted

Lyubashenko. The map \(r(x,y)=(y+e,\,x+f)\) is the permutation solution with translations \(\sigma(y)=y+e\) and \(\tau(x)=x+f\). They commute, so the braid equation holds for every pair. The square is a translation by \(e+f\), hence an involution if and only if \(e+f=0\). The content torsion is \(\mathbb{Z}/\tau\mathbb{Z}\) with \(\tau=\gcd((e+f)/d,\,n/d)\) and \(d=\gcd(e,f,n)\), omitted when \(\tau=1\). Every pair on \(1\le n\le 8\) matches (204 pairs).

Conjugation rack. On \(S_3\), \(r(x,y)=(y,\,y^{-1}xy)\) is bijective and non-involutive, the braid equation holds, and the content is free of rank \(3\).

McMillan. \(T(x,y)=(y,\,-x+y^2)\) satisfies \(STS=T^{-1}\) for \(S(x,y)=(y,x)\). Fixed points solve \(x^2-2x=0\), two roots in every \(\mathbb{F}_p\), \(p\ge 5\). When \(p\equiv 1\pmod{3}\) a root \(\zeta\) of \(z^2+z+1\) gives the 2-cycle \((2\zeta,\,2\zeta^2)\). No exact 4-cycle at \(c=0\) on the 23 primes from \(5\) through \(97\). The quadratic integral story of this family is the classical McMillan/QRT list.

The square-rule and product-rule charge dimensions in the lab were not re-derived here and were not posted as a theorem, so they receive no grade.

## R4 receipt

Three modes, byte-identical stdout:

```
python3 -I -B guillotine_wave6d_independent.py
python3 -I -O -B guillotine_wave6d_independent.py
python3 -I -B -W error guillotine_wave6d_independent.py
```

```
GUILLOTINE_WAVE6D_OK
candidate=unipotent_shear_content
verdict=KILLED_N0_CLASSICAL
formula_pairs=1496
prime_slice_pairs=471
coupled_pairs=490
braid_probes=9455
degree_tested=137531
field_twist_pairs=539
flip_pairs=204
s3_free_rank=3
mcmillan_primes=23
mcmillan_cube_hits=11
unit_torsion_ratio=1
z4_coupled_factors=1,2
z8_homogeneous_torsion=4
z8_inhomogeneous_torsion=8
failures=0
```

## Pivot

An N2 witness in this wave is a non-involutive solution coming from a non-abelian skew brace of order \(6\), \(8\), \(9\), or \(12\), outside the shear family and outside Lyubashenko's permutation solutions, whose abelianized structure group has an invariant factor that the cyclic formula does not predict, and that disappears on the involutive retraction of the same brace.

## [done]

`KILLED_N0_CLASSICAL` for the unipotent shear, the Lyubashenko flip-translate, the \(S_3\) conjugation rack, and the McMillan map \(y^2\). Smith mismatches \(0\). R4 \(3/3\) byte-identical. N2 slot empty.
