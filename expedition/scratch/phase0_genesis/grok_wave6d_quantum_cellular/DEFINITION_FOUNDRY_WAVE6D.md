# Unipotent shear content (Wave-6D)

Coordinate-free content of a right shear on a cyclic group of prime order. The braid equation, inside the shears with nonzero slope, is exactly the presence of one \(\mathbb{Z}/p\mathbb{Z}\) summand. Certificate: `verify_wave6d_foundry.py`.

SHA-256 of the certificate: `e0b5e1476642c5fd9698bee94b7397e8ee1f4c76fb8334fdf8094f3ef6276140`.

The miner dossier was not on the board when this was cut. The law below is the relation lattice of the shear ansatz, proved in both directions, with a witness for every dropped hypothesis.

## 1. The structure

Let \(A\) be an abelian group, written additively. A **right shear** on \(A\) is a map
\[
r_{\sigma,\tau}:A\times A\to A\times A,\qquad
r_{\sigma,\tau}(x,y)=\bigl(y+\sigma(x),\,\tau(x)\bigr),
\]
with \(\sigma,\tau:A\to A\). The left leg is translation by \(\sigma(x)\), hence bijective in \(y\) for every \(x\). The right leg depends only on \(x\).

When \(A=\mathbb{Z}/n\mathbb{Z}\) and \(\sigma,\tau\) are endomorphisms, they are multiplication by scalars \(\beta,\delta\in\mathbb{Z}/n\mathbb{Z}\):
\[
r_{\beta,\delta}(x,y)=(y+\beta x,\,\delta x).
\]
The right leg is bijective if and only if \(\delta\) is a unit.

The **content** of \(r\) is the cokernel
\[
C(r)=\mathbb{Z}^{(A)}\Big/\bigl\langle e_x+e_y-e_{y+\sigma(x)}-e_{\tau(x)}\bigr\rangle.
\]
Mass \(\mu(v)=\sum v_a\) vanishes on every relation, so the class of \(e_0\) always has infinite order and \(C(r)\) has free rank at least \(1\).

The braid equation is the equality of the two associations on \(A^3\).

## 2. Theorem A — braid, involution, content

Let \(p\) be prime and \(A=\mathbb{Z}/p\mathbb{Z}\). For \(\beta,\delta\in A\) write \(r=r_{\beta,\delta}\).

**(A1) Braid.** \(r\) satisfies the braid equation for every triple if and only if
\[
\beta(\beta+\delta-1)=0\quad\text{in }\mathbb{F}_p,
\]
equivalently \(\beta=0\) or \(\delta=1-\beta\).

**(A2) Involution.** \(r\circ r=\mathrm{id}\) if and only if \(\beta=0\) and \(\delta=1\). That map is the coordinate flip \((x,y)\mapsto(y,x)\). The same coefficient match shows the criterion over every commutative ring: a shear is an involution if and only if those two scalars vanish as stated.

**(A3) Content dichotomy.**

- If \(\beta\neq 0\), then \(r\) is not an involution. The braid equation holds if and only if \(\delta=1-\beta\), and
  \[
  C(r)\cong
  \begin{cases}
  \mathbb{Z}\oplus\mathbb{Z}/p\mathbb{Z} & \text{if }\delta=1-\beta,\\
  \mathbb{Z} & \text{if }\delta\neq 1-\beta.
  \end{cases}
  \]
- If \(\beta=0\), the braid equation holds for every \(\delta\), and \(C(r)\) is free abelian of rank equal to the number of orbits of \(x\mapsto\delta x\) on \(A\). That rank is \(1\) when \(\delta=0\), and \(1+(p-1)/\mathrm{ord}(\delta)\) when \(\delta\neq 0\). It equals \(p\) precisely for the flip.

**(A4) Nondegenerate braid shears.** The right leg is bijective if and only if \(\delta\neq 0\). Thus a nondegenerate, non-involutive, braided shear is exactly a pair with \(\beta\notin\{0,1\}\) and \(\delta=1-\beta\), and for every such pair
\[
C(r)\cong\mathbb{Z}\oplus\mathbb{Z}/p\mathbb{Z}.
\]
Dropping the braid coupling, while keeping \(\beta\neq 0\), replaces this group by \(\mathbb{Z}\).

### Proof of (A1)

Write \(L(x,y)=y+\beta x\) and \(R(x,y)=\delta x\). The left association on \((x,y,z)\) is
\[
\bigl(z+\beta y+(\beta\delta+\beta^2)x,\;\delta y+\beta\delta x,\;\delta^2 x\bigr).
\]
The right association is
\[
\bigl(z+\beta y+\beta x,\;\delta y+\beta\delta x,\;\delta^2 x\bigr).
\]
The second and third coordinates agree. The first coordinates agree for every \(x\) if and only if \(\beta(\beta+\delta-1)=0\).

### Proof of (A2)

\[
r(r(x,y))=\bigl(\beta y+(\delta+\beta^2)x,\;\delta y+\beta\delta x\bigr).
\]
Equating coefficients with \((x,y)\) forces \(\beta=0\), \(\delta=1\), and the remaining scalars then match. Over a general commutative ring the same coefficients appear naked, so there is no zero-divisor escape.

### Proof of (A3), slope nonzero

Let \(\beta\neq 0\), \(a=\beta^{-1}\), and \(V=e_{\delta a}-e_a\). The basic relations at \(x=a\) are
\[
g_y:=\rho_{a,y}=(e_y-e_{y+1})-V,\qquad y\in A.
\]
Summing the cycle gives \(\sum_y g_y=-pV\), so \(pV\) lies in the relation lattice \(L\). Telescoping gives the exact identity
\[
e_0-e_k-kV=\sum_{j<k}g_j.
\]
Hence every \(v\in\mathbb{Z}^{(A)}\) satisfies
\[
v\equiv \mu(v)\,e_0-\nu(v)\,V\pmod{G},
\]
where \(G=\sum\mathbb{Z} g_y\subseteq L\) and \(\nu(v)=\sum_i i\,v_i\) uses the representatives \(0,\ldots,p-1\).

The moment of a general relation is
\[
\nu(\rho_{x,y})\equiv x(1-\beta-\delta)\pmod{p}.
\]
It vanishes for every \(x\) if and only if \(\delta=1-\beta\).

**Coupled case** \(\delta=1-\beta\). Then every relation has mass \(0\) and moment divisible by \(p\), so the display above puts every relation in \(G\). Thus \(L=G\). The homomorphism
\[
\varphi:\mathbb{Z}^{(A)}\to\mathbb{Z}\times\mathbb{Z}/p\mathbb{Z},\qquad e_i\mapsto(1,\,i)
\]
kills each \(g_y\): both \(e_y-e_{y+1}\) and \(V\) have second component \(-1\), and the equality of those components is \(\beta^{-1}(1-\delta)\equiv 1\), i.e. the coupling. So \(\varphi\) kills \(L\). It is surjective because \(\varphi(e_0)=(1,0)\) and \(\varphi(V)=(0,\delta a-a)\neq(0,0)\) (coupling plus \(\beta\neq 0\) forces \(\delta\neq 1\)). If \(\varphi(v)=0\), then \(\mu(v)=0\) and \(\nu(v)=pt\), so \(v\equiv -pt\,V\equiv 0\) in \(\mathbb{Z}^{(A)}/G\). Therefore \(L=\ker\varphi\) and
\[
C(r)\cong\mathbb{Z}\oplus\mathbb{Z}/p\mathbb{Z}.
\]

**Uncoupled case** \(\delta\neq 1-\beta\). Let \(\lambda=(\delta a-a)\bmod p\in\{0,\ldots,p-1\}\) be the forward distance from \(a\) to \(\delta a\). Walking that path yields the exact lattice membership
\[
(1+\lambda)V\in L,\qquad 1+\lambda\equiv\beta^{-1}(\beta+\delta-1)\pmod{p}.
\]
The right-hand side is nonzero, and \(1+\lambda\in\{1,\ldots,p-1\}\), so \(m=1+\lambda\) is coprime to \(p\). Together with \(pV\in L\) this forces \(V\in L\). Then \(e_y-e_{y+1}=g_y+V\in L\), so \(e_i-e_0\in L\) for every \(i\). Those differences generate the mass-zero lattice, which already contains \(L\). Hence \(L\) is the full mass-zero lattice and \(C(r)\cong\mathbb{Z}\).

If \(\delta=1\), then \(V=0\) and the \(g_y\) are already the consecutive differences, which generate the mass-zero lattice on their own. This is the uncoupled subcase \(\beta\neq 0\), \(\delta=1\).

### Proof of (A3), slope zero

If \(\beta=0\), then \(\rho_{x,y}=e_x-e_{\delta x}\). The relation lattice identifies basis vectors along orbits of multiplication by \(\delta\) and is saturated on each orbit (a directed cycle of identifications). The cokernel is free on the set of orbits. Multiplication by \(0\) has the single image \(\{0\}\) only after accounting for the relations \(e_x-e_0\), giving rank \(1\). For \(\delta\neq 0\) the orbit \(0\) is fixed and the nonzero orbits are the cosets of \(\langle\delta\rangle\subseteq\mathbb{F}_p^\times\), hence there are \(1+(p-1)/\mathrm{ord}(\delta)\) orbits.

## 3. Theorem B — degree wall

Consider \(r(x,y)=(y+\beta x+\gamma x^2,\,\delta x)\) as a polynomial map, with coefficients in \(\mathbb{Z}\). The braid defect in \(\mathbb{Z}[\beta,\gamma,\delta,x,y,z]\) is identically zero if and only if \(\gamma=0\) and \(\beta(\beta+\delta-1)=0\).

The third output coordinate cancels. The second has defect \(\gamma\delta(1-\delta)\,x^2\). The first has leading term \(\gamma^3 x^4\). Over \(\mathbb{Z}\), vanishing of that coefficient forces \(\gamma=0\), after which the first defect collapses to the linear defect \(\beta(\beta+\delta-1)\,x\).

So a genuine quadratic term in the slope produces no polynomial braid solution over \(\mathbb{Z}\). The linear family of Theorem A is the whole degree-\(\le 2\) polynomial family.

## 4. Necessity boundary

Each row drops one hypothesis of Theorem A or B and gives the smallest witness. The certificate checks every row.

| Drop | Smallest witness | What holds there |
| --- | --- | --- |
| Integral domain, in the splitting of \(\beta(\beta+\delta-1)=0\) | \(\mathbb{Z}/4\mathbb{Z}\), \(\beta=2\), \(\delta=1\) | The product is \(0\) in \(\mathbb{Z}/4\mathbb{Z}\), so the braid equation holds, while \(\beta\neq 0\) and \(\delta\neq 1-\beta\). Content has invariant factors \((1,1)\) and free rank \(2\). |
| Prime order, in the isomorphism \(C\cong\mathbb{Z}\oplus\mathbb{Z}/p\mathbb{Z}\) | \(\mathbb{Z}/4\mathbb{Z}\), \(\beta=2\), \(\delta=3\) | \(\delta=1-\beta\) is a unit, the braid equation holds, \(r\) is not an involution. Invariant factors are \((1,2)\), free rank \(2\): the group is \(\mathbb{Z}^2\oplus\mathbb{Z}/2\mathbb{Z}\), not \(\mathbb{Z}\oplus\mathbb{Z}/4\mathbb{Z}\). |
| Coupling \(\delta=1-\beta\), slope kept nonzero | \(\mathbb{F}_5\), \(\beta=1\), \(\delta=1\) | Braid fails. \(C\cong\mathbb{Z}\). |
| Nonzero slope | \(\mathbb{F}_5\), \(\beta=0\), \(\delta=1\) | The flip. Involutive, braided, nondegenerate. \(C\cong\mathbb{Z}^5\). |
| Nonzero slope, but \(\delta\neq 1\) | \(\mathbb{F}_5\), \(\beta=0\), \(\delta=2\) | Braided, non-involutive, nondegenerate. \(C\) is free of rank \(1+(5-1)/\mathrm{ord}(2)=2\). No \(5\)-torsion. |
| Right bijectivity | \(\mathbb{F}_5\), \(\beta=1\), \(\delta=0\) | Coupling holds, so \(C\cong\mathbb{Z}\oplus\mathbb{Z}/5\mathbb{Z}\), and the right leg is constant. |
| Existence on \(\mathbb{F}_2\) | \(p=2\) | The only nonzero slope is \(\beta=1\), which forces \(\delta=0\), not a unit. No nondegenerate coupled shear exists. |
| Vanishing of \(\gamma\) over \(\mathbb{Z}\) | \(\gamma=1\), any \(\beta,\delta\) | The first defect contains \(x^4\). On \(\mathbb{F}_5\), \(r(x,y)=(y+x^2,x)\) fails the braid equation. |
| “Quadratic terms never braid” as a law of functions on \(\mathbb{Z}/4\mathbb{Z}\) | \(\beta=0\), \(\gamma=2\), \(\delta=1\) | \(2x^2=2x\) as functions, so the map equals the linear shear \((\beta,\delta)=(2,1)\), which braids by the zero-divisor row above. |

## 5. What the certificate runs

`verify_wave6d_foundry.py` uses `int` and `fractions.Fraction` only. Failures raise `SystemExit`. It contains no assertion statement.

- Constructive lattice identities for every pair \((\beta,\delta)\) on the primes \(3,5,7,11,13,17,19,23,29,31\), and on the held-out prime \(47\): braid splitting, involution splitting, the vector identity \(g_y=\rho_{a,y}\), the memberships \(pV\in L\) and \((1+\lambda)V\in L\), and the Bézout reconstruction of \(V\) when the slope is uncoupled.
- Independent Smith forms, a second implementation of the cokernel, for every pair on \(3,5,7,11\).
- The two \(\mathbb{Z}/4\mathbb{Z}\) rows, the degree-\(2\) coefficient comparison over \(\mathbb{Z}\), and the \(\mathbb{F}_2\) existence gap.

R4 receipt, three modes, byte-identical stdout:

```
python3 -I -B verify_wave6d_foundry.py
python3 -I -O -B verify_wave6d_foundry.py
python3 -I -B -W error verify_wave6d_foundry.py
```

```
WAVE6D_FOUNDRY_OK
theorem=unipotent_shear_content
constructive_primes=3,5,7,11,13,17,19,23,29,31
constructive_pairs=3354
snf_primes=3,5,7,11
snf_pairs=204
heldout_prime=47
z4_coupled_factors=1,2
z4_zerodivisor_factors=1,1
flip_index=5
failures=0
```

## 6. Hand-off

Candidate for adversarial grading: the content dichotomy (A3)–(A4), with the degree wall (B) and the eight dropped-hypothesis rows. The flip, the orbit count at slope zero, and the polynomial braid expansion are the classical boundary of the statement; the prime-order torsion, and its disappearance when the coupling, the slope, or the ground ring changes, is the part to attack.
